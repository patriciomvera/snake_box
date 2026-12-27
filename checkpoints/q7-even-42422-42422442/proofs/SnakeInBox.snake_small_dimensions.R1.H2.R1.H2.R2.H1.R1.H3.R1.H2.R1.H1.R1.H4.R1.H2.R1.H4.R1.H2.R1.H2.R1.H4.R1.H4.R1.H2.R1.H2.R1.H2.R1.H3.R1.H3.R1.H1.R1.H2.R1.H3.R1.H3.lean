import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s38336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 91268994875406) (lf 57349)) (node (lf 34636696838159) (lf 810743593928343587) (lf 140753998102616) (lf 34636696838159)) (node (lf 4094074909) (lf 9371900838335818137628) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 1130511268676403222) (lf 1826975) (lf 1826975))) (node (node (lf 7305658333200028598407) (lf 3440993) (lf 747680007421476886) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 900825483422728232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1130534359360454692) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 105557613084688) (lf 15839297604) (lf 10671480967)) (node (lf 1450033) (lf 954862082686615568) (lf 1450033) (lf 1450033)) (node (lf 182524299526156) (lf 9371846808334429126708) (lf 182524299526156) (lf 182524299526156)) (node (lf 7852564565) (lf 1098986071620747332) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517438318590189256710) (lf 963859940924637212) (lf 828753596807315494) (lf 84023517438318590189256710)) (node (lf 16577405107) (lf 9371756720948718764056) (lf 16577405107) (lf 16577405107)) (node (lf 65426780905495) (lf 882790748511567884) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358772929) (lf 108860778528776) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1204363) (lf 3359035) (lf 1062977064938569742) (lf 1204363)) (node (lf 1368227) (lf 878307492533633076) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 16845668388) (lf 843877) (lf 843877))) (node (node (lf 83572078723204) (lf 3375473) (lf 9076897045045469675542) (lf 83572078723204)) (node (lf 11068316686594672508940) (lf 1143997876691730448) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 48933166964805) (lf 7822203208151649861676) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258153) (lf 137999850078246) (lf 7047258153) (lf 7047258153))) (node (node (lf 82209907429028706310520840) (lf 139651063988240) (lf 17181573200) (lf 82209907429028706310520840)) (node (lf 3288702993) (lf 1008923970718318608) (lf 3288702993) (lf 3288702993)) (node (lf 1071978771065127054) (lf 8265105225299742343240) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577880279) (lf 114359611883600) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429708439) (lf 878307491057238046) (lf 129754183958576) (lf 14429708439)) (node (lf 1515577) (lf 6420178592157042720796) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 747682759824424974) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 828737104132898824) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 135249863294996) (lf 4630814725)) (node (lf 1026915284114751620) (lf 900827140743299136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047669808) (lf 7379562407478526738462) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 720923) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582155) (lf 3375485) (lf 108862791794726) (lf 24740152582155)) (node (lf 6936768500368374268044) (lf 864777994168942608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 7896161321232462676012) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307833233580) (lf 96767425839152) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 17181868148) (lf 46731190542357)) (node (lf 16308936883) (lf 6420178589958019465240) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 792718755695558664) (lf 5839167571) (lf 5839167571)) (node (lf 17248985273) (lf 134150821412952) (lf 17248985273) (lf 17248985273))) (node (node (lf 10330573028832560971784) (lf 95668450738216) (lf 1153035866970128452) (lf 10330573028832560971784)) (node (lf 12416622745) (lf 6420241642551826022428) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 738675560972320788) (lf 1810635) (lf 1810635)) (node (lf 3408145) (lf 140746615881736) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 96767089967126) (lf 1543626759)) (node (lf 31339370061863) (lf 1008916280780783688) (lf 31339370061863) (lf 31339370061863)) (node (lf 680003) (lf 864785690750451752) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 2097403) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 107212584452112) (lf 135251742343216) (lf 774704907278172292)) (node (lf 97318524510375) (lf 810742494416699408) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 9371810776238875213870) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 1044936279022436408) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136316053) (lf 878296495806578716) (lf 1062950678135504932) (lf 117110136316053)) (node (lf 99517816152213) (lf 6641602569237720039448) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319301) (lf 1130534357481406472) (lf 134704470319301) (lf 134704470319301)) (node (lf 25502318652) (lf 78074452492296) (lf 25502318652) (lf 25502318652))) (node (node (lf 1302683) (lf 139646432993320) (lf 1153056757825585222) (lf 1302683)) (node (lf 1564843) (lf 7379508363183486566428) (lf 1564843) (lf 1564843)) (node (lf 123160135106716) (lf 138004548190228) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522845) (lf 9395961868) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 108861181181966) (lf 155659)) (node (lf 86441664369572064459407374) (lf 864786796906020910) (lf 1153056760107286632) (lf 86441664369572064459407374)) (node (lf 499741) (lf 774706000279437342) (lf 499741) (lf 499741)) (node (lf 1585320401457315920) (lf 137998776336406) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40133315338247) (lf 3539297) (lf 882787996242837526) (lf 40133315338247)) (node (lf 11745468587) (lf 1144037463741677664) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 954873077803057192) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 140748495478820) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 116553870237712) (lf 114362497499206) (lf 9346855575561)) (node (lf 3288719405) (lf 900825483422728208) (lf 3288719405) (lf 3288719405)) (node (lf 16040730827) (lf 7822320312737077985344) (lf 16040730827) (lf 16040730827)) (node (lf 16443662517) (lf 936857584546742342) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879251) (lf 1008892084880957468) (lf 1153022670817132582) (lf 118207768879251)) (node (lf 16577405095) (lf 8265006119719660945432) (lf 16577405095) (lf 16577405095)) (node (lf 118211661586583) (lf 85221547114508) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 15838806024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1153003977911222292) (lf 1597587)) (node (lf 29140078370853) (lf 954870335466537012) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 7084333437505344225310) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 11812429872) (lf 843811) (lf 843811))) (node (node (lf 109961364447366) (lf 3539313) (lf 107763145932836) (lf 109961364447366)) (node (lf 130304007577771) (lf 783712100156669968) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874311) (lf 7084360466799689891884) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 1130534359494672422) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 711652308504789016) (lf 16509747288) (lf 1204243)) (node (lf 4362477585) (lf 702645107438092312) (lf 4362477585) (lf 4362477585)) (node (lf 663625) (lf 9371954912317672259668) (lf 663625) (lf 663625)) (node (lf 2089207) (lf 1071971070926241872) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 954849988058832926) (lf 8560181064089500958776) (lf 13745439023113)) (node (lf 35737953443865) (lf 7822131141761518780444) (lf 35737953443865) (lf 35737953443865)) (node (lf 48933972287513) (lf 891797947900542990) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 882780299661443080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 6789149498030877360148) (lf 13221568645)) (node (lf 10846892702916925472774) (lf 963875879145463872) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 106115557171377) (lf 9371810767442782191646) (lf 106115557171377) (lf 106115557171377)) (node (lf 1597603) (lf 16846225512) (lf 1597603) (lf 1597603))) (node (node (lf 1946296333) (lf 3473789) (lf 15839051814) (lf 1946296333)) (node (lf 8707709974640019669132) (lf 1008893184392282128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 9371909854331165917228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 1071953478740197424) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 963877532842246168) (lf 747687704002871332) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 7822131139562495524888) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 882790748243132424) (lf 14430134419) (lf 14430134419)) (node (lf 1153056760913526968) (lf 138004548878440) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 101715094446217) (lf 107215269134376) (lf 140750642413636) (lf 101715094446217)) (node (lf 499739) (lf 7822194192156302082076) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 792714901499109396) (lf 1827019) (lf 1827019)) (node (lf 3358995) (lf 1153055654153191432) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4764917767) (lf 3211609) (lf 10067050518) (lf 4764917767)) (node (lf 57728185999399) (lf 963886879429279828) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 810743593928343592) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1130500274499485732) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 89620801110032) (lf 114361557975096) (lf 17043571204103)) (node (lf 131403519221927) (lf 963864884028997648) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747592) (lf 8265096203806836424750) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047094321) (lf 1130534360702631992) (lf 7047094321) (lf 7047094321))) (node (node (lf 6641530511650192507012) (lf 810737553593761820) (lf 891802892078989348) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 8264916047727113371672) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1130538755527983112) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563509310) (lf 1062930885046861832) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10478020865789331144716) (lf 864785697394393132) (lf 1062977069367754832) (lf 10478020865789331144716)) (node (lf 1466523) (lf 9371756723147742019612) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1107970730417373204) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 17181016076) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 15838855182) (lf 1138821)) (node (lf 999903581552459918) (lf 963865988708352046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 954849988058611742) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 1130534358420930582) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 1153030366324899862) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 774702701744422928) (lf 15772016811) (lf 15772016811)) (node (lf 13490512007) (lf 1008922871206674472) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 828753601303609382) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 117653516083216) (lf 134153707094086) (lf 44531361898505)) (node (lf 35737416622097) (lf 1144019866924613648) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040845521) (lf 7896161332227578953792) (lf 16040845521) (lf 16040845521)) (node (lf 1103514964915290292) (lf 1044943975603830854) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893319) (lf 1144021518205829148) (lf 1107976775717814310) (lf 10268893319)) (node (lf 12819161239) (lf 9371846792941266337816) (lf 12819161239) (lf 12819161239)) (node (lf 1108007568553951382) (lf 1098963530625744908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 1062939681140015112) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 101165002326036) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 1008905283517022260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 8264925058224903012382) (lf 2089151) (lf 2089151)) (node (lf 1925349) (lf 13153894427) (lf 1925349) (lf 1925349))) (node (node (lf 5033287691) (lf 3211639) (lf 127554355527716) (lf 5033287691)) (node (lf 103915728511141) (lf 954848888546885648) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 140748629696550) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 774702703288090648) (lf 17181769832) (lf 12013707411)) (node (lf 105564995961004) (lf 7084252369413516525592) (lf 105564995961004) (lf 105564995961004)) (node (lf 663569) (lf 698139315229851656) (lf 663569) (lf 663569)) (node (lf 17114783959) (lf 1107999867945271376) (lf 17114783959) (lf 17114783959))) (node (node (lf 48929945346057) (lf 963877533244899358) (lf 1153049060304551992) (lf 48929945346057)) (node (lf 12953526453) (lf 774704900767809564) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438467608) (lf 137998239465486) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326217) (lf 1062958372837965832) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 129752304910356) (lf 11074183301)) (node (lf 11745419399) (lf 1008913531800387648) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 7896161313535881281566) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258181) (lf 15973179502) (lf 7047258181) (lf 7047258181))) (node (node (lf 3020136461) (lf 3383707) (lf 101166881374256) (lf 3020136461)) (node (lf 61026184060967) (lf 98959536488464) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 7822230230848925761582) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735087) (lf 882806692436803640) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108257235091) (lf 1143997876692082712) (lf 1153012775078117412) (lf 117108257235091)) (node (lf 64324987412517) (lf 783709901133512728) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 936833943771676680) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753864818872) (lf 140753058881640) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 828746454143238280) (lf 116561319460904) (lf 1044943972181147718) (lf 828746454143238280)) (node (lf 417835) (lf 6641611578635998052380) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130504671472320532) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 1062930885315297292) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 17181098006) (lf 11208302727)) (node (lf 57727649128485) (lf 1008922871206674499) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704818693) (lf 963865983540641832) (lf 5704818693) (lf 5704818693)) (node (lf 1892455) (lf 1130511269615927332) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750407) (lf 4496621584) (lf 130854232637496) (lf 25840603750407)) (node (lf 96218744414351) (lf 864786790262095888) (lf 96218744414351) (lf 96218744414351)) (node (lf 614411) (lf 7379562419573154644020) (lf 614411) (lf 614411)) (node (lf 1657385142991847472) (lf 1130512371275055172) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7822230220957683957892) (lf 864776894858919964) (lf 129753378652196) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 7379481339386699038744) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 698139315498287116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304358887615) (lf 675614716802023432) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103914386137229) (lf 954857689941966892) (lf 1108013059601662040) (lf 103914386137229)) (node (lf 2056347) (lf 8265006121918684200988) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 16845553686) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 1062957273594757132) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1062946278612533262) (lf 1138823)) (node (lf 319523) (lf 1144021519413788718) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 6641602572536254922782) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 140747891458070) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 79791760605869320014209030) (lf 3260777) (lf 140747555405846) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 900803493189845008) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 1144037459110920232) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 891803996086911014) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 123151745310736) (lf 127557308317776) (lf 44533509398541)) (node (lf 26941055115281) (lf 1144024264971190288) (lf 26941055115281) (lf 26941055115281)) (node (lf 1071978771065159878) (lf 9371909865326282195008) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1684415537856004182) (lf 1130537660177088582) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 118208171532435) (lf 810737553727979550) (lf 140753327407142) (lf 118208171532435)) (node (lf 1107989974287270038) (lf 9371909843336049639448) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287348821) (lf 698140415144149006) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 1062940780651659272) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 9932832788) (lf 2483134469)) (node (lf 125905692565637) (lf 1144013269854871604) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 7822230222052832739358) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 13288824902) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3342711) (lf 135250937036836) (lf 11476787339)) (node (lf 130304812916909) (lf 86864103194640) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745221) (lf 7896071249239915102252) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 882802294390292528) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074131) (lf 864780748853870616) (lf 2097388) (lf 46730922074131)) (node (lf 3557187603) (lf 8264843990133075312664) (lf 3557187603) (lf 3557187603)) (node (lf 6510223377) (lf 738675560167014408) (lf 6510223377) (lf 6510223377)) (node (lf 17249001705) (lf 15838412827) (lf 17249001705) (lf 17249001705))) (node (node (lf 48932092846101) (lf 1144001175226966046) (lf 1153030369411907652) (lf 48932092846101)) (node (lf 1581241) (lf 900805692213231644) (lf 1581241) (lf 1581241)) (node (lf 680011) (lf 1098963530759962638) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 1062963870396186632) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 1153049057888632852) (lf 1006706695)) (node (lf 26940786663461) (lf 954873085252239432) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620096901296) (lf 9371909846634584522782) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 16510050422) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3539327) (lf 11811881008) (lf 774704907278172292)) (node (lf 91277957943850287122169894) (lf 117653515862032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 7379562416274619760686) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718439) (lf 936849887965347896) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339658901) (lf 878288799225069596) (lf 1153018272636338212) (lf 99516339658901)) (node (lf 64324987297813) (lf 963853888912687128) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486623812) (lf 1044920334828765192) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3113076) (lf 1130538762373087342) (lf 3113076) (lf 3113076))) (node (node (lf 237595) (lf 123156241842216) (lf 1062977068696666182) (lf 237595)) (node (lf 1548459) (lf 7895990175650529263644) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 936833944576983060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 96766418878476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 738672808166719510) (lf 13355835527)) (node (lf 31339370061833) (lf 1144030866671910996) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377182341) (lf 954862082686615592) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 137999715860516) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 95668450738192) (lf 108864805060676) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 1008901980485435408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5033730061) (lf 9371810779537410097204) (lf 5033730061) (lf 5033730061)) (node (lf 16443662547) (lf 138001863344196) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830433718291) (lf 954852741669879836) (lf 140753327390756) (lf 47830433718291)) (node (lf 9002857884217955877012) (lf 9371729699350954491928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 738675560435449868) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445881521099197104318) (lf 91268592222216) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282651873428) (lf 1008900885470511148) (lf 17181802584) (lf 990895282651873428)) (node (lf 4362575917) (lf 8265042150715703230492) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 792718756635082774) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 140753327194124) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 96766553096206) (lf 155653)) (node (lf 10551816850382935736334) (lf 810743601377476654) (lf 1071986469256413288) (lf 10551816850382935736334)) (node (lf 499765) (lf 8265105201110486532124) (lf 499765) (lf 499765)) (node (lf 17114587295) (lf 1130512368188047382) (lf 17114587295) (lf 17114587295))) (node (node (lf 1122313) (lf 3473761) (lf 8560036930209727168534) (lf 1122313)) (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276495052932) (lf 963875879145439272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 1098968479434702884) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 107215269134352) (lf 134153572876356) (lf 11745222791)) (node (lf 26941189365801) (lf 963869282075574288) (lf 26941189365801) (lf 26941189365801)) (node (lf 182523896823820) (lf 8265105214304626065460) (lf 182523896823820) (lf 182523896823820)) (node (lf 7852433461) (lf 1130537660042870852) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256777027746147745798) (lf 963856087936163868) (lf 8560118003799113007142) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 7379562404179991855128) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038939215151174) (lf 891797947766325260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 114358336749576) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335435) (lf 3391803) (lf 82473304375316) (lf 1335435)) (node (lf 1400995) (lf 900818886352986164) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 8264916051025648255006) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 11141341222) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3408241) (lf 91270471270436) (lf 900803497552822404)) (node (lf 11068316686594672459788) (lf 711654505045000208) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 57729259987013) (lf 7895990184446622285868) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 1044926383417786406) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389090457605750796) (lf 734172511369134104) (lf 15570108504) (lf 10035389090457605750796)) (node (lf 35737416572945) (lf 1144031961552699408) (lf 35737416572945) (lf 35737416572945)) (node (lf 1071978770662473870) (lf 9371954905720602493000) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023667) (lf 138002668650576) (lf 2023667) (lf 2023667))) (node (node (lf 14429642887) (lf 900806791725080606) (lf 9003056039848619868208) (lf 14429642887)) (node (lf 35737953542185) (lf 6641539521041959993372) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106505241) (lf 792718756098211854) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 1062950676256456712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 17181081620) (lf 9463472261)) (node (lf 1026919682161262724) (lf 954868685058244672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187618913452080) (lf 7822284265248361283614) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 1269848) (lf 1925283) (lf 1925283))) (node (node (lf 1140957195) (lf 3391869) (lf 114360350015526) (lf 1140957195)) (node (lf 8707709976289488486564) (lf 900806791724777488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 8265096202707324796972) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906717868) (lf 138000521166896) (lf 15906717868) (lf 15906717868))) (node (node (lf 46732801155093) (lf 954852741401444376) (lf 17181884534) (lf 46732801155093)) (node (lf 1466515) (lf 6641539518842936737816) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 1130500272620437512) (lf 14430150867) (lf 14430150867)) (node (lf 16443580601) (lf 138005084799064) (lf 16443580601) (lf 16443580601))) (node (node (lf 84122774184073) (lf 107214061027368) (lf 1044942872669519940) (lf 84122774184073)) (node (lf 12953526425) (lf 6641602571436743295004) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1130493676355878932) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 1062977064535916552) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 101165136543766) (lf 2617368583)) (node (lf 26940786663433) (lf 1144024264971190339) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 963864884028997672) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 747687708499165220) (lf 16443613413) (lf 16443613413))) (node (node (lf 94568470126724) (lf 89620666875920) (lf 17181311024) (lf 94568470126724)) (node (lf 97318524510351) (lf 864785690750451728) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 8265042160611307880494) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449944145) (lf 1130531062167699512) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 1153022670682914852) (lf 99516339626117)) (node (lf 134702322573477) (lf 7084324427007554584600) (lf 134702322573477) (lf 134702322573477)) (node (lf 117112149942421) (lf 1098963530357309448) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 5534689829625983565832) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 139651063988264) (lf 1044949469739286608) (lf 1269907)) (node (lf 1564827) (lf 7822230220953321111580) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1071941933398343700) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 15838838796) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 114358739402766) (lf 548883)) (node (lf 855771350710796430) (lf 864786790463569966) (lf 140753864851572) (lf 855771350710796430)) (node (lf 12953559221) (lf 783713199668396062) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 1044920335768289302) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 22541666230281) (lf 3162467) (lf 1153029266813255702) (lf 22541666230281)) (node (lf 11611234443) (lf 702645106632753168) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 963880277192015912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 140754334023716) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 116561319460880) (lf 13288276038) (lf 26939175854093)) (node (lf 35737416622121) (lf 954868679756480528) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966988999) (lf 7896107289032050409536) (lf 14966988999) (lf 14966988999)) (node (lf 16443547861) (lf 1130517868967493702) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421443301511) (lf 1008913529384468508) (lf 891803991590617126) (lf 87421443301511)) (node (lf 16577405079) (lf 9371810764144247308312) (lf 16577405079) (lf 16577405079)) (node (lf 135804116066455) (lf 1044920335097200652) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 135249057988616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 90169885884436) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 963869287243235380) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 7379481342685233922078) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 16845766704) (lf 942147) (lf 942147))) (node (node (lf 109961364447364) (lf 3277173) (lf 108862657576996) (lf 109961364447364)) (node (lf 95119232770189) (lf 810733698323546128) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 7379508371979579588652) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 1098969578946330662) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 89620398538776) (lf 2097240) (lf 1543675923)) (node (lf 106114751783085) (lf 6346382606463792283672) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436416017) (lf 9371954913417183887446) (lf 5436416017) (lf 5436416017)) (node (lf 16577781975) (lf 1130534362313244752) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 963857187447529502) (lf 1044936275599753272) (lf 31337759301653)) (node (lf 1405158271937314840) (lf 7895918118056491204636) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287234073) (lf 1130512367651176462) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 8560172030501967134728) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 9002758786880050085908) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 963877535526600768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728433) (lf 7822320294045380313118) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 1933339) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3020038157) (lf 3506557) (lf 134151559610406) (lf 3020038157)) (node (lf 8707709976289488437388) (lf 1144001175226662928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754527527676485877768) (lf 9371954890327439704108) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523735147) (lf 1130537658700693552) (lf 8523735147) (lf 8523735147))) (node (node (lf 83418980840614172431630340) (lf 1008889885857701912) (lf 8560036937906308562980) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 7895918115857467949080) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 1130511267736879112) (lf 16309182611) (lf 16309182611)) (node (lf 140753999134904) (lf 1071984265065775208) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 828746454143238280) (lf 109955995164712) (lf 1153049061109858372) (lf 828746454143238280)) (node (lf 516147) (lf 7895981168451274506268) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 792718756500865044) (lf 2056415) (lf 2056415)) (node (lf 3178773) (lf 1153056753664835592) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 127553416003606) (lf 4765048839)) (node (lf 57727112241161) (lf 963886874261880899) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 864786790262095912) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 828752501791981604) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226311) (lf 86865915133968) (lf 12348751928) (lf 25839664226311)) (node (lf 105015240155279) (lf 1008900880973791248) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249731208) (lf 8265105211006091182126) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317522337872) (lf 1130537659237564472) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7822122132367603810436) (lf 810733699330375708) (lf 8560181053094384680996) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 9371720692151699734552) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 140747891343368) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884026638398) (lf 1153002877594271752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1279038238836817932) (lf 864785690951942188) (lf 1153049061915164752) (lf 1279038238836817932)) (node (lf 2056371) (lf 7379562406379015110684) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1130538756333289492) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 6493992581253686394892) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 130851414065166) (lf 1204357)) (node (lf 8191210140077751713934) (lf 1008901980485607470) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1008893184392364062) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 1098963531296833558) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 1153035863883120662) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 783709901133381648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 1144030862041055272) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1130504672680280102) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398543) (lf 117660831105040) (lf 135253218738246) (lf 44533509398543)) (node (lf 4362477615) (lf 954873077803057168) (lf 4362477615) (lf 4362477615)) (node (lf 14966988943) (lf 8265096213702441074752) (lf 14966988943) (lf 14966988943)) (node (lf 2023543) (lf 138004548599878) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879239) (lf 89620801191966) (lf 140748629147686) (lf 118207768879239)) (node (lf 16577257623) (lf 7896161310237346398232) (lf 16577257623) (lf 16577257623)) (node (lf 1108003719927611542) (lf 1107970729880502284) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3285391) (lf 8781388844198808289288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 107762072190996) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 1008905279020490804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 9371729702649489375262) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3252619) (lf 15839035428) (lf 9597722763)) (node (lf 97318390243469) (lf 963856087935844368) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852101) (lf 9371756731943835041836) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 140754334040102) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 783709901133471768) (lf 15973843054) (lf 14161191059)) (node (lf 12886352046) (lf 7379400274593406222360) (lf 12886352046) (lf 12886352046)) (node (lf 6510223433) (lf 698140414741495816) (lf 6510223433) (lf 6510223433)) (node (lf 16577781975) (lf 140751448268880) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846103) (lf 1008893184392585246) (lf 140753327554616) (lf 48932092846103)) (node (lf 12416622745) (lf 783712100156768284) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210304249880) (lf 1044920335231418382) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 1153030365385375752) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 140747421188116) (lf 13221666949)) (node (lf 15503581351) (lf 1144019866924638272) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151800) (lf 8265096195010743402526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 16846274670) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 107763951239216) (lf 80999653353768227677749252)) (node (lf 61026184060943) (lf 105557411561488) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 7896017207143898185774) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718443) (lf 1130511270958104632) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626131) (lf 1144021517937393688) (lf 6789194542823244169252) (lf 99516339626131)) (node (lf 31339638464533) (lf 810731499300388888) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1130517864806744072) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 138005085782132) (lf 2089211) (lf 2089211))) (node (node (lf 101165338640520) (lf 117653516083240) (lf 129755660353606) (lf 101165338640520)) (node (lf 11584834534455200006170) (lf 7084333436405832597532) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 882790749048438804) (lf 1728667) (lf 1728667)) (node (lf 3326231) (lf 1062931984826941452) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 6125057705276382412822) (lf 13355786375)) (node (lf 31338833158153) (lf 1008922877850550356) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 1008901980485435432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 891802896575283236) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961376916589078724614) (lf 13086556176) (lf 134152767569976) (lf 9961376916589078724614)) (node (lf 131403384971431) (lf 900815587817930768) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 7822284277342989189172) (lf 1925323) (lf 1925323)) (node (lf 202317119488048) (lf 936856485035114564) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 7822230220957885309060) (lf 878307490923020316) (lf 1107975676206186532) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 7822203197156533583896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 698140415009931276) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099734106334) (lf 1062931984558505992) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 121506572181645) (lf 963864884028997667) (lf 140753058463832) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 9371810766343270563868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 738675561106538518) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 129751768039436) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1153022669206519822) (lf 1204359)) (node (lf 352291) (lf 864790088797028387) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 7084324430306089467934) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 140754333909014) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 1062977065475440662) (lf 79791760605869320014209028)) (node (lf 90671650296583557193433100) (lf 954846689523597328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 6641611587432091074604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 123158389325840) (lf 15839395920) (lf 44533509398537)) (node (lf 3288703017) (lf 963886874261880848) (lf 3288703017) (lf 3288703017)) (node (lf 999913480043151502) (lf 9371954901322555981888) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1684411689229664342) (lf 1107994370387132486) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 14429642899) (lf 810734798842003486) (lf 8560118009296671146032) (lf 14429642899)) (node (lf 1107986675349635222) (lf 9371954879332323426328) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106603593) (lf 10403037198) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 1153012773199069192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 127553281785876) (lf 4630618117)) (node (lf 125906229436549) (lf 1144021519816441908) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 7896017198347805163550) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 16845946950) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3449251) (lf 17181212708) (lf 13624270987)) (node (lf 130304007577741) (lf 774706000279355408) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166948361) (lf 8265006130714777223212) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 891809493645049904) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 864774695835664408) (lf 135255903092846) (lf 29139004465171)) (node (lf 11289920812058490978322) (lf 9371648634557661675544) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15101206729) (lf 1130493675550572552) (lf 15101206729) (lf 15101206729)) (node (lf 17249001657) (lf 16846258264) (lf 17249001657) (lf 17249001657))) (node (node (lf 48932092846089) (lf 1144021518340046878) (lf 936856480538820676) (lf 48932092846089)) (node (lf 1515673) (lf 954848888546983964) (lf 1515673) (lf 1515673)) (node (lf 1558297153620230170) (lf 698140415546802196) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3293455) (lf 1153035862943596552) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 140753327259668) (lf 1543577607)) (node (lf 31338833174565) (lf 963880277192015939) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 9371954882630858309662) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 16846340214) (lf 15906709733) (lf 15906709733))) (node (node (lf 85771370446980) (lf 98966985793588) (lf 127555160834096) (lf 85771370446980)) (node (lf 91277957880799342247591950) (lf 123151745089552) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035269) (lf 7822284274044454305838) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 1130517868027969592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 89620666974236) (lf 7305739405685070168100) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 1008889885857480728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544182333624451366932) (lf 1130531058946473992) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 25502318652) (lf 140753461534830) (lf 25502318652) (lf 25502318652))) (node (node (lf 253979) (lf 123151745310760) (lf 9076843028238220197958) (lf 253979)) (node (lf 1548443) (lf 8264925057125391384604) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 85222083985428) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 101164465455116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8560027923010472411158) (lf 11208417415)) (node (lf 57728186064937) (lf 1008923970718318659) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276696404162) (lf 963869282075574312) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 1044925283906158628) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480971) (lf 107214061027344) (lf 114362363281476) (lf 10671480971)) (node (lf 8781505959783715651750) (lf 1144009971319816208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436383245) (lf 7822320306140008218676) (lf 5436383245) (lf 5436383245)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836387863) (lf 954848888547205148) (lf 6789194543922755797030) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7084360455804573614104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 747682759690207244) (lf 65426915254343) (lf 65426915254343)) (node (lf 9408965512754617893054) (lf 96766150443016) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873420) (lf 1008900880973979692) (lf 140753461166168) (lf 990895282651873420)) (node (lf 4362575901) (lf 9371846795140289593372) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 1130500273559961622) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 81373390077966) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286727) (lf 3244331) (lf 101164599672846) (lf 286727)) (node (lf 10551960982613777399830) (lf 878300895061114926) (lf 1099008067020685416) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 9371909845535072895004) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 936833944711200790) (lf 1843297) (lf 1843297))) (node (node (lf 13745036271623) (lf 3490145) (lf 828744800714293270) (lf 13745036271623)) (node (lf 3020251147) (lf 1144037461594194016) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 1008911876090232872) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130537657895387172) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 109955995164688) (lf 135253084520516) (lf 11745353871)) (node (lf 35737416622125) (lf 1008905279020367888) (lf 35737416622125) (lf 35737416622125)) (node (lf 182524299477004) (lf 9371909858729212428340) (lf 182524299477004) (lf 182524299477004)) (node (lf 13724904574675183108148) (lf 1107993270875504708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301523) (lf 963877533110681628) (lf 1062950678269722662) (lf 87421443301523)) (node (lf 16577454265) (lf 7822284261949826400280) (lf 16577454265) (lf 16577454265)) (node (lf 103366625961301253300994070) (lf 1130512367516958732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304291655872) (lf 9127526408) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597579) (lf 3350935) (lf 6789077440436839301140) (lf 1597579)) (node (lf 1466531) (lf 900827139937992756) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 9371720695450234617886) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 16845684774) (lf 942183) (lf 942183))) (node (node (lf 109960357789828) (lf 3457393) (lf 96768029491236) (lf 109960357789828)) (node (lf 97318390292645) (lf 85764591550480) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 8264925065921484406828) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 138004548337702) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389090457605750792) (lf 702645109250031640) (lf 1933400) (lf 10035389090457605750792)) (node (lf 4362477609) (lf 1144037459110920208) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 1044949473161969744) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 900827138461597726) (lf 1099008063262588976) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 7084261378811794538524) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 828747553117241358) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 1153022668803866632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 6125057704176870785044) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389105) (lf 7896071241543333707806) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 2056280) (lf 1990851) (lf 1990851))) (node (node (lf 1140957189) (lf 3416479) (lf 11140792358) (lf 1140957189)) (node (lf 8707655931444491223180) (lf 954849988058529808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 9371900847131911159852) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307833233580) (lf 1044931880975925296) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465157) (lf 954846689523949592) (lf 6494001601647080685604) (lf 29139004465157)) (node (lf 1990835) (lf 7084261376612771282968) (lf 1990835) (lf 1990835)) (node (lf 14295916691) (lf 828747552714588168) (lf 14295916691) (lf 14295916691)) (node (lf 17248886969) (lf 138005219033176) (lf 17248886969) (lf 17248886969))) (node (node (lf 101715094462613) (lf 98966985670696) (lf 129755526135876) (lf 101715094462613)) (node (lf 516157) (lf 7084324429206577840156) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 3490065) (lf 1153049057083326472) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 108861718052886) (lf 4764852231)) (node (lf 57727649128487) (lf 1144024269602144328) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 1008900880973791272) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1130494776941264932) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 85766403489808) (lf 107764488110136) (lf 1171471)) (node (lf 105015240155303) (lf 900814488306286608) (lf 105015240155303) (lf 105015240155303)) (node (lf 936859236700815496) (lf 9371846805035894243374) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449944113) (lf 138004548485176) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108525670533) (lf 783712101566103580) (lf 7305793448880598712356) (lf 117108525670533)) (node (lf 103916265447589) (lf 7822194189957278826520) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319253) (lf 1130537656016338952) (lf 134704470319253) (lf 134704470319253)) (node (lf 1720444884563640414) (lf 81372987424776) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269899) (lf 783720896249823267) (lf 129756331442256) (lf 1269899)) (node (lf 2056383) (lf 7896017197248293535772) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1098963531162615828) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 134149814779916) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 9530179598) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 878307492130979886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 864777994169024542) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818520) (lf 138004548206614) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 40133852274697) (lf 3195235) (lf 8560181045397803286550) (lf 40133852274697)) (node (lf 15772000427) (lf 711652306021711888) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 1008916274136809512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 792724804284579878) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 117653515821072) (lf 127556637229126) (lf 44531361898509)) (node (lf 26941189333009) (lf 963875879145439248) (lf 26941189333009) (lf 26941189333009)) (node (lf 16040730823) (lf 8265042170506912530496) (lf 16040730823) (lf 16040730823)) (node (lf 16443547829) (lf 108862053744710) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671562903) (lf 1144003926019784732) (lf 1044926379995103270) (lf 10671562903)) (node (lf 12013854871) (lf 7822320290746845429784) (lf 12013854871) (lf 12013854871)) (node (lf 1108007568553951430) (lf 138004548124684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3219847) (lf 17180983304) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3506497) (lf 91269397528596) (lf 1089541)) (node (lf 55528894341157) (lf 963869282075697204) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564847) (lf 7822203200455068467230) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 12349300792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3309941) (lf 114360215797796) (lf 1138699)) (node (lf 130303739125925) (lf 864776894657298448) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 7822230229749414133804) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 1130537658029604902) (lf 1925227) (lf 1925227))) (node (node (lf 82814444134824463330082835) (lf 83567380332568) (lf 15839592552) (lf 82814444134824463330082835)) (node (lf 105564995961004) (lf 6420169582758764707864) (lf 105564995961004) (lf 105564995961004)) (node (lf 794705) (lf 698134917183275016) (lf 794705) (lf 794705)) (node (lf 2023655) (lf 1098992668690514000) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346069) (lf 963859941058854942) (lf 129754720829496) (lf 48929945346069)) (node (lf 1405154423310975000) (lf 8264852999531353325596) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210438565960) (lf 936833944174329870) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260681) (lf 1062957273326321672) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 1062946279015186452) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 1008911880586788928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197695665) (lf 8265042151815214858270) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1933467) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888517) (lf 3539325) (lf 135251071254566) (lf 24740957888517)) (node (lf 1433647) (lf 94560953106448) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485861384) (lf 7084360467899201519662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523735143) (lf 140749300785200) (lf 8523735143) (lf 8523735143))) (node (node (lf 86321931657363) (lf 1008913529116033048) (lf 1062940782530707492) (lf 86321931657363)) (node (lf 64325255864371) (lf 8264852997332330070040) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 891797947497889800) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135256306679992) (lf 1130537662458789992) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 84122707067016) (lf 109964249595944) (lf 1153056757691367492) (lf 84122707067016)) (node (lf 516139) (lf 8264916049926136627228) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1130500273425743892) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 78074720927756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3293529) (lf 134150485868566) (lf 9597689991)) (node (lf 31339370061861) (lf 963886881576763476) (lf 31339370061861) (lf 31339370061861)) (node (lf 5704851525) (lf 900815587817930792) (lf 5704851525) (lf 5704851525)) (node (lf 15369543845) (lf 1130504672546062372) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 107212987154448) (lf 127555697705016) (lf 25840603766799)) (node (lf 131404458762415) (lf 1144008871808172048) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 202317522337840) (lf 1130538758749208632) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 7822230220957885309074) (lf 878300893853155356) (lf 9076689887159191650340) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 6641611576436974796824) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 140754333794312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884494345342271550) (lf 82472499068936) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279055281468424212) (lf 878307491996762156) (lf 1099008065410072656) (lf 1279055281468424212)) (node (lf 1400987) (lf 7822284264148849655836) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 10066550806) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 1062946278478315532) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 135249460641806) (lf 1335429)) (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 12684992669) (lf 1144001175226744862) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 1107970730551590934) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 1044917583902081046) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 810731499300257808) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 1008923970718318632) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 882796796832153638) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175837705) (lf 123151745048592) (lf 17181491270) (lf 26939175837705)) (node (lf 3288719377) (lf 963880277192015888) (lf 3288719377) (lf 3288719377)) (node (lf 16040730767) (lf 9371900858127027437632) (lf 16040730767) (lf 16040730767)) (node (lf 69826975260759) (lf 1071965573368102982) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429659287) (lf 774706001822973982) (lf 1062977066549182502) (lf 14429659287)) (node (lf 855785096216887446) (lf 9371900836136794882072) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1108007568553853078) (lf 140747891376140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 1153011673687425032) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 108861583835156) (lf 4630585349)) (node (lf 99517413499013) (lf 1008913530995081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 7084360459103108497438) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3277175) (lf 130852890460196) (lf 11476770955)) (node (lf 130304007577765) (lf 1008892084880637968) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 7379562415175108132908) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 828759098861748272) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 810737553325326360) (lf 16376496244) (lf 7748434236364146507923)) (node (lf 12886352044) (lf 7822122132363240767512) (lf 12886352044) (lf 12886352044)) (node (lf 53331750363153) (lf 10402988040) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001717) (lf 127553751547992) (lf 17249001717) (lf 17249001717))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 1153052358839484472) (lf 31337759285257)) (node (lf 1515701) (lf 810733698323644444) (lf 1515701) (lf 1515701)) (node (lf 778323) (lf 1071941932995690510) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 936823495189987336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 1062977065341222932) (lf 13221798021)) (node (lf 127005338427527) (lf 1144021520621748288) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151792) (lf 9371900839435329765406) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564549) (lf 16375832692) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3473791) (lf 108863462883376) (lf 95118293049483)) (node (lf 61026049777679) (lf 109955994943504) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 8264952088618760306734) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773485231) (lf 891813891691561016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 734173611149213724) (lf 8560081973902582349860) (lf 117108525670547)) (node (lf 64325255864357) (lf 864774695634141208) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 85221278679048) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056435) (lf 1099009161364930670) (lf 2056435) (lf 2056435))) (node (node (lf 101165338624136) (lf 117660831105064) (lf 1098987168514900038) (lf 101165338624136)) (node (lf 1564861) (lf 7379481341585722294300) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1130511268542185492) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 90169349013516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 6789140491931134230550) (lf 10134610055)) (node (lf 57728185999397) (lf 1144030864524427348) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 1144009971319816232) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 1130512369127571492) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448974183116652550) (lf 94568939094032) (lf 135252279214136) (lf 9961448974183116652550)) (node (lf 131404458746023) (lf 954858784151683088) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663115) (lf 7896071253637961613364) (lf 1663115) (lf 1663115)) (node (lf 7986913395) (lf 1130517868833275972) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 900805692213452828) (lf 1062977066414964772) (lf 1237015)) (node (lf 9002857885867424759956) (lf 7895990173451506008088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 10403020812) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445881521099734106302) (lf 1153003977105915912) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 846763051944411276) (lf 963864884029186092) (lf 130857722298456) (lf 846763051944411276)) (node (lf 1548349) (lf 7822320292945868685340) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 1130493676490096662) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 140746884317196) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 129751902257166) (lf 1335431)) (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 7379472335485979164702) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668560) (lf 11006148635) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370119) (lf 3342697) (lf 9076843001849941131286) (lf 110511187370119)) (node (lf 11068316686594672508964) (lf 963853888912556048) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1646665) (lf 7084333445201925619756) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 936839992360697894) (lf 7047274569) (lf 7047274569))) (node (node (lf 10035244958226898321416) (lf 139648916504592) (lf 130855843250256) (lf 10035244958226898321416)) (node (lf 35737416605713) (lf 1008922871206674448) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074081079438) (lf 8265096218100487585864) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1684415537855905878) (lf 1130538759688732742) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 10671546503) (lf 864777994168983582) (lf 9002839867066505691184) (lf 10671546503)) (node (lf 1107989974287171734) (lf 711654505716105244) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106603545) (lf 16845488142) (lf 48934106603545) (lf 48934106603545)) (node (lf 3416479) (lf 9002803816279254106120) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 15838904340) (lf 2483200005)) (node (lf 810742502000967812) (lf 900825489529700416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047702584) (lf 8264952079822667284510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 13959299099) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 96768163708966) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 783713199668314128) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 9371810775139363586092) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906717924) (lf 936845489918836784) (lf 15906717924) (lf 15906717924))) (node (node (lf 46732801122323) (lf 878307490654584856) (lf 17181818990) (lf 46732801122323)) (node (lf 1482931) (lf 711652306692849688) (lf 1482931) (lf 1482931)) (node (lf 15034097864) (lf 747682759421771784) (lf 15034097864) (lf 15034097864)) (node (lf 16577798329) (lf 130852286480472) (lf 16577798329) (lf 16577798329))) (node (node (lf 10330573011789929414664) (lf 94568939094056) (lf 8560226106682844512324) (lf 10330573011789929414664)) (node (lf 106115288703129) (lf 1008892084880736284) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 10403086356) (lf 1827037) (lf 1827037)) (node (lf 3326223) (lf 1044909887320686600) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1153055654958497812) (lf 2617319431)) (node (lf 22542605918217) (lf 963880284506996808) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 783720896249823272) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 2097179) (lf 16443580645) (lf 16443580645))) (node (node (lf 94567463469188) (lf 89620398407696) (lf 15839133744) (lf 94567463469188)) (node (lf 91277957943850287122169870) (lf 139646432772112) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 7896071250339426730030) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911023) (lf 101165472350264) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 107212853018652) (lf 828752497295687716) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 1143997876691861528) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 138004548091912) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25502318652) (lf 76974940848136) (lf 25502318652) (lf 25502318652))) (node (node (lf 221203) (lf 123158389325864) (lf 1153049061244076102) (lf 221203)) (node (lf 2056381) (lf 9371729701549977747484) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 137998642118676) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 108861046964236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 9076536757075279380502) (lf 13355901063)) (node (lf 57727649128457) (lf 1008923977362178134) (lf 57727649128457) (lf 57727649128457)) (node (lf 954873085387358340) (lf 1008905279020367912) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927751) (lf 138004548321316) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 98966985670672) (lf 13154058308) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 864790088797028368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 182524299526212) (lf 7896107282434980642868) (lf 182524299526212) (lf 182524299526212)) (node (lf 2007157) (lf 138004548583492) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 954870333855924252) (lf 8560081975002093977638) (lf 47830836371475)) (node (lf 12416606375) (lf 7379508360984463310872) (lf 12416606375) (lf 12416606375)) (node (lf 48934106488855) (lf 792718755963994124) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067233) (lf 101164197019656) (lf 17249067233) (lf 17249067233))) (node (node (lf 8117414155484147122316) (lf 1008913530458210348) (lf 1108019656671527000) (lf 8117414155484147122316)) (node (lf 532541) (lf 7896161312436369653788) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 82472901722126) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548871) (lf 3375405) (lf 107761669537806) (lf 548871)) (node (lf 10551960982613777399822) (lf 864786790262095907) (lf 1153055660595642472) (lf 10551960982613777399822)) (node (lf 499757) (lf 9371954881531346681884) (lf 499757) (lf 499757)) (node (lf 53332690018385) (lf 85222218203158) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 22541129293831) (lf 3514795) (lf 8560117995003019984918) (lf 22541129293831)) (node (lf 90068884478223274941366282) (lf 1144037459110920259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027736550504451858498) (lf 1144019866924613672) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 1130538757407031332) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 116559171977232) (lf 17181474884) (lf 783713206178758790)) (node (lf 26941189365777) (lf 1144013269854748688) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027415751) (lf 9371954894725486215220) (lf 14027415751) (lf 14027415751)) (node (lf 16443662549) (lf 140750642962500) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893331) (lf 1008895937198424092) (lf 9002839861568947552294) (lf 10268893331)) (node (lf 12416508055) (lf 7896071238244798824472) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151126) (lf 936833944040112140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 127552476479496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3375425) (lf 675621313871790100) (lf 1335443)) (node (lf 1351717) (lf 954862087988478004) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 6641611579735509680158) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 11811553307) (lf 843843) (lf 843843))) (node (node (lf 900803497552822404) (lf 3482023) (lf 101166076067876) (lf 900803497552822404)) (node (lf 97318390292621) (lf 774704900767711248) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852103) (lf 9371729710346070769708) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 1071947981182058534) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457605734408) (lf 734173610880778264) (lf 16375513176) (lf 10035389090457605734408)) (node (lf 3288670225) (lf 5829873772398985314328) (lf 3288670225) (lf 3288670225)) (node (lf 6510223433) (lf 9371909876321398472788) (lf 6510223433) (lf 6510223433)) (node (lf 17114783959) (lf 138004548681808) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 954852741804097566) (lf 140753327489072) (lf 1253401)) (node (lf 31339638497305) (lf 7379409283991684235292) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332377) (lf 882790748645785614) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7674728314962298044424) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 9002749779680795328532) (lf 11074084997)) (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 8265006123018195828766) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 15570526312) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3441021) (lf 127554489745446) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 963857187447488528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135754527527676485877828) (lf 8265105209906579554348) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906668716) (lf 1130531061630828592) (lf 15906668716) (lf 15906668716))) (node (node (lf 46732801187861) (lf 963853888912908312) (lf 6789149506826970382372) (lf 46732801187861)) (node (lf 16308920467) (lf 7379409281792660979736) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1130504670667014152) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134952) (lf 17181139032) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 101715094462601) (lf 105564055535656) (lf 1107993268392230980) (lf 101715094462601)) (node (lf 499755) (lf 7379472334386467536924) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 3522833) (lf 1099008060578234376) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3178841) (lf 114359276273686) (lf 2617434119)) (node (lf 31338833174537) (lf 963886874261880867) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 1144008871808172072) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 792723704772952100) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 107212852920336) (lf 108863999754296) (lf 17043571204107)) (node (lf 97318524477583) (lf 954857684640038928) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044945627757707400) (lf 7896161322331974303790) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449747505) (lf 1071957876786708536) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136348821) (lf 878297595318222876) (lf 882795692824231972) (lf 117110136348821)) (node (lf 101716973625493) (lf 7895981166252251250712) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1107970729612066824) (lf 134705007206597) (lf 134705007206597)) (node (lf 1720444884563640382) (lf 666607517547266056) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1286173) (lf 810742501865848876) (lf 140751447720016) (lf 1286173)) (node (lf 1466539) (lf 8264952078723155656732) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1130537656821645332) (lf 8523620447) (lf 8523620447)) (node (lf 3440927) (lf 135249326424076) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 127552879132686) (lf 1106053)) (node (lf 999903581552459926) (lf 900815593925050414) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 900806791724859422) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 1071941933532561430) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 40134926016521) (lf 3228003) (lf 9002902903167637831702) (lf 40134926016521)) (node (lf 11745452171) (lf 83565568262160) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 1144024264971190312) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 1130500274633703462) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 117658683621392) (lf 15839313990) (lf 26939175854089)) (node (lf 3288719401) (lf 1008911876090232848) (lf 3288719401) (lf 3288719401)) (node (lf 14027382927) (lf 9371846814931498893376) (lf 14027382927) (lf 14027382927)) (node (lf 16443416757) (lf 138001997561926) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171548823) (lf 1144000075715338268) (lf 129753512869926) (lf 118208171548823)) (node (lf 16577355927) (lf 8265042148516679974936) (lf 16577355927) (lf 16577355927)) (node (lf 999917328870719638) (lf 1071941932861472780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227907) (lf 738665111585325064) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3522881) (lf 96766955749396) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 963877534721294388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564831) (lf 7895990176750040891422) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 16845832248) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3162487) (lf 11006574628) (lf 1006739467)) (node (lf 130303739125901) (lf 900805692213133328) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 7896017206044386557996) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960523) (lf 1130538757541249062) (lf 7449960523) (lf 7449960523))) (node (node (lf 10134659219) (lf 774708756306296856) (lf 135255500439656) (lf 10134659219)) (node (lf 11879694508) (lf 6641530511643681980440) (lf 11879694508) (lf 11879694508)) (node (lf 6510223377) (lf 698136016694919176) (lf 6510223377) (lf 6510223377)) (node (lf 2023639) (lf 1130537660848177232) (lf 2023639) (lf 2023639))) (node (node (lf 31337759301641) (lf 963857187447791646) (lf 1062977067757142072) (lf 31337759301641)) (node (lf 1405158271937216536) (lf 9371657643955939688476) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 12691760790363645214744) (lf 85221681332238) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293449) (lf 1153029265873731592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 9002839851673342902292) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1008911876090257472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 9371846796239801221150) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 2056428) (lf 7852597349) (lf 7852597349))) (node (node (lf 1946263557) (lf 3359103) (lf 17181229094) (lf 1946263557)) (node (lf 26941189316623) (lf 95660598951952) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 7379508373079091216430) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927727) (lf 140754334122032) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 1144003925751349272) (lf 9002758795676143108132) (lf 99516071190675)) (node (lf 29140480991253) (lf 9371657641756916432920) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1130512367248523272) (lf 1744981) (lf 1744981)) (node (lf 140753999036600) (lf 1108013062084804712) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 101165338640532) (lf 116559171977256) (lf 1153035867104346182) (lf 101165338640532)) (node (lf 516123) (lf 9371720694350722990108) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 828747553519894548) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 135249997512726) (lf 10134560903)) (node (lf 26940786647049) (lf 1008922875703066708) (lf 26940786647049) (lf 26940786647049)) (node (lf 6778691653) (lf 954858784151683112) (lf 6778691653) (lf 6778691653)) (node (lf 9003074085041038983332) (lf 882795697320525860) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750411) (lf 10939072528) (lf 15839199288) (lf 25840603750411)) (node (lf 131403519221903) (lf 810743593928343568) (lf 131403519221903) (lf 131403519221903)) (node (lf 876619) (lf 9371954891426951331886) (lf 876619) (lf 876619)) (node (lf 202317522141232) (lf 891820488761327684) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 7822230218758660702340) (lf 864780749122306076) (lf 1044925280483475492) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 7084333434206809341976) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 698136016963354636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304358953199) (lf 6789077433839769534472) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1279055281468424204) (lf 954857684640038947) (lf 129757942186072) (lf 1279055281468424204)) (node (lf 2056363) (lf 7896071240443822080028) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 10403102742) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 1062950676524892172) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 6125057700878335901710) (lf 1597573)) (node (lf 303139) (lf 1144009973803499566) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 6420241643651337650206) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1130538756467507222) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 1098960780235833366) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 864774695634010128) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503909063) (lf 1144031961552699432) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 123156241842192) (lf 13959364688) (lf 44531361882121)) (node (lf 35737416605737) (lf 1008916274136809488) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040648847) (lf 8265105220901695832128) (lf 16040648847) (lf 16040648847)) (node (lf 69826975162455) (lf 1098987171132375110) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10671546515) (lf 783715955963707422) (lf 1153049059096592422) (lf 10671546515)) (node (lf 1107989974287270054) (lf 8265105198911463276568) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798001593970114710) (lf 698139315632504846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 747672310840082440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 114359142055956) (lf 1409392645)) (node (lf 125906229502117) (lf 1144013272338382900) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 7379508364282998194206) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 13288128539) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3309943) (lf 134151425392676) (lf 13624254603)) (node (lf 103915728511117) (lf 1144000075715018768) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1130504673351368752) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 810731500307120152) (lf 16510713974) (lf 1220629)) (node (lf 1466419) (lf 7895909108658213191704) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 16845438984) (lf 5436416017) (lf 5436416017)) (node (lf 16577896681) (lf 138004279394392) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945329673) (lf 1144003926154002462) (lf 891820484265033796) (lf 48929945329673)) (node (lf 12953526425) (lf 864776894657396764) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 1130534357884059662) (lf 778315) (lf 778315)) (node (lf 3211535) (lf 8560226073697495678984) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3490125) (lf 9003056024455457079316) (lf 1105927)) (node (lf 1035923583015338118) (lf 954873077803057219) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231119024) (lf 8265105202209998159902) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564517) (lf 16846323828) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3506559) (lf 114361021104176) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 116553870016528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 9371756733043346669614) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943791) (lf 1130512370469748792) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 711654507528044572) (lf 1062946280088928292) (lf 86321931657349)) (node (lf 64325255864341) (lf 900803493189976088) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 137997836812296) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 1108016360619688046) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 123151745089571) (lf 140750776631366) (lf 1269787)) (node (lf 1548467) (lf 7822203199355556839452) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130512368053829652) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 91268860657676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 7305649325995941199894) (lf 11208351879)) (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 900818886352863272) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 90170356072484) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879698046982) (lf 94562496643088) (lf 17181376568) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 963865983540641808) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436432397) (lf 8265006135112823734324) (lf 5436432397) (lf 5436432397)) (node (lf 16577896691) (lf 107762542116932) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044108140563) (lf 900827138327379996) (lf 1153049058962374692) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 8264925054926368129048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 16845471756) (lf 1761367) (lf 1761367)) (node (lf 9445881521099733975230) (lf 90169080578056) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990878240020267148) (lf 1008900880973791267) (lf 134156257230936) (lf 990878240020267148)) (node (lf 4362575925) (lf 7896107269240841109532) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 747682760361295894) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 1062977064804352012) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3326265) (lf 140747018534926) (lf 1597575)) (node (lf 1351843) (lf 864790088998453300) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 7822194193255813709854) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652176) (lf 11007123492) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110511187370117) (lf 3285391) (lf 1153049058022850582) (lf 110511187370117)) (node (lf 11068262641749675245580) (lf 1008889885857349648) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535120453701) (lf 7379481350381815316524) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274537) (lf 91269867700262) (lf 7047274537) (lf 7047274537))) (node (node (lf 10035389073414974177288) (lf 139646432993296) (lf 135253889826896) (lf 10035389073414974177288)) (node (lf 4362477613) (lf 1144030862041055248) (lf 4362477613) (lf 4362477613)) (node (lf 1071978771065159822) (lf 9371900862525073948744) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114783987) (lf 140750777180230) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532423) (lf 864777994370547742) (lf 936845485422542896) (lf 118208171532423)) (node (lf 1107989973884518550) (lf 6346391615862070296604) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287348809) (lf 738675560569667598) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 1153018270757289992) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 134150351650836) (lf 4630683653)) (node (lf 1026919682631049378) (lf 900825483422752832) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702576) (lf 9371756724247253647390) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 13959913552) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3219847) (lf 101166210285606) (lf 1155085)) (node (lf 130303739076749) (lf 810734797835190288) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 8265042159511796252716) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307833233580) (lf 1130517867491098672) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004497941) (lf 900803493190197272) (lf 135256305746036) (lf 29139004497941)) (node (lf 12148170899) (lf 6346391613663047041048) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 17248985321) (lf 138004682096728) (lf 17248985321) (lf 17248985321))) (node (node (lf 10330573028832560988180) (lf 107213926793256) (lf 1062963874422718532) (lf 10330573028832560988180)) (node (lf 12953526453) (lf 1144000075715117084) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 16845537300) (lf 1810643) (lf 1810643)) (node (lf 3375377) (lf 129751499603976) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 90170020102166) (lf 4764803079)) (node (lf 57727112241189) (lf 1008916274136809539) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 810742494416699432) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 2097307) (lf 15638241477) (lf 15638241477))) (node (node (lf 94568470126730) (lf 83567380201488) (lf 134152230699056) (lf 94568470126730)) (node (lf 91277957943850287122137102) (lf 783720896249823248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 8265006131814288850990) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718383) (lf 138001058037816) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235077) (lf 774708756574732316) (lf 8560118002699601379364) (lf 117108257235077)) (node (lf 101716973740197) (lf 6420241640352802766872) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 1071941932593037320) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3113020) (lf 6493884492663606050824) (lf 3113020) (lf 3113020))) (node (node (lf 1286299) (lf 139648916504616) (lf 9076897071433748742214) (lf 1286299)) (node (lf 1564851) (lf 7084360458003596869660) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 1044920335634071572) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 114358605185036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 6789149499130388987926) (lf 13356032135)) (node (lf 57728185999369) (lf 1144031964036055126) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 1144013269854748712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1071946881670430756) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 105564055535632) (lf 127556503011396) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 900818886352863248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1495239061718728716) (lf 8265042163909842763828) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7852679253) (lf 1071964473856475204) (lf 7852679253) (lf 7852679253))) (node (node (lf 47830836371463) (lf 963856087935901724) (lf 7305739406784581795878) (lf 47830836371463)) (node (lf 12416606359) (lf 8264952076524132401176) (lf 12416606359) (lf 12416606359)) (node (lf 65426915254295) (lf 828747552983023628) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249067201) (lf 107761266884616) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 140753863868504) (lf 1302559)) (node (lf 4094074925) (lf 8265096193911231774748) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 882790749182656534) (lf 2089183) (lf 2089183)) (node (lf 3260711) (lf 90169483231246) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p38336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199493a533d8cf201ac352933b8f12225299cc12f02dd4cde0598106a66b17e42ec533381660372995c15526554a36213928c8c3f16f430f53318be6186430fc5c10a31120e23185db0905187630f85bd0c394cbe2ee92e2a65b118c33484830bbe15ac221532b8bbe110a945c433251507ee0ef81faa65317dc30c53278166036a992c1e503be036a991c223051600aa990c76f0dc14c1602f9304a63f109c227483d8f4e1e263c4883d09154c7600e864aa6371a14245c45d09154c6622e806b09194c5e3f988ab913e22aa98ac33d07e54c4e1ed83ed05814c4611086930c954c3e91f87a6a61b1a4c0388256a61702543f8c7f1261322fc3d45307a47e2252982c45d09160254981c83d117a1e9a980ceeb06a6379a97fc06d0a354bf62ac92fb918e217e45d885ea5f31b7c083851a9187106421d479d91861e7443f860ca5ef0fec21e52f587fa1d6a979c67525e3117424352ef8fde4bb645e883ca5d74bac97690c704b242c2976c27104ca428a975d0a521b6097c85e4231842e08c2974c06f01454b9e03680730a354b96201875a8df31d5437c52e38be6186237cc6f90bb14b861a98653007a08ca40cc65109721a923fcc3ad0ff222f440c52df851202e408352dd825e05aa071c603086e1de206fc0df0022038a922c42f24894aee95d860ca5b71d4c2fd87310eed4b1e20c92c6a5b3101c3af52d787fa1794960c60f257710fc952c885110e20b2107c1e1041d49a62fa9268a51b0a2419582fca4d31d4c3c0858788561de222cc5870f3e1f9a0f6c5c50b7a08420b9c1d90c1a15540f6416d82da004c0b94457843e011c3358369048502ae22c83d508ad02a6055800f0151430603780a88f1b014c23e478b801a1e343c55013816e0372807c60f200f1dac7fdd21f10f936761959268903722043eac8bb0fa91fde21a92be875f197c23d40898cc21aaa043d2a30f59001602d805d00be01640428087022a0224804906521aa430402b82e7113244341c38391071a439c71d8e39000a0004199832f08720a5420683af07e6206c152878d21561fc43c9c65304611dee11082568113045c02d80590112419c2878ffc8113045c02f805901121dec805929122391dee04480590a1e14348094089822a045c02e805900ae022486b900b21860b9c2c4c2210d32095a044c087010a022402e805900ae4a342c492bb0ef62264287900e8ef70b9c80784d525824b322c4d28d010e0214044805d00b24aec339869b0d92119402b8699070e0e4c1c8850f1b3a366c80290150fee126c283850b0aee16242ec877b0f260ebc3a784390c2a1e123fbc221099e403480387f7254a3ffc7fd901100a20ad43338240a5ab0eec3a752d388621dd2968c5610ace176244cc2210d1a095a40ec0b905e2041a3c9c819103a1e243c988af11321c6c31186a4a59f0d141f952cd88ca1354345849aa5970cf41cb52c980a605ba963c3fd087d4b16956881a90d71e4c43585aea5870a5419852a183be4a82960c19516ad4afe3a9877aa57b227c40e52bb8a1e4002946c115022e017c02c928ca573118c24152b788c6087c02a802aa567199423d48ada5661a923cbc79711594ad6283850b0b1217626dbcdb71b6a1762959d2ad112d4ac6336805508fd4abe43d8838a55b22fc3f852ab8aa62e32098c13107e54aa6028836f02dd1fde3398651000a000435280cb113a08c43cdc79b0fed02f60f280bca54b154c95252a785ca0b841f952a5800e000432886730d4a49e423952a3913e21aa950c5d907ba07f294dc50f0a1a0bf23d2c7ed0c1e1e9444447e3a5361f8a94fc6c905f9485e2ee9216a53b10540fc529b91a221f294cc16502aa00aa0afc15102be00aa94bcebd0a1e3aea94ac10525270a2417e41f98bbe07e2948c5150a2e4422947c8650c1d4a3686b90030a1e4352945c60103c2041410852898ea617fc36f8778a4ff077c93f5287906e1f3644f87cca50b22fc41a528390fa21864688860a5031f6443f4809918a2022432d22910fd1e7e3cf8864a4ff103c0fd527d907221ec3fa527b8b5e20d445f88688eeb1d4c3ba5279906a22fc44b527786520c4c57952758d621afa467c8cf0ddd49ce40b88bb118d49c614482faa4df1f7c46548cf919e234445048a5864e022c7bd47a18f422292936c4050ebd49ae90f88c0a4d310342275267877a4872932c39f24c70f9c17f5261844608941f9525f85120b1a92ec7f9117a20ca92dd24b0879496641487d9918a1f623e2d24b08751e8e3d187c4a4af119c23485d8a4ab15042c3522ba4561bca929c329087d494619e924f851210441f9524d83b207b2925d2291051492620981590885491e0fd81f7082605ba922c1e1031a083a921c669090149063f7923f917a1fe291ec0ed200520be3d2882e91171e24445862ca47706440e9523991aa204e4538812a46f0b74450880f91a2203a91ac12f005548ce0f08210a463150c2b8522f8dde48b63af922b914648a646288c2a44f076c194841b087e081c912c827244723443f1522191ae1fae44387eaa43f2344467521d8816113a90dc43f2433233c4688826a42f10540fd521588320fec0ec8305087e031c41681ef0fbf1e8c3ef5213824648463ec88c50f8107e60ef815b03f1110e0ef81f88883110c1e28440a41f07641fd81eca41b076c2f4841b0409) (ReplayFast.packedGroup 6 0x2142402c8d1100904b6468812c8677227c19d4873913e22d2143c8b3050d1ece45f87b28f0f22f43c3462d912618b2438c8910c5921be447862c8b7721e42dd482390e616ea40ac8750b75201643785ba8f9321dc2dd479190e216ea1e9c82307a50cee40a833a850f2014143412d8f9204b2006c79100191e3e3c7800c8f0f1e1c00647958f2a00323ccc79900194f660ef93d8a78701949e154518bba4ca29d6c06b27590e76232839ca77712bc9dd5353843e4d4a986c22126194c6e035931aa5c309d4970478d88c61e320f6c42903d936762138d9c8b0f1d4c2c352b388c64aca1d7c463075d513e3468088903b01dc40e521783be485a09ac1e302691bee3aa86fa8527088c14947738ea61dca3bbc7530eed1de63a9877883eb077c0fa41f783be07da0fec1df03f9091610f82448487087c121423f843e08fa120c21f048111f6231847c8d771d5c35d449b88ca126a2a6c4690a9908f610f823c841b0784106421383c2084a105c1e104155136204875c88ff118c23f447b88c611eaa00c5ff28014fee34a93fa85c7088c17153cb80ee4f2a071c75301c54ac623192b0a02f01940359016a8970f9c1f08396890f19dc22e9395090d51262a1858ca88f06140155433897250caa22c1c7014d43060e390c0a887177c0b7424d8cf20864a17824c84af01c411082e704ad0b2e27a85d8858b0b141ec82caa6f7170428f47d180ce08649fe87d126f54e2e25c938aa88300fc9c5543f8b7a50f62e0851aa87719949e85251885a494217ac221261a0bcc17a9436a8730d240b74803904a200aa0ec269283950de1be83f2a86b17ec3fb533b8cee4ceaa19c03f103249e49c5543180e2029aa17d3070d4950b63c5883ea8570b3407a54298442095c1be92a6a84f21fc42ec8c510b94e2e22d8651271550962bd8c8aa683017435293412829504622e9410a84717fc2ec5351804205c22b4c56926a1508610c82d5049511ce22d8472a83f0864126541d843219e412642e38d6a0b8a9d4c21927860b549d4541b8cee20f2a0cc1090129505e33b848aa82b00c40db8096a82703f401554118afa12329c7c219271d503e33c93aaa81b02dc2ec540b822a0252a04c64f26ad501e35985d8a80b198ca01c6b10d794d069a087b0a8031b7c3fb53ff8e32025a9fec12b035a060a9f0c1c927c14fee232807d0b16126a004c00901e9403e029847e8a43179c807451d8a3a172429053f98caa155c38247b5917a1ed29fbc0ad01e92086468882107a54fd609581ad0aa600fc0a553f3836e15542d753f188220de29d5c21904c64eaa9f7d3eb01254f762be93dc8fa720943e953ed8cb649d29f5c7b1104a211c244c45d09114f7622e82670d0a4f749d6483588b606e441a53e988b620d29d2c06b274a4eb2436c72f073521a60e180a68aeb011405045738ae616fc2ba48358aa600fc2d7886910da22fc43d8835116e11cc311871aa7cf1c8c32553af80d64eba9d2d3a510054f963cb8704a7c7103416053e1808a029a9efc72f0b254e6e9cd85948903118c24053dda73212329edc0f50f7221029ecc5df03ed4f5e2e785c90b194ece41a88bf00d64eca9eac03f0aa604ac239818310661f3e45e87cea7a7173c2c653d188c6013c23f53afa7464e649d753cf80be4e9e9d38096a79b0dac0b653cb85ce22629e4c63b0c7a00aa9e3c37f07e54e669cc8844a78b119432d804f09a211fa9e1c67d09150b8e17182a901720a4a9e0c19503a54efe02f848aa77b1c7c32553bb80be4e8a9dcc5ff257d4ede3109304911b13443554839917e223431647978f2e20e2457c8bd115d4ed638c8092a76720fc98d409ba74e024a04cc0990002026a984c68526091c7614883f28e334c2441a46258e3a189438c53b1806a16529d7c2190d0609329d6c2190d0a09329d5c2cf04954ea6422939904954e9e3d893a5904a211c98d53a388ba1a042bd848ca7430ba444c539f886e180c107539d8dea1c6a3fcc7f926fd0ade15b82a707e54e6e942883ea73321ec40047898f1220ca9cbc2bb01b94e563529393a5da22529c8c2b703e24d3a9c7c2d10495165622d86550aa211ca2c9c5930b8e16529c6c5430b214e2e2a98472a487118c92153898d0216042465387a6ae017c9c2c89b2707025c3d7c87b0f5d0e7634a807309350e6e1cd83df07394e060219332a5c3085c970537f84324dea3fec7fd0f7322cc3dc537d801e06929bdc67900ce09323e8c7ff06f7227c3e8437786f60f5c1bb537983b6179c2118769244208129bbc5f9091e16329bac5db26e717c430c537182b6177c2b85289886a4a229b7c3fd080e32a29b6c04301424dae00c80dca6d34da481881b721d54da60da81bb20714b4e39492d2a6cf4d9c9b490b104e643b29b4c27704fe429a9b3cf871efa09d47bb5365a28242ec1ac9042a6c7087c026823ca6c3106c2f492baa6bf4d7c81c90eb035641a29afd35f206206cc811535f837206b483146c7825e05a2361c5db0c3118c636386310d854d7606592d905424d6e464880b914e202a9acc5210a3202ec083480d906220329abc6770d494d5614182dca6a719b412253518ac617629a7c0b301b108461ed83d50bee08429a6c0fb00550e161c2838107e54d2e2168394a69304bc0d253478c5e18c437053458f0618729a1c5cb0a354d06412889ca67f)) (q (ReplayFast.packedGroup 6 0x4f9e1db844e816302c47ff53db8afa41d29d4c60d0f2221fa9b6c06527860b4c9ed516d867a0dc285ac6970ef542a62e385cf0a3d417e09a802aa02f17342eb851a816302c485748bf8cb6500a2d6c071275103ce2b592b8816345b403290ad090a02c480b849d215211ac27188bf01e60e241c390b928ee4e8c2968843254616b42a8936c917f45b424280b1215a01c49d4947481e7405c058916d090a42b403890a908d6138c346877b00ca088424e852d01e622fc85c40f3a14e03cc0d381b3290e516482f48bf8a3a22fc36b891b0d524f9a854d0b5202e42a426f90b0a16b42b485a80b0a8bf121428e50b58dd21b8c85a545b8c6e1af285ac071216a4e24852516da8b6517c8555077a2da41daa2dd0ad0dd2429480b945b28d9517ea2f9016a8db42aca2fc4d92161516e05880712712516c856541d885211529b6c743216d04a6214900e8163428c058941d215e42b480b849d2636210c951945f28de1364094946d0086223c00d806f20be51dc29c85b10b5a06cc0d6854f0aa2429c815816f06d642da094d01728be51bc34284d90251052615d936c82530524094905f28ee429c0d98a9ca8df1274a3790aea9230b34197546fa636210c951883f250a069ca3781c320be15f42d78551216e1cfc85d546fa05642ec01f85950e7e42daa2fc4df215105260378148a83b405c05884d921554ebe21883f2816302c4857516b889a0cca058c0b11ffd4596951884281e74e8c2bd91648163428c058916b01e64eba1bdc801049d03ce8569017093a0dec0798129a02e12748559477263642ec421887302514e763ec920e82531cec3a090b9273a42da079c06f111e51b4855845d263620fc42087b900c608647ea80af01e607fc0d293490252517c815437ba02e071c0e48063093a42ac815947720be4c6c421837b27f94ebe85880b1202e127485590a7275e4c6a058d0a301623ffa2bcc067283902c62bc90af00e642b4a4880b1111e524a70ec36b0ad90526a3780a08163405c0e381c92162018c10c81a708b612748569497017e417c70e902b007e20c42a9812b106620dc3c387cd254602c40a45497a15a524e27d8fd4a923405c26990a88af342c4a49949082934fd40a485b30b5e10040f786070af220143eb5495857618c2a49c269214d1f462bf87d0a923405c03184d3093a42a4a4490b0a91f18143c2548da5da4c6a9cac677091619449ca548b8ca21a92a44c6510499521e81590a7037242baa42c64f0d49227632a84728f7b1ef444e478f8f1e03d2a3cc04922bd51d608990a4a2d719e4342916a8ffb0b3c3fe5173881e110a83ec58122e541e683c857b20f9459642192a30b61405ea3a9165202e42b445f947928ee14e46905483867e04d2a3ad47500e6514e02180a4a2cb42b4a299164a90301c4052547f868604d28afc65f08fd45168a2915f228e09948a954759faa42b4a3a84fb215145968b28073118a42a425a90b08f1f1ee43c7516d8afa15fc8b6530d85d24c32a3ec47f08fa19a42b8547b8bee0832a3ad0ad28da51d4a29901728f32c54a3bd0ab215e15f482f52438ad6490aa3ac073093618bc024847ea8cf01cc4625453a8ce01cca2990aca8e7180c1095467a8ce231432f88790a3951c67398e750bb1519ea3390aca4cb10b4932546b8c020832a2ec65b0d55405ea38806f202e2314a2e804500860124a3590aca8e301bc80b88c528ba01248b290aca8df004c923546ba8d651b67ff810d1fa951ae58a943f28ae22fc2b78b17162616648575017a8ba004c037924700de071c80b90a6a8d3018c167867904955176a2e806f288a429aa33d0b1097e42baa32d3992759518e3a886f70e9d517603790ad014e070c80b88c50a3a50fca2994570d0e1aac81590af0742197c32e90a90ade0ddc85b855306ae33ea80bd0af215a42c4a2e851d2156405c9c486e92149405e33b84bf202e428c24593af84d24ebc97690b9112a221485d8735216d50f6032943ca297452c98d54618cca11faa2fc0370f15517624d86912162516e37190b4a8b304bc92354578b8e173c28d5455885a0e5aa29d0af094e42aaa20c783015550f698d8685059e452aa07c8d3281348a493653dd8bee48ca9eac77d0c3945562ee81f68ffb03d43fe824aa297211c401824aa28b45148aa826122954516134827b22894eae97185f326f54ea628e938985d2459e349877aa2cb45948b4849f22cd459625984a722c94e1e300843724654d763e6800ca48f0694217900f8c0248ca468c69909352316345849a917f4b8c2f9943c917b06b49ea48bb88c6403a45ac4b1270d22ce0ef9246914f19f49d4489f80d64f72449c40726b9224620382a0911f010c050488780da0282442c4ad281121ee02c940e90f31a1c355487780ba4eaa43ac45d27111e4e10b87928407076c101420783b6081a117c217045d08ce10b823283df07640f741e983b207a20f5c1d903d508260ed8208840b076c102424f8432093a124c2190491123622e848c849708641254831897251023f6c8310fd91f8641887e08f8f20c43e347c9910e1f2242bc8871109209644388568f3320943cc481f904a207a3dec8250f791ec641287b08f2b21ec3ca484590f621123ddc87b0f7521564538854909b229c42647c3914e1f0a40bc8bb102d1e46462879087a723141e94851918a) (q (ReplayFast.packedGroup 6 0x1ca421896478bfe1ddab22c15906ed590e7c8917504d64532b20c6630d7e18fe31f8710848b19ac122563f87a20d72b1ec43525b558ee2fc81890b2158e60ad93d8ac17104cb0556378e4e5002b1ad5a525b158ceae9875eac2b1cc4b0a5631885a0e6ca2582ff2c5f05d40728208ac5b056c2b752198bba49228ced2190ed1454e8ce953b22a558ae21587812c3158a640782d6ac4f02fc0fa562585060c1c44956238a9204d2b10c427065d587e02280a4ac3b0f0cb0e55f3878657cab0ec78308a5586e1809440ac33102c1de8452abd357a446356178da2584ab0ac1950731584e21185ef0ed558462fa861aac1f1b24917560d89ea02f2b05c15903e956de3338240ab0304dcadb5507880a560438187e12a0d550e1419542ac13102c2295607a442082294fc0e5253d57d605f95f4ac0b2084403829ca34f0efc2295159a2b2469cb01c667047d58063948776abff103cace55fd881655b2afdc0cb0a0157e62ed9584abef1dfc94455f5826e07d2af9c40f08a557c61418309054157be2fa877d0c3557b641495eba4524b62af4c85f0ab9579e128934aabcb10743b455e38746230aaf0c42527cd51061e19440abbf100caeec7030eb9568e46786ef0b6e568c45155db8da248baa5dc1cf008652eaaecc3a3064a10eaaebc6d10ed5575619e8374aba71f2446555d18f8a1d72ae7c71302ea0e6aae6c43b2b97492c3af55c9904a13f2ae3c5dd242e110c02580d5029a00aa1adc40306b61d72ae2c66908fd15162a28134ab871774ad455c188121d7aadfc15906e956f63d086f0ab171034195958aab77150c2c755b9892e192aadbc6fd06e956d61e180aaab6704dc1bb55b182c20dd2ad7c077005556b636888ceaaaf1534aab55ab8bba1e0cad4c5f30c35569e298922eab4b232c42b860888ab10ac3bf8454919f233c3b555a390a21402ad0c5f72489567e9ad829cab3b1094acdc3b908a5566621187692442081a939c13f24990d6e939835aab2f0de41f382c2ab2b10ac3c08454ab2716dc280559182ce110aac7d26b0eb956363e488d6ab17109c22a55898bba45caac3c7832afd56162f8861aab07543427e558187fe03440f4c14703d155fe2ed861aaafb07a442a87dc904b2094465557b91922154280557980a6518290ec4250762487211ec051047955de21182090ed255d60ba8713073155ce330823eaae3177493f556f8bba07eaab6c425076e114aab5c7c30fd155a6216943705fd559e02e84af0d0a025c981848caacb1964a7145b38aa616cc951803f106e530aab1c1c3269149ee0dc8553007e49ec23955618cc2011c120555fa8ce13640ca80a6a8cf1364a33555daa0a0d54962555b80b2043c0485559836a53843f88098a4fb0104a82927d0b29555e025817103be07cc2ec48bb8cbe22ea91ac07524695556342824aaaa7538c08a930aaaa31ebc04c554f8f4e48fcaa4554d806604549859524aa9706ec002c097000a0262aa4c67900ba507a9ffc03503764ffc2ca55478062505438c938a913b155c44e507d80ee41f2aa2c6790d49550e41088070541550601884bb298554fe0268240aa7b2084460875aaa7719ac11f5539888e0fcaa9bc353045d223632f888c890319b4240553584de195c1ac80912a671fc4119550980a25422a1cc659287154c62fe9232aa5f19b402a94b4aa5b0144335836f048554ae4318582aa53013c23e5527821e4c12a92c65329c5548e3368055257154860179304aa3f00d404b551d85ce0cbaa0cc02f00b25062a8dc3690485120602a84808fe71fcc119551985aa51d2a8bc4cf27a1545632c94c2aa27196411882952665544632f84db27a1543e02a94b6a487014c921550d90aa2052a85c65f29d94e3e33f938eaa1319841b3c367048554161aa9504a9e719fc017810929e5541e4668760aa0b195c119550389b61aaaa80c68b0d5553fe19e8398a58b4b141d647f38fe6052aa5cc553297153f6097820ea9f719fc12554f9893a52e2a7bd48d0f4d53d633f805d022253ce16a8095261e092aa78c07b296d53bea7794290c5e090c120835f054a0e0c1f954ef85620d9411e54ed89a211faa75c2a507e50bae1758445066553a6017810929cf01649e194e5a606024aa6dc06329b5538e01c82990461538601f94df86a608caa6ec067283d536e057810b0ff953663358242a997010425194cb0465535e19e842d073153562de8590a9a7062409a54d1830e4c8aa67c04700e252daa66c6610481532e956889726ad4cd62a19334a993171c30c54c780821964a618353298b20ec3cd8232a987154c23954c180de0282a5fc271097252e2a5ec1c3014152ee03780a4a9731964118927d08e552de3468661296b1dec1219251048152ce3368242a9630f8416354af89c21aaaa56c04909ba0292a55c66d048152a60d694a7a82215f4435c86b108550b609580af006e50b2a52c06f038e0282a16c45d285a5042a51c047047922b697086531159528602480a4a93f00fc22d812b26ba4fd2a4ec0710141526e2fc858ca93301cc26c80a4a92f180410747f38f9a1fcaa49c04909be0292a45c4d70149521e33c948aa873010423982330a9e50e2a3ac67904d6092a8a5c68500d60b448a5507d85ee459a83cd0790afa41f2a37c42f073145968b292f0a82301a4a08546d8dea165438d8873106d) (ReplayFast.packedGroup 6 0x78c95b8d490076355441a8d672da31ce46b548358d5612742bd946d1ac61d0ca968d45106a34c2673cd5f03ca078c95b83ed07c61a343458689279234f417d805105a234c46b38d4d1a9217342e285d31aaa16342b785530af6339a72ace552d2e175c2e696d10d16148ab68ce552d2e393432d96cd2d895b3e6bd8ea71d323b546d056cd89aa1aaa72ace4d1caa5b2e24e96c98cb6516c35553bf805e00d46c04e558a1e07940f183db07da5af416092b72d2e38a47198e391aea00d402f8115277e20fc42392850f62025413c8e2d0e865424b618e54a77f39442878e390cfa4efa435c55310d55b1e71984a51c715b162eb85cd0a455b0e44e93b11bb55b0633e9304ad7f09bc13c8e6aad7b18c472656b787b60fa4ab9968500a20dd2b4bce4d0d625a5cb5b96bb8cb61afab5cc033005e35e2b5bc36b1c8d5ad6489859912155ace28a82f8ad2f393435883db07da0b049e6c6670d790dae72683ed03c60f6c0f2836b279a5a5cb4d92b705824cfab4dc50d2d3612f42588eaaad3735342518d48ad2f39349e686b106d60fb40f183db03ca549433292b72cf70b043625525aa4a12f42618ef2aa4b354425a8d48a79b0dac7149525098a4f32a92ce290dca357a78dc6e51dfd0dae78d8e2906d64f363728f3ca2cf01646d74f558dca3c5278dcd351c5254949e68f1b022a09f47aa85150a1a36a4057805928321e9c91f87b510f603d474c82cd22cd3d5669a8e292a4a4f3478d81151ea93c6e0f281e3256e38a46c0954b1e36363aaa5c6e51c513c6e01a8f1aa79b54947148d350dca4f346bc8d8f00663c6e2868d832d365a5c78d53cd9c521b94a928d3504fa00bc08a93cd0a1a3942a92ce290dd238fa9e6d67d04fa175c2e685c50ba651c4aa686e500ba016478a8e9920fa36a29b6c11b022a361a7aac02f2d353c6e08781151add3c5e2eb85cd0a313b56057810b26d91236138952486d738a40f181e506d612346968d49256e34e413895250dca4ab46af889703ca078c95b8d3904e2194c9ab8f54891b12347194eab8a1a3bba246ce2904fa39341f681e307b6077c0f292b705823aac6bc865300663b5444b889b255a1ebc119848d0692069c0d881b71ae635c402986c69dab07940f192b71af2194c37293570dd2363c6c1850d1b0d3aae3328eab03ca078c95b86650dca49d473f448dacf61232755c27d2a4a553437287f500be1ebc37486c11daa1ac478a448d8132001408d8d8686d738a41b58e4c86df017c246436baa9609f41b587a90f5e4a1444d8f1710310daeaa5827d06de19441b59285112e1b9440c96ab26ae1ba433c8eab1daa3c6c1c48e989dab3b546c38f292832145c6d64ed58a1a143c6c794191b693aae7738ed50a1a3b621b5c27d006a194441884730b2a153c716836b022a001404a81a72d6601740ef8eab279a3712b59d6b306d7077c6b88d9106d605b40d381c5012e016c6b956b383be00140d381b12d660e1c0b6836b1c255ace1c38dbaaa970dbc6968d450076552c13882651a7234f4b5988310b2a34c4a968d62ad670e246b3867510664bb437286e91abe35441c38d33282214346a6554baa9619d433c8d67071234f2aa5c03b0ca2078c0ef86a52866225c6989285255a11cc2ca95650a9e358c69c836b00a205c21b7c65103c6077c13d954b0d4a50cc44b889b250a4ab43d796b11a5a34c401d956508e6165469c854f1ac601441b78170aa9709ec33986772d661ea4aa596b11eab35343748f54ad674a1478b56b1806a06ec04c8005023659ec6c3554b9abe363c01a954a9e2f19e433b86750ce61ba4b588f171abe35347aac50d1aa13c5e9d88f172d663d542868f2cad67198cb5994031ead5ace33186f70e6a3d6c7588f1f8d624c4278bcf1b1e2e3c7ab58c4651a9a3c6c78f93b11e2f1cd478b56af84be399ab56c46308ca139a70ec1e303be17142e9816b1c3a05a2b55c6750d495aa602e805b1d1a0e1c6fc47898f1211cab53c27f04ee3ad41b38e66ad43017c13996a0ad4b15ec53656a384ce5a860dd8096a793078c0f293c8ad3f175c2e686870d161462b4ec68d0d555a6e13e967cad3338e42518e46ad2f046c28a8d86ad2b130c28b8f109e0f1cfc7834e839d121cfc7415693808e387ab48d69100aa012469c56919a92011c737568f8a1e3ca2b46c5e90fc55a2e0f281e1020d5a26b4482d3059e3a9ab44c5d70b9a17142e98da105a236dab42c1e303ca5a12b43d30f01295a16120821f0c6600aab41c41b08795a06b40825904de34f2b40ce6304c634e2b3fd67f04e20994731567f9cf60964751567d8cee4c12b3dc0972ab6017c6b7850f1b0521ae2bd886b274554be34c807f2a5d59e61b4823eacef03440f756758cca198c2b65673a4b61d7ab38c5fd0e5e06842c846b78eae1adc2ec566f8446088417c40bb8bbe02ec05985d907ba07ea0cfc199033e00aab36c3190116049ab35c42f0bfa068410756698bca179c68c5667885e063410556658bfa063c10656638bfa063c1075661885e0674105565faca24a04306565daca24a04307565b8f8e2222b2cc5cf0b9216423f1c20705471f8c306429f85460f1c14f5657a43e488c2119613040e1b24b2ac0e50a45594e389817526f1594620280c703dd593e2f385e918915936381876125f6592e2a0859d0ab9581e2119606ac93)))) (q (q (ReplayFast.packedGroup 6 0x5d42c785c50ade38e45c98e429b0f078c0f28d86a5cf078c0f286410c8600aa739ce2304be391a6e0cdc10142175c2e692e69b8b59fc76296af1d192e4e6de8b931c6537066bc81750b9a17142e980a90142127427084d700ae01b4038858f1c3a15bc6e28dc10cce3a7c12082bf1ce63bec6ef8f1117263cd2739c2190cf209946d18d7d1d823aeca168dca9b83174c2e2856f0b9a05d42c78dc12b6e39cc5c98e7704be3cd2739cf1104be39caadbce6f04be3bea6e0cddf04be370274fc2b52b6d37162e985c50ade17340ba858f1d3e3a6474a8dc5172715f42a981ad17251c6638c9414aa3719aca8d47f38cae0d643f956fd84c60b3c0d7955b2df74c3c12456f9a48208c2b7bc3ed07b6077c0f280db01be013416156f5894a122ab79c5d70b9a4f2c9d08522ade3078c0f2822100fe00aa985c65900824c2c11856ef8bae17340f281e1020e0bbc28c56ed84ba0252798c1e303ca3cc2b75c5ef040d5a562559694add33af4794938f1d395b9e912843cadcb3b142588ebaadc712f42628ef68b1301fc2c456e1901620aab6fd6df1d1a09f475156df84c609ac76256d78bae173428f569984f23a42b49c01d003e1a1cb5e55678cb621e29aed35d0295327e358869307c60fa432d8c9f26221c8c1cc538b8e4e163244fc4af113d35460d8857d2acd27361b58e291aea042c08a8d9b00da34d21b5ce4d06d627346bc8d509b0f18cc31a802a8ffb018c3fe4d798cca012426e847e9aa335444e68e2907da0f6c1f18d87043e0884160967f137a35e414c938b2d16145417d538b844235ec1f1966f1ade0b3c4e04d7983be256c10f80d11af1361e1b59699008a00b46c38e292d2635d47198dbd091a1fd4957938b1c855a660f281e300563cb67968e4ca76f5a647194f2d8c8218cc35e4d879c8e35464e6836b1c9a175c1f685cd07c6196c27086ab0d0e1a3434582fb2d16148a4e6ce4d1e5a5b5c4e688bf1e4927361b58d5104425a14b6b8ef31c5239340f181e50d36361c3338047048600ac2328f090946273413d83b51db1273623284e31399361eb6b8d871c523544796907d1b5a042c1f683db03be0b048568271276d5b5e71486e91c9a35441b582212d0a3cb445f96d709f63beab6bcf2d1c9a5b3445f8d8aad9b1ba47144f2dad9a38a47968f290dca3c92796ce2906d63544b6682212d0a3cb427d96d71dfd5b666c582991cf55b362eb836b0b9a5b3428c5309a6123602b66c3e307d2519c26c80a92d3f0eecb26c1951ca94db60a1964ca56f387c1368e2c9eb701140e74d5186d638a472683ed07b60f8c95b82c126da354417d8f171eb659fc32d969f2d7713643554f5b98ba077c5d980d11ae935467ad8d512d754db67ad8d511c7e38a4b6c936d2d9a38a2b6cd6bb2db25b6e75186e51d4d5b6616886e91e955b3671182d11ca15aee28b8e38ad6336cc1678ea2ad0b078c0f28463009200aa7adce3f1c523d6c08c83ed07b64adc1608e4d0bae077c2e693b72cfe4fb428f4f5b87da0f6c95b82c11c7e38a472685d70b9a147c9f68f2d8dd2362a6a8c48507b60fb495b82c11c7e0dac7148e4d1e5a3c5c9b68d511eb55a0655780d115c94ede55280d115993546b3f80491c3e0a646a8536d9c9a1ac41ed83ed256e0b04b5d4f2d890a175c2e686e91e5a362a984c2991cdd4ade71f8d7503ca078c95b8f5b89f638ca798c21f008e00aa6a8c1e303ca26f44df802a911b011cb42483584c64c221b5ce4d1c520dac41a888d1aa2196ca018f169e5b4fb428c4e059cfe3b9ca848de29abf0e1c7074d519b1635647928f1126da017c255802f03c6079427d8efb256e39ec13793b72aa522361b58e471c9a22fc4464c9f84425af2446cc9f106a38a42e685d3111a35441c383890b225b349b68d5f1e423814798857f03620eec54e4d5fad0213ec3738d8e9aa3223441a8d5f1e5a35546a884b31a913cb67968ef7096e3c82796c4bb09823bca6afce29106a357c79986e71eb5357e6af888d03ca078c2328c9f044200ac0168e291e5a35fc6c08d8904f25ac43d492850b2a1cfc6c84f2d9abe22340f281e308ca327c110802b005a20d471496d91de63b6479082792d621ea494285950e7e3cb2b6cce29111a13ecb40c6e71dfd357e41a8d5f1c5159ee16086309abf357c6a84e558e5e0e62446cc9f0d3222326afc6e71abd327eb6c88352d02354469681e303ca5b6c7268e55193e1ac432d83ed07b659ea64fd6811a7a20d46968e551c520fb40f183db07c6079417d8d5f05a25b3495b84d1058234e414c8c9ead9b3544b668d2cadb74adcb66c4fb1a915af632d83e90ba61ac432587430e7a1beab40c8351c52078c0f296bd04c65a046bd8e9d256e5b4ab5ece29106a4db472a8e4d0cb65af46bd805d2db65b349df80950f4e48fc9c794031b1d5b7604a930f271d5b6eb5e88351b0e12dcb668d80ad7b5af4b6cce552dab1a2c24e96d4adaf1b9c77956d5a8ba3932b5ece29106a4db472a8e4d0cb65b34a01802f2d7a017404a87a7247e4e3c79484fb1dfd5b4e27d8e94ad9b5a5c72a56bd9d3a1b9c75356978d16223272ac83506d638a41f681e307b607946c58d591e4a3a8c08a826309f63bec95b82c11cf60a645664ce784f23b8241ac36b1c8e5a5c7148e4d07da0f6c32d96bd058239546968ce72d9a35346af867d03ca) (q (ReplayFast.packedGroup 6 0x86610c8ec504ee399a10cc27d04de39ea100d7030bae173429186b1010e0fa42e996df04020e1c10c827d04de39ec33381d706d6007c007931104860da41c486fa8433021c10096e51bf23aec76296a904ee19dc733848b0cce075c423836b139a35f43d8800f005e024cb5381a91b950806100827f04fa3ad2100cce71d89021e32d9403010e075c1b5867b1a6a0864100807700fe5b1210cc73d043219ec04381d71a6a0dac03d82012d260dac03e85d70b9a01d429143dbad9e3a3210cc08703ae0dac007865b04860ed41f183e90731080610096991d19080613182671d69075e026888c810f19ec0438d411a7219ec13682191a89021e0438e672d7e1d14744408784e609bc75a87451d9900267268009010e075cb428e1f04ba388a0ebc5d70b9a2e4c6e287cb03ae1e1c10041d78f961ab404387130e7a1cdc0eb8e9f056a003cb5b42018d5a1f2c78a8dc507b63cf42eb8b930b8a17342e98db7093a021c10096b91cfe1e5c13981b11abe3b9a3e5d389003e01ec64f479780b2363c7ab810929ca4e8a100c65b1b8a12745c985d70b9a17142e98e9f056a0144100800f047e4e841da8db71e7a3c547ab8de31dfe3b9c02c81bb10d51ab62e686c91b8a2e4c2eb86ad0f0f135428f46ad9726175c2e686c90a450f6e0ef8e7283af39fc7ab82730e7a3b9a043c67b0432021c6e2867b1726174c0eb8d3300f60e4c9bb93a12de6175c2e692cd0a3d075e33d817507c60fa4b688398810f0f8c1f48087072a0f8c1f4873d073d021e33d8d3d03ae021c74881c580a23a7a043c67b1aaa078c0f0873d2a1207146b38d390d060f6c6a48e1d010e010400781a50aee1d0ca368d6287b7078c0ef8053076a05a20ebc67b03ae080474882198e8a35aa100c0551d3d075e33d8d4903ae1d0c39b83e307d20e5a0ebc0870cf63554698803f08b634f410c865b1ac619542ca8833106e22ac0eb873d1ace1a0c37a93f911160d6435697011a71075e33d83db07d23a441ba82b52ae5021e33d8d55093a1284adb8d4c8013393433d8da50012089c3338e9f056a0144b3c802d047e0d2404381d72d2235646aa8d311ac6194425c94c3106e1f3445593f527f234cc37a838b1acd075e723826b1c45021e72680090cce0ad411f83491b4a59e474f805500a215cc016804d044e0c0433d85cd0ba60e1c5c983890b221e1c10080871b6636bc6cb8db91b4e5b8c0eb93b08403382c6ff8dbb1c0e385470986512a82154c37a93e4810f01640438f351dee36246ed8f412dc604240d493b52d85021e043857f1e9e3c146f486512a82075e94393f4810f075c0ef81e1010e086c10e89f312fe26ac20282012c09021e3cb8de9010e364a3cbc7971bbe37946e996e30cea51b23cbc0871b1636446c096e327621bd43cb40878362016408480af293e3bec78096e327e6021c04947878b9a174c2c8802d2d2235546988d2d1a6634bc6b3845b27ea154c09580af00c215fc3e58a670f0d00260049702972701dc6e040098cf650b46e78009001e01dcb828df302122e4c6c54df39b4a19eca1683871be6373c79a800900fe3c442be84af1cf600cc0d8805b27dd00266d2867b285a0e1c6f98dcf1cf600cc79a81b100b617342e983891e9e164477080090f4e024c24e84af11a23c42004c57f0362016c97687b50f9e4eec7888589059a0b9cb82800903053b8633d942d1b9e077c6e097050212362c739c2bb01bd373e13b8e1e9b4b19ec6d28dcf1ce65bfa6e7cd45256e35626d2c67b27d23a7c15a8051009a003c01680552712547469a867b27d23694b8380591b9e3cd47708d8b1df612ec0dd80af0212024ca7387a71e221ed4a15d42b0b11373e02c96e304fe373c6bf8ed11dba06dc418810927694fa69f48d591a7a09a46a257079dce09fc7a54da59b6609fc6d24e919d2234e469e825b1a895a1615a86309727077c0f28b92a85b5a14a168d588f2f1e5c9fc57059b6609dc6cf4df39c1609dc6f957038cf634d2b80c2b50d7d59fe716827f1c8d4fa69f4967e9d233a4413982671cc53a46748825d1cd55bfe77082771cd539ce13f8e72ad0b5a14751825d1cf55a1613582771cc559fe770826b1d2150b669e825f1a714fa613f82671d454ade13a827f1a7139ce6ac82731cf537be0ca81ce9b8b1a34a2e4dc183ca0784173810697270aec06c488d8cce0afc120467b911a39cc5c9806f03c607846e2822107261a3498696851cb251747288e330cf6127426c942d1c8638e40d295630af6069c9f48dbc972739cc4468b931b8237bc6e2cdc51c4537beb57804503c60f6c0ef83e30b8a0fa42e9822100e25a141cc873706e615b40b84b939b8239cc6f78dc51c460884038868d2d0a517426c81cf172522366e28e2300e23704714836b111a4ada6e2cdc11c5a098412d8dc49ce737047168e4704ea09ec6e2ce1f2d5e38a26e0c3bb0bae17346e08e731b8a01b4038807300de37dc6fc82652cfd37167398dc103c607841b58043014e22346e28def034a0e2ca164dc59b8a0e1c6f98df904e2382a446c2bf111959fe70596930a4539ceb578dc103c607846f7806f034a0e2c1c38e1f2cfe39cab57c0471d3d59fe2e685d3285a56dc2c6542d8b9a174c26c858c9b8337040248043008a35d4719942d09f638faa16d42d015156de32d9500a85b135c5c9c5cd0ba6) (ReplayFast.packedGroup 6 0x5ae4a9180870f2e18a401780311ae2362402f8009139a5ae4a848d7f037602643d392ed2746364c34487ad254648fc72682f705a20dac2428e290a9e16bc2be8d731b2a01d403d89ab07b51e5e31480331c3e075c72642d1806600d40ef81e511164efc1688e6e8c530bdc99286288f17046c4f9467d803e4c72314ce4d010e22fc02f8009139a02543d692bd0f4e4bb491f87a906d6117471482f71c9a021c32d85d70b9a17142e98d2d07b601ec98286210c5219f46c78db71c1e554c05787970f16090c09583491c0a06bc1d643db890a0f6cb4495549a5b017c4e680950f4e48fc1b580771ca24e3c711471f8b9a0f8c1f485d30e3e1ddc39f86fa9357175c2e689ab0206146a445c4db28c10bde17b8e28907b25fc0da93830fe90bde0ef800f06d6013c0258e4d010e0bdc41e80df052a013401680091c8636f470f94b91c6520f6346849d28b90bde44582f71c9a021c00488bf001e0dac0278e951d3212940168ea7107a19f4a938da091170bdc726808700125b2c45f8247005a003c41e888b1b52452c6da488b80ba043c04a87a7247e4bb49c7931b1e2920f61f683e305f65a2a17bc0870d16393417b883c90f706dc955483d857e021c007836b009a012c027800910f6046c41e87451e6521ee043800f06d6013415f804f005a002443d888b1a5a06dc04c87a9250a4ab46988ed12a2a39aa698c00f06d6013c026802d1a6239bc44e8e829a6300244bf95051e0e3c02696cef71cee3b74673c6592ab125fe32c94e0911b223454a8141155522360a381431515222e2e985c5001e0dac027804b0ade00240ef8ad7154a05040a38a8f07662b4243dc00f06d6012c6de483d9de637648568ed9298e3c82356c68b05ef1354a2e42bfadaa021e0418e4d010e0afc24e943b1116391c25e95252d363c6a15fce47010e39340ef81e505ee5b3441e802d006a00cc35680e119ce0afa41ed6cd05ee021c41e888d10f6119424296f1009e3aac779488d810e0bdc41e8465111a5bc40278f1b1d71223604382f72d9a20f40048e4d111a339c79486e51d79223675c8e9512fe017475c8da7021e223404a4ce78cca545a446ceb92d1234b241ec88d2d9a0bdc41e887b8a1a3a7402e8ce70012143428b8dad021e5a1c43d483d911a5b3417b8087001220f4746805d264a012c6e595471d8120f64bf9689107a01646968d2f821e0252696c7a7247e51d4b6d497f81ca20f6372883c911b5b3417b897f1c5234b4087888c9a5b145c2868ebd13e7043c6d6497f810e0bdc23296f100965b344bf8dcb1bb21b942868de292ff002417b84652de2021c02696cd03be25fc3d492ad13e614348568793052a037a673c50d1d7927ce1f683e313e60bf42c449f3890a039441e86e5252d25fe04a809900b206dc8b38517111b552c41ec5d70b9a17142e9968f1b6d1ab60eb8e6e85ef021c35682f7005a4c9217bd325107a01340078009052a0bdc95687931c3d0bde17b883f282e38e217bc1e503c2017c02e80591d3236a417b8106907b077c06f46ad810e20f475d805f264a00b433b800903be013473380df052a1ab241ec00903be3d5402f86770dca4c9406f802d009a0a5473f86ad8f264bbc2454369852a038215fc2bf21590b4615f80e0810f0dac1b480770d5a021cb6d8e8c810f00241b5836900ee1ab47268087107a2234168802f1afa1b946c742d18cf20dac02b89cd001202543d3923f28ea25fc16893051d7525fe0048679139a4c1478a488d86d6015c4e68ec51b163a8c7a5802f2db920f64bf883d111a3c4241ec4b110791ab61b4851506d60da403b8087139a1ab44f98ec51e22362c751802f106927ce004808706d21ab472686b1139a27cc33b9305277e299e33286bc93e7021c75d86e91e111ab6b4a8f2509623c221b4c08706d6015c4e6800906d21ab47888ebb1b52360c057883d28321e9c3da80f505a63c544f98e4c907b127425e92b11ddd1ab61b58057139a002453384b10cee548433b84b1001235bc41e86ac993f1a1443b4a679c9a3b146d98d8b111a3b547a5836913e7199ca0149ab8d624c821b4c36b07da0f8c1b4825105f125fe98996e5111a3c4425e8eef267e3d52446c4b1095e3cd23cbcd9f278639fa1b4c0872d72273400483692dca3aecb3e8ec486d327340048acf262627344464087939a0dac00483ed07c601fc03c82f9010e4c4c3cb8369159e22361848acc8f2f0dac03f808707c601e41f682f900ae003c0048e4d0a1a22ac3cb8ea31cc63a346bd888d1d2922ae26794608f2f0dac02b87971d923d2c73f8d8f1dfe223625e954c8f2f5ae4989836b00ae273443588010f5e02543cb82d518ba222c98484bd2db1222e76284bd1d7121ae33f938f04960b546d147cb899e4ac23cbcdb3097a369a3c3cdad1d3a1ab416796fa8d5b50646ba436986d601e403f807d00123a346d18ec51afa37e475e84c328321e9c91f937e810f0dac4e68009010e3b143568ebd09860da2356cd7d06d601e46d1807f1d1a015c00486ad29e6143476446ad893a12f49588eb88cf74a3c3af421990ca1d7a043c36b00f201fc4e68009010e5ac410c836989222b5210cd68909861434100ce9d059e36b2043c3e306d601e41f6807f05f2273456740099c9a002404397032dbe08640eb836b00fe021cb81821903ae0dacb6f80770401))) (q (ReplayFast.packedGroup 6 0x10d47848289020a084c1c982fea5cf1c9ca1a52b789e61aea955c33f00554a5e3868748a51f0c8c18e8c648f471e8c4165287876a3bda7abc4431eae07ea939c311063a3292915c04d2999459e03c84e69eaf012c06e4f5583f6110c02593329e9f49642204f4b863a3b627a0c1171fb13cf621a92929e6b03b41034eab9d560de2799c3f324c20a343254f1188223c42794c8a717793c96208835f29d53c86191831118e53c6e36492be9e2f0cc48714f15846a0b12788c2c306be0fca786d5cb08813c263018437257d3c1e0b381fc9e0b0ca42208f0190523bfe9148e9c8db71b6c3254ef79dee1ad277dc311258d367e2ef8d9e9def33dc1fe83291dde3354779d5cb258d3bbe39494009dc320bc21e4ed18bda081a751c7d9114d39be19990e28d6b341c7518d1b07fa3b443af88cb119a1f7c41786b51cdd3b7675e8c069db30ff496c8893119a0f34417843e9da31e1489c4ecdab9610fa764c42f07e536f62098dbc9d8b14c4915875e9d8305842b94e6f99320c8c22083a917360cf46f488a7180d1ad673786b49d7b49b493796509d770ea42204eb9a4521d7a35ac3fd15122a1438687091d2a232c46687df105e4b1c21f8cef082e106c62d81e1067a3ad43ab86b524a20fcc66584132ca2301a75ac64b1d223ac612983969d570f9c1644ea39a360ca41d08441105248a468d8e9d87fa1d7a74cc2c505920a241994e958dfa1d72748c7230e5a192a746c0cb05413a2619e946e9d07104c2214e7b8bf2147a73bc0cb2cd939ce24785929cdf0c8c64c4e6b807a54d21b7c4a306dd052e01e814a87d31a141f4487b897621ea05dc1df0175399e1fe96729cc70174b514e51895e5a82723c2712a9938e625c95469c3b0104a5f4e158cb2532a2e9c4b90ba5384e25193949c1f19a423d4e0b8842575a6c0c5df1b01080632b82009c0f017cb7a4e05886258526ffc40326d937e62a4963a9bef150cb164df38bde56626f4c4132b7d37962009272800b00bc0024de3807a54da6efc65f2a05376e02e95189bb300fca6141dd809e4e5a096c1dd02590cee10e833a850f086c1434dd3880a59da6c9c5ef1b25373e25d93b0913b00fc44e4dcb80de558a6e0c4070ec136f62ef95909b770994a344db980964e4243ac06910e936de21493dc9b6b1f149724db3881e07e2109c601042503ce33480f29b5f1194b784dad80aa52aa6d4c4df28f1234603f88d09b4f01549a94da38846488c90f8da29b4b10a4b314da38bde364c102871302ea16426d0c52d0c1d367e22181fb01664a626ccc16503f9365e1fe875d1b2b17bc46088cd2446487c41782072c260b4c9634d9388461da26c8c4090fb248a492695812899363e0a08d8b881249326c4c5f508621dda109c433020a084a6c1c5e70c1936060b3870f0ae135fe20a95c69afb21f43064d7b885e0cf40c683b31ae71ca41cc4d718bca18326b7c1a128d5116622c82049acf081cab581249ac7104c0fc4d5f815e00dc9ae4d598bda05ec1024d558bd2183c290887d0d92488c9468d4d81ca081a6a4c60d1a8b3fec3b44d418c0610dc3bb4d3d831a10bc1ca4d3985f60bf405995ae9a6714c40914d318fc234b6466875e962b1c9c3b9488b9116147a507c0ed13e717a44e6c7a5040d26ae20481ee914f03240f7488ba66e01e428c47258e4a4ef2435c43728e50dbe01a8651116a19dc3289357006a225c44a928525da11cc2ce836e902b0f2440a47978066194c45a414b8aaa0d640a5478b80ba51d23c3c667057a090238fd285255a50e2079c05301e5175e26c94788ba709a4a4443e9a8224e64a6e420186b208ca043c087040234d21b4ce331c86128471c420187d2080415fd32506d5080610083e9001217342e9807300e20274036806f0b1e0da41f183ed05f207845678a8f15722b640bd871f1bf108060048e4d07da17341f185d30bae0dac4e6807300e201b403782f90b1e0afc56787871d8a3aec6fc8ec1040215f458a47878012175c1b589cd07c601c41f6806d05f22b3c15f80731c9a5ac41008ad48e3f37dc1678d9884034edc6bc8201095212fc78642bf8bae0dac726956700e60afa2ebc3e926490bde32c804105ed0fa6007804306d50f6e03588a685ef22741ac94c48403080475e42d18082196411842bf8bae17340368522810f393404382d1093a196c43c82bf1e2e393417b82d1057e021c44596c686d34c944e642bf857e0b4671482f71c9a021c00483ed03c60f8c0f2836905a20f6c23296f109aa143c17c850d2d12283c015805700fa4c941f1968907d2273404a87a7247e1c7c4358eb10e8a0e5238fc2491d4d0da61b483db87b638e21b4c2f706d24b9c0438e4d0c53196c35e43698e3e021c72693c508ca0bdcb788e2900120fb41f1805700f20be431481d706d118a600e868b08ca196c31443698f160da43738ef32dd200d4b43436983be079473f8eff06d24c2a38fc71f001238a41ed836b139a015c72680870cb6360c01780950f4e48fc80b80771d324e3ca018f148e3f002417b8e2907b60dac38f8057003e3934043865b0d165bc403e807929da4efc4d587871af635cc6b796fd1afd1e1eb6987970f0e13ec6ff49ab86d6007400f8e4d2d7a5b5a3cbc4fb1da11e1eb7e84fb1b4d1c7e02b801f1e125bc403c87868c531ac4370871f0c950f6e3148797277e) (q (ReplayFast.packedGroup 6 0x17bc79a83910fd25b7c4098b8905be022c3648d670a4a147403b810726b200442fc80a11a2e05ec7b656dfa1b6545498e8d1b19be285420b8c4701da3cd41c887e50fd21f643e196e32dbe072a86dd31d0666436ab72d34d28d55b8e09b81591b162fc2b6fca1507be54542088083023a02fcb058d9117e15b0e37e8372a1b70ed4a8a931d1a36285466f8417190a0c3486890bd04ce09a42178f7b21b6311c07685ef1e6a359c80187e900da1f0ca49811d09f6434a98ec425142929362a387210e124c7250ac3b52d86285452687532d6d5b3e2a08458ad870ed450a96cf05d229343a992510b9a1ca43fb4a4d942a5454b618a4d14a21e1472f963aad9f0ed4b6195152d9e311cb6f86c92d7e05d4b5c8d1b2a6b108c2f795352c255b7eb6195152d9e311cb6f8a1505120bfc072833d072e1c4c9448df31a355b7eb6196b90f095b762048ea2ad9f4a2c50a56c3877e5b0a910c42324415b3628b8592ad87367450a56bf867a0e5250ac3b514295a3e2988500ad1706b47b5567f841e01d491955638822058c06b81f4a9a30284447804503e9527e9a6820a9ab74f246a3827b1ab54fa62de85c10a454f266a18eb704fe3b1a9b3c8c10ebd3cc62478e298bf2146250ad515142a3cc4208844f19be2944642830d1c5638a419e83f326ce0e6434b877b00ee598480180ed188d4d9e868833d00f61dec34690db04ea09fc8528f7b046a5344b454f318822113c7988cde9f37010c0514f318822113c5288c85061a38ac8688e29217a099c19e83951ef601bcb458187293d366eb478f9a942b28541df8332942b4fa41998a151b361044229833d0822532c79883990d2e1c8c39c877b00e219f4a70967f1a693cc619e8221082201ec44c877b2ac63cc4b5f9367046a0a9415a93c91c9e0fca798c63b067a10440c38f3126ce08d415982a500564f24b614f318822070c1b8823505660a94798802b2d870fcc2ea80bcaac701ec44c8b93103a0fcc7178e4904ea388415a8e4ea7d328546cd833d27d25b0aa75c69729d54fa60f0833d082206340ce968b11324d9c15283f31a6e38bc13f8e489b370cf463993e92ac6304cb6a8c990ea610446cd83f30552207480853e986025b3464c8603041e48cc1c9907d1e11285619996cf2dba1044229833d072e1cbc1ca84110e721cd450a83751b964fa2b6ed6cf18e6304cb6a96b91931406e80d8fa52db701b40508011020d5b663bf8452adaf15546af56d5883e5a8ab69d6d304e6099c85156d39ef2096c7bb56d1ada209a41338f86ada3431c13f8f78ad9f0ccc0f0841108a62856208833d29c20e5cb5c94cb0e5a1cd43708373043e0a9474883f3151228543688e52ad9b1084b664f298812079c6988f28ad9b1b44b44c531119e48bc37785e3078e2284919880f2d115b2e1b083f2ad171044037968b01415b1e8c48f9b04e64542ae3c601041e571c91956c584ea428ab61c3990d2e1dec03b820aad7f1044a4e968b846a5a2ab5ec411046a058c1b84d9b9726366a7fec07700f63ff2b5cc33d0e520e5a454c4091d711f1e09286f10f8e22a23b6c7130ed95ade0439250ad6301ec9c4549f88220fcca4f815d26455aa61f992df80ea4b7a910c28905f249c407286c924425baab53c49d0d495a8e3688f3524434884b09551588725452b50c7291a815a6e2f58e0aad3310cc92752558b3a4952b4ac72f2d2706841cc4f078bbe3c1ab48d4570b1d5a3e7ca825f1f8958ee19e94cb24a21d54b1d568b808a0dc298bc08b011e2e3a382d3170e095a2607282dcad0f02a47c656858e624afab3ec3fb07f22f32b3cc3df067e59ce9a69232acdb05d4739563b867a494421687571d6958562fc88d0abaf1c3c0b08376ab8f06149a6429185224ada35dc4f30da61aeaadfc48f09c956be3f28ed0ab33089c1b95591826e4932ac0c713280155d61f082c8aad70fec453556398e603b4609555980da01d40e6555598463af45d65553887e20a4914875caa9b123c28e554b8326124c2c9554788da1412a9bcd932a6b488410255279b2655d41025525905210faa90c2252555546619494f2aa2b0ca4a799514a53f584c94f96eaaa2f063c109551586921ad2a81d26f13554bbe36f92eea9e70ff4a76c41d1d9953ae03b877aa9cb0e6c2c493dea9c31d5c14683f2a997104411b870d06e53cd62f78f348f471e8c09254478316511aa62c06d0149530e6528ebd17b552fe141829ca9731f6492654ab87fa3b32a4fc41107e60dc411a9322a91308dc3868376a69b04049a654798dfa51d62a19370a8e7107c103546f99760c8466f946d8506224aa09c103282551a60f1833f249d50e6204942d24994d4e354870d0e9903fe07f9352a86b08d40ae83769da303b420f8ed0a85b49bca2653f990161f729fac2a506e54fce99b800f26654f963019244a78b054c0b1802aa77f063410953bda44a10fa9dcc82908814ede6d68572a76b489410353b181163e229d1c419083630c23b8c19f041d1ad635a877127331ca49b6c43127713bde12392ca8ee31ad477b928726da1dc49c1539787fa1d7c466882f258e3b6465247718ee21dbc19e8399072e4e56349939180f61dea9c1c3291cdd4db677786b4a6bb0f9c1ec8372a6a703e4015531d86821bea989c37306ea0144120530981ca0492929c3fd0ebe23344179252a5df) (ReplayFast.packedGroup 6 0x584c0729762a44f10742f79227087e03944139223243e08146c9961302ea1c4c3649264aec71b2417f576188625a12b3bc68b0c954fe690f8e0a869f57c49fc967685370d3c14d575fab963beabaec4310e521dfc3bb564788621ca43bf9646837f06fc3ed574988125d22badc24705b15d6620d843eaeaf19841215755808e090aba9d223243e549c1f3929e85bf0a2445488d30fca4a7a16dc2df079a0b6aba8c2050afe1da2a72c72f032a5392ba7c6fd0e955d360ca974b8bf24e32ba4c7d9245249341ab944cae8f0d64a2657458e161d42ba1c401028e493294fc423253d5d060228168ae7f34c486d570b818e5c2cb28504986b24122a59c05529655cf6213832b08a15cee009801b01415c4e385864aade7008c00a80daa1db5bcc87656eb88d2118c2b655b9809a012c1b8559182223dea36dc6012c1a495c01546d58daa1b6aaaac523091e14f298bc3f905411ace3598522969b2d340458c12a6270dd40288372a51f006400780dc9dbb17bc21182049d2b010ca4047e988465baa101c20325161fa24fcc4131db91fa61018eef251e080c216840b0762114c3bf955508160ec4101842d08a6487419e87e91d2a077c6de871d262627e4b8995912d7e0e5c39787390e6a0dd41b98dcb269236b4adc807d142a139c6098c53189a4c5c2d48fbeab7332646948d2b011616747df559183be393c95349f984060cf421681df0e3a1fa44fe89f9184656e46659673142a5b3c953949d1a6d555620583b1040610b4229833d0fd23b743bf8e949dbb05643b3960a9d2b102c1d88203085a0cf43f495551dba549c74a87d72b220dd2947c7e9066a4a3ab9cc505104a4b62b9bc63121dd5cd62fc9256ae67584c75cceb911a55cc63189138a6d7010c9b580a4ab235644b978bccab231024ac8528fa51e5ca2989d73126253a5637e8203085a0cf43f48edd1d2a549c5e688c1289956ce37e95b29dbb3b74665572f91824b62b48c5f92d214a3e947972f19755cc633186beae5f0c64642423b82c608ec1bb572b851e5832b8bc22304420beab89c407169a5cbc5cd57118f421bb2b87c4f3266949ce203832124e55c262fd92bead2b0dc43358240ace70cf438687091d691c763ab871c9d2b101c19e86fd1d2a50b44609527180d1b7636b86dd0c954a1e36496129ef306740cb802a9eef3e1c7bc825f1eed080eb8896730ec6080c1a49286ace75c443f497092e5558a65c4808b190956e65b4808b18c951b630092572ce54e5e1fc843e8d6b091c1ca420384061ad418a946d0fd20c5465d8f1787fa3bca0dfc7d5037d1ad63f48ca50642080c9cb8cde8407080c3bf8f1684071ad478b82030f0a10a42099717089d566628f851d09e656e2a9fc42f2d2952fe38785df2c511d9e335953f06e1080e78b86b508261fa43c297132e620c1cb878407067a10943b38c5b0ebe230446492231016080ca5f86fd2b311d9e2038283060e1b443b39366ae631fa4b898f170f0a30c46778407067a1094b97d52726cd5cb675c87e4aa4f17bc2119223243e549ab00c4312c0119ae1b8866b06e95c7e31890dcae331c4c2cb56798c0259e2b67c41302c60ddc02681f4a4e70a843b0d35b0ec13b2619e8ec89e2f1fa4b8c8f171db349cc76c8cde9def17b42ce96ce8ecf5c3c90f880f0ece0b643898ef6ac53059c9184203880e03b41418307040605d4b5f8761048e58a4460571981565c5e3f4832eae275c4c652531386e6199c98956d981960a7a72ac33d1ca95a4e2d4846d0ab216e427e54c385065c7a76cc311060e32ea3eed3f905411ad63ee86b517e22f6c3f48bcd060e3b623eec40b2db25c6235ac7dd298648543ee84390fd249cc35a83fb2cfa3a8c414567d883a10fa3eec7e92e5a530c205967d0fd20cf41b98375044e04dc212831508125c5c92687d70fba487c40596a12d26031c141829aad275a4c66556a18efe5a82b49c4210da25a6c3b39693198d5c5eb6c9716ad271c4cb4954c38fd2530ab6cc42b2db15cb666f8cbb2e2b0a0c1839714ae4f10ac3bf9618ae331fa4a6197190852102cb86567dae4e5c443f48bf124e659f45ed841917e210fc41492291d291ad61a486b519755cae19897298f0a438ab93d7110dfa1fa4a168cbb194a0fec9398419087e5c96925944cae470cf4b495721885248cab8dc4292e355c7e2038dc126b63a32b8ec60124895c6e072900eae331fa4b8bd713062a5554b8b96d5180d5c5e1419715818e59443ee880b11215c4e66596d5184550b6a169650ae231fa4197921ca2fb09d48be570f883e108462d50b5a16a0e62b86c32f089d5c2e3ee880b053d5b46b688f7d217e09ac8765709ae120c1c1868c64ae1331cc18c8ca4ae0f180c92b565590a21f0c280812309da5952b82d25908795c0e29e912088b317b422c55a38a620c5421086d12b4548469088126ae030ca41938c84adff062ca3556fd81ca048ab7dc3fb2deb050492656f384be42fab78d60d0dba00ac12a82feadd30acc1b856e380da01c417c56df8322579a1b1c3e706c60b0a790cf21190a0c3466f55378852114aa8ac6930dc128562f78423067a0e5cb5f871302ea54da0f5c0c903d51fa650a842d0fd14d662e4931d81aa02f286dc409114d1fa650a8431142a436c1c190db048e545498e8d1b19be285420b8c850b120c342178c4701da))))) (q (q (q (ReplayFast.packedGroup 6 0x2aeabf1d2b108f61e343348376afc319743308372afbf5f7c5c285a11a215f7e2d38599170d5f7620e95529d570154755436388220d8abedc9bd063a271abe4ca8d0b4e2b126a4c5e71a913d06be48f40afb3104ca90837506e6087c9e257d787fa5a0abeacabb1ba62a8aa69c0c9173d0cfe19f94d2afa756e406d57d1a006043c0898f82a1db43b485356f78022003c08355978bfe3c2421b93fb041d3cce2088f329f9b1044acb436badee0daa7aecfcd1eba5f447ef505f8392071c82f57d182123e0a7aec10d02223d72ac8c04701493f368058fcd022e3d82801d0032b22435a151c5e905460812be7c04729894ebe3a9833d275d5f36033824caf9705740a7934ca2df45bcbe5825f04ee3e5abe5cf8f04d645228b7d16f1f7a09748c64eab8822013c0298eaaaf935f247ef81151f055f2608c811b1eb93d0686b8f411ef55f1e0c7858eaf8b1994362571384b6429262ec543266a141c2c7430798ba0c1ab88c41303be4aae93092ab07e5492e9258440860f5c4cb88830718c15c4e64e8c6b06322bc262ecc5d2e25554e1fe9552af875f14be183110646302abe2cabd15820c2c55c57c398520c3460657c1af82305c1888abaaf830c1418e8abc939b17a420d89ccaf7f107cb4657bd9582589460d430786060c1c56947e38bd2106c3f157bb8b9e148abdcc8570c215c4eb898adf062e2b3a62ec31d06220c8c62e57b78b4e2c4abdac5ab011a14d426447a38f461102bd9c5e50b055ec62038c9cae270c141858accae230c341818ae2ac0b006c00781708e0f1c1cb8955ff9ba649649cb4807900e57c21a7c0d1069d54f620f8d58a5cb592497253f9ae2223521a6c29d069a5812403d3f9100d4b96aff953c869b202c1a688c925c9057e0af81d4aa7b0ae455a97b12a7a0e8405583012f5e0cac15c8b0515b62bac11497aba4da232440580d1053d54f6bd982b915925eacac5953caf570a1420697aaaf670ae4bd7832b2a7b2c1456d8aeb04520ee4a9e57b1af620ee405557b1a5165ebebcf832e9d733ae470557ad8a86368abd5c2b9164a2be43688aeb2bd6234cb09463f8cc618fc35e57a9832209441cd5363a6c608f40fa57a782b607f2bd1c4032b4d37de2ef8df6907b00d441e57a18bbe07eaacdd7832b36192abcdc5df0add5cc606b815703e95c2e24e93a4ae0335042079537086e180c1c5820ead47011c05056298042006c083559b8cfa0094083541d8a2e14542715239844a009c00e81a5073d45663348710a03717fc28685868573592415c41e9880207a2767d24b1185346e0ac96e92c150b6e91c82da90eb1c3cad847718bfa1dc219bc04303950ae615c887518b60cdc68d841b19320c9c1018d0707460fdcae64337a2b2103cab682b9283a456420781df10ea326419382031a0e2e6c04583a720360a2419584271d9e3e7c1f983372ee634a41be96e30141406e1018d0719322e6c1d3808b18b633bc07683b92035507610182b91a0e326466582292f360ae40658ccaa44f05d49a551598572080c6838c99180e4564bcf8ccaa2b30c9c114970a90eb080c15c8d07193221d468d8f2987460fdc1938f0c90eb10a443a840d2b3521d615c8c99064e080c43a83351a0e3264665822922b121d643a941d25160cba43ac2030572341c64c8ccb04520c9cb858c0685735cc415c8875040630f421196a319aa31f4193958b295633da43ac203057231f419397312f425ea215cd7a305725c0443a97ab2e02311cbb684031182487c6c987131d8a1a6c96a4b4d82ea1c4c07286c92cb2555215cd7a32e025cc415c841521c60ccc1668b4d1f1a02a4a68849d00ae12440389115219e1a146ccd31b108e200c1274b4dae0258a443ac41d07030fdc766437d8bbe105406b8d9885735e8c72f97012e623ca473090e306660a24bd390f72f5a10b41be83f3057244e21bec2cd06fe0df41c09071219e450c0338683049e20044228b4d1f1a02a424e853110ea448426b9114969b58a45a683f7244d5eb6bd197abae025ea6871928b06655e9e1d183a717115e960649211114d5e8ebcf9730af431034214959a9e6b108479a579f881a5672ba9c42d2ea55e7611490baac435884229553da366580c8b1429787fe0a5c1aa834b2a795e6e7f493632175114639781a4854308a48524285884a1142060c28501820a82bccc0e52aa95e5e2fc8da2af2b0fdc1fc8cb0af2706340e7579187fa569abc7d44b05911c8639085470b195e362ef9334adff4d34b7f802aaf1711b42ac452b8a56049abc4c28307fe0f4aa0ec40f283955562fc95551cf50d46914875b10120f4c1a8829caf0f1cbc3a54f4f874a3d3c6f25785a14e5d1eba3924caf07008c00e81068d6b10c42ff977f0da64afa16bc3d1066e1ad416b57818e524afabbfc5ff0c961c9436c92beaefb1cc49c6573f88125cfabbdc04b02d10b7e195842705bd5de61a28396a44310b4910537b8b7a4deabbbc42d24e11bee26b80a28a97152c37d566f88660414b3757758042004c06d529fa446487c94f57738e06050c1ad57718a7a146a699c3151a655dbe0a19042ae9f5134389974eaedb100c3af526fae8649bcaef4ee188123b82bb5c3a52e0a3792770c8d311b25d2477057698e5e1d3a228c3b908a14f9e21493e69e533ca45de57678c5e1b82bb2c34307315d8e911921f0fd2) (q (ReplayFast.packedGroup 6 0x86c10e83d2941f107c507589592423bec52a491386264b1a485d5c92b81207e489881f121629cc93798a49217207cc54989b314e62bcc4a890ab15f445c30a912ab14f62a4c5398951c8a390c2f99256b14f207c485d73f1215207e40f98a6b15b102c19e83b11b21629e48998a6a7171194234938ab15711942348a6d271629e2489d8a13136183c2f385e50bc6119423489130b1a1c9cb9f892092275cfc48949b188ca11a44d8938b137562a6c4d9437314e1024c29875f0b6e5722a1bd8a9286e118c30986151c6a38cc92b58a988c643ea3edc7db10be156ac4fd89f0c19628e20e843cb137190431986bd3136628ac53d73f1235629648d82031469628e2319100b14322a443f589f8bca14e4489589d8a725ad2c4dc4fb2a05207e23184690bb6207c2b798998dfa04dca1c481f88c611a440f58978fc22334ae05503aa065702c4ac5510aa650e2a1bc463220d0e0e1c194369777050c09f8bbab12731e45da814116a54f8603893e0b1230424048588f80b204442618094b11b016c01981af04e6025a8d6d051036a46b233ec2210c9619f400b94b4a01b43647c2810f201944262078d9ea207442489191170952442a832d10320ca15fc88951038afa15ec8375033a20640cc2a8903ea20715542a99102a213623488c84ad2211623625f84a72219159e26f865f10f11586331847b0ace1584a0386130a795d9e35897670d79622e18795acb11301042394daf80aa4f346d7952e9ad335a46ab857b1a9d621e0dd8e44a4b7102492d95c0b10b18643c254bd89a64ac297fc5d50b964bfa9e6d3cd1c9d147e173851ea4f301bca5e45958b2a49e440c588384ca389294dc3ef07ca4a6c2c458818dc20bbc28d53438baa4d0ac3fc065282d61f671282691c5d61ee0d994a6b0f30f143af4e078cee381ac3bc05f006206d404b53b3a7662272c3acc890e0631dac39d73b02dd61c63ab875305d254529e6c75727990d9e0288366b0df23cc19489c8b0db323c3688c6c858f1af41634f379e1e3cdc2549856afa3016c0d7951ea6771d5c3aa84652fa1221699d8884b0d7354c25f8d56a82b53dca0a56078bde581aa32d465263159de3ab875508ca59dac34c04d05664ccac33c02f022e0252a8fc4bd2a3d619679b84b11aad618ec318ef9096a3c8ac31c4b9097e3bd2c30c72b0b19617ec2f84a3095a3be2c2fcf0f09723bc2c2ecd791ea5616e98d8f1c9e173c4c6bc8f0ab0b33b946bc8edab0af3cec6bc8f22ab2301c4ac8585582d658640b858538a5a19eac28c65109464d5ac27c40f03e961362bd86810e35428e7bb827704d6428ac25c8d10a0e4cd216ec419062610fc1e382dcb0931b442904a0f8a72283ac23c41b0bd24b02c22c4070cf5610e2f4867a82e720a441687d92452215c0b9944cb08305046c59281305560fe2fb8429041d0fa612d83e890d301bc0228868b07b1fc4a82583ba3321a2435556c7ad8e099c12d8f94b073127423f583780da028aa05c02f04c6502ab76c0332dd960d60d8857d0b5d60ce02e8263012948ae159922aa6331a1498c58318e721cf487b582fa14e42fc12e8f7cb05b0c948ce582b8b3235c2c14c3fd1a61467620e85eb233a59f2c13c7d91b15207e2ed856c8757207c1d54ffb8bd2183c7fd8d92b04b103cbd051eda3ca47b42a891beac0b5814b0f5823b0463e447d1825b1f31608ec11827304ce4532c11d16104ba46126a2c5e71a89466639c865b227145e68d9917904b64662b25c72f11a13d6e7ad9480a84f1794b2594270c151dc62148770b04310941dc844e9b6b0fdc18f8db4aceb176c9185407acea1af43ab9406b03f14ec9715397863e4e5aad8c33d076656c2c0ec3fd063e572c9cb572b8dde1e844415717abbe1c0caf456b988460822b16c3b52d7154de2ef962c8f2f09dc3cb4e518066394236bc40f2a6d080601e82008a9703f4b954347868e152a148c6d7052155261359548aa9f09acaa74d5588463552abbc5ef2aed544e02095129a735c5c69c581b87fa58cab2bc5ef2cad22f622d88bc9b2f10846cb5819b03234242d38b82b03316ac2d28b84b02f34542d38b8aa00f1cbc2c64d95883236527dec5e7200e18327d4cfa9096a3ef2c0ad24306e1604e0ca93dea76f058438793b72bad60462f385e91829086610c860cabaf0f04aeb433f829e0cfac07c5e70bd2179462c57bf81da5efac06c5e70bd22b2ac05c41b1ab1602603d9348a5ef106c97b5807a5b22b8aa39c0ed28e5147e2e585d50a3d60162fc858eb00703cc9ae57bb8b8e5eeabf7c07d09355f4634c864aa00717a43eb87d9244621fc10381130c1d2a66bf78a989ec3400cbe88f610236402a755ceab08f960062f392c0afff18bc24d4d459a8a183abfecd0f0b4a3452bfdc3df07aa0dcab30d6610ef54f4e9e98522afeb008400980dcafe3087cbfa53c98af6121a6adcd5b27915ede2e585d50a314c7e11097f0a377102c98f4f0788263c1a771c4bd23753b260f08ec895335edc54c4d5b9ab609e413e8ee291c30c8c47049c39392270c18888f2aff34f142214363882208d4a1a836306e15fde1fd81eeafeb088c16157f3a7f61d32b3ec3fd2cf95fc6232869911a2293432557ef8b56169454d57ed968a5fae2d58c409c27017c70957e9952e169c585433f8a920cfabf3cdd30fc2233496c57e5a5b2) (ReplayFast.packedGroup 6 0x119c35e8531207a393c88d878902de177c99a925714fa4e2c89285130e6a491c8324a3588da43ea4c2d03320712536ae0926b2c2511a600f878908d2005c05044698f12253409b846508c64e6c53084e7130a262c2348a73028628d486586410c66118c35e8fad0aa63efa234c46308d25e6a865c789129a06dc4c2898b08d2360453990cb0c8218cc23186bd23ee155c8e250cb8f1225340db81370c8218cc3a186bd235926163c4894d026e118c4c2813f0ae61c3c51a4a29881628a284bc4372cc53cb63af88c910aa14126b9c33d086235ca68dc4a51f0d2a261fe95d08f8b100c3e295de94db160484b4a418bfa5f1a517d259249928a619e83b106e9289619e83b1143310941ca49fd8852469a4eed2810c2126165398141129925b62108fbc92bb3e3412e90ce8f1318cc322846308d226143c4834912ba25b440f89732a6e291c3888703228125b64c2836912ba294440f897303be119c23487850ea6508a4aec78906920da431d8633003e005c322846308d20f0c121895d13ba207c4c5953714e61c4438190f3216e09b412d822921be432c4fe832b0ef525763c483c312da10ac3bf95f308a6103431980170692090c40f90bb12ba08a44b0496d8f12100c4b689c30bce207c33d853911cd270e40f899092db18cc00b87890692090c1e184650c8a118c23495370e2225b44e18a790b32604c54149c38f1226d6201897d8bce614a4b6d12721d60d548574789a7361e244bb939b130a1e245208a251b66056452c86410c66118c35e9101226644923c4c985103e270c40f9695136a25b440f895d0786190431d8633003e25f46ce877b0d7a14b488d90ef21921e242708269225925f640f895d0c8218cc00b846304824edc35f897d2202449487791392166154413a91350e7e44b24dac81f136a18cc322846308d254dc50c87111452190431984630d7a4404796912494330f0c92487c72be656d41ef84271a360cba4ead6d3305d270e5288a21249225ca4dac40f081625b24c2c9c307fa0da44c28a35317662f45174985936a0ff440f898512ba0e8c21e9683083a25649f2899093a321fc91495de936b0ff44e18985136a62ec23184692a6e29b44ea89d10bca577c4328a1894db0e8c1928440936b0da451a89dd074610f4b41841d136a4f94544498593860da42318469105248a44c28a6d146a54dcaef8a7294db26144168857105248a44e198bb08d24bd437e93711432179453695df145d2866306989d0c1d261641688573176207c1b4898b130a17946d049c3b176207c1b484631432262c4c285e5138620a4416922910ae4bd430686fd0b323b044be4a198782286437e833d1bd126c62f185e70bd217944d8569586d2629250cd2f5119a20bc4e1c3c1103e2864b3e89c3064a25724e1c33d0872005c0ef841302b237a41b896952f261bf49e692512f86270c6cb832311f528661fe8439103e28644c8895d11ce4f94191975912b1286619e863b0c66007c00b81df08260564b4a8371279a52d4928962d312a2862b16c4312c5962f62f29852b1771194c0958b98f0a1d2ac5bc87d316b14bc3075327abca1c4c9934f398bce5792528c36914a2118c2348f39316a292c2cc85a1148e24f4a9b98a8b16b16f44514f39b16a0da452886410c66118c35e91c51e7247e43c2894914961794304887d10fe48a43ac95c112e6177c52385410aae201482884f903e63fcac5ac3690a5a294215fc01f002e0afac59c5150c3962c60658fe292ef207c4bb58af8e221d42c55d06520d1163e2f8858eaa6310a4a9858a9903e25cac53c3bd23754e6e9cd98a7095a62a2c53c463314e119487c58a7a736128425c8465314e4432b56c5dd0c355a962de8442a86f1e14895539b8c66127431d86ab08c643f49cd84a322454e6e232910aa71700a400b846308d205bc2b685df02d14c9e2328469293525262fd938a9147119423490068f8f190431985e10d7a0da445185df0b7a18cc32287110e6a0d24c52912508d211942c684630f8e169c2cc894902b24404899c55320791f1e23287c7221d228e32086330bc21af44514f2d8aa244d2451d1250bbe16f41b4846508c6440488791350aa229cc3e38713114617942f398aa91473684c29887d078a0ff490f8769148e1dfc53c47c788ca11a42c696a5226d17863e385e1103e0da44c5852d0f13207c47396ad0d361274320863308ca005c23180250d7a036c880910f224a3f8c7c4803b0212045480890dd0de64f2c45190c924524c6c9cd87588bc30da424e86410c7618cc232801708c613843c4941d0d7a1784993854f2202443c8968fe32266194401d86e508e64374419825725da4c6c8644789893a0da4320863308ca005c23180250d7a178406d854f2202443c808912d1fc60194328867700761e223e3c81f06d2262c296846508c61394271869b0106119430f943f0d92039447387c7064e25721b4c81f0c8218cc1b48f2d0bba1af488d853111cd3cb697183698a760da440f8f2d12ee17742338469286e17cc2ec54378c8218cc35e8e4e86d31194231943731620da4c5758b188ca38ec25198a71c9162bec5798b108ca629c88158b188ce11a430986150bb162bea1b8465222a12848955437a86e119423190f9094e43f2c54d8a70c8218cc35e912cb14f127431d86330d55626ec4b8d8a87a7))) (q (ReplayFast.packedGroup 6 0x239c3ab866f11db18d435e48e7a79a0fbc1ee967a8cdf239c1f785cb07ca174433788ed26860be44688389070e1642476c01700860fac2e880b320be028a473c07325fd23869e68e208cdf1d4cbb344b59dfa228c73093cd1e4e39f47a48271096a1d0400b8f49279a1d5c3aa866f1ea6238433886790c96088475248e1a79a39f402085951e75228e3a28e60907b0d5463b481f87ca0fac38983968fc7106c1fd81ef0fb2400ca9247c7874a54da3c4c5430ad91dee77d92251e691bde194853925811b6e21597088c934664355464584520a7a320d0631efa06a481846339776624a234d7df08d1178600b86671e3d1446009937c89cb1bdcbbc44699a26345c2ce8b8888cf33142d38b6a88cb0e8c18b844088c70ecca6b436986461102014c3f72bb1009642f8852802f1e2400b401f8b02442a00bd19b103e0da400b88e70bc226441fe8539003d005e23389b1002d007e2f3860f111220bc1b4841d004a4b0421e986f0752238200bc36900521784234841d0bce25040128465003e005c23183fd0142139429292c1064a61ba233c6fd0bc20da497a88c11196487c42b84670bc6228c541446786d200a49cd8465003e005c231860f0a4a119cb4a8a5c88cf1784993853912410da6014881f004a24f44b985a10b4e17845258a4714aa52fc4d885e714421bf4201875d1182232c911885706d2183a014c0250c821784319887d24460da4528802886d3144423284670a4a191428c40298c821784012863311061f0c43e921f244629542f3881f12e6077c30298451c161e144f68a0d00523984b9a402985120094481893d0c9200a400f801706d202844e48327011604940938d6d01ca02fc36d46458bf218041b446418c76178449089530c8218cc444882f08820ea44f146418646278a31dd5d11b0518ce288846508ce183430885e30a4a1462234c9530b4e29e2202d39d10fd0b1e1fb82c686d3009449e8a55134245f452542c7874a10f215fc7e326c20b4c7de424187f6628a083c2731079009615f836908d200942f08920804b0afc01286410c661af408388fb06d211a4b5a85e70842622c47941078482103452c40258c760afc4768241003e005c01280db080a0b1c083440586d211a415f852d048214442328467251a148c47d85ff083e612449042bf8c8a090419582bf080919164bb89670f8e18ee1b484690a5a25dc4d285110c8218ec31984650c8a077c202959b0a3a14f4307849d10fa21fc90f92292eda25641df86410c66077c20286bd0f1218ec232801f002e02843bd910f219243bc7c48267274925661b48a0508d11016120840d0a22190431d8633003e005c195828923061af44ac84048f8f0da4288846508ce180428c853d0852078432486410c6600a400b86bd2272393c3e3946cac430c544e1c4212b59259e1b484690a72270c8cb896694b30cac52c8d9cab2b0c9c04581248d8310943604a3b87624b2a502ca05147649c62f38e0aa32f1084c245183884e0cac93849bfa19a44ec16a901492c3179cc5a4241848225824a0d39b12811b061d894fe84830da423485e10c8218cc35f9183081e1e2436085250052007c00b8025232e0374b95984f02de0efc19782e7251609040509823137d465e207972b2306103c3c48029003e005c0129595309e05bc1df91bb089e10a408351838bbe103c0128f56a2fb108c6ac51459b36097413b919692bb257485d4f11a28a3c44136827104b2460a788cf1104b645f24b0c9770d8214941b484691386179c4b049bf937e6044c2240abac4202aa4b0c81f12c15cae2888465004a4fa47ab4a838bce17945415707ad8e43da3bac42b0ee95bae20795e08d83190431986c122365ad61b4852d08d1565600b802501b926ee1f789baa3370da4234517b885e083a788d17b04be466a52cc42903c218cc00b895905120b0c7888242928329642d38940a96b0edc6ce52598bce1d927f5c31904523faa92bc41b272d409e20c843e9d471034aca42c785121904319840d06560b1a532d72b0c2126ee9e682c2880b52d4161434f880a0d3a4d2c5e70bd226ea4acd3cd07de0f7419582c28a2325dc1b484690d92190431d86e112b2269429681df0c661af488d91391c9e144492b49a5a51626924acc97706d211a429686410c761b8494586c91386179c290860f078a108c43f88ed1d4625624d2c36908d24e6c53289a5084614b429049b18bbe5baa4c5c40f089d25de1b484690bc326c4b5089b10bc229444c54949836a409a2f0c9b10bc2262c2ef89490e523c2436492592d6a0ca4bc845e193624e6c4c585e112ed5a5605084e4a4b34964ae8ceff10fd54dec0592252d05508e43e8da094bb29744a052578f8e495aa04c5e927170ff4c2950f3a44a4b1a4b0d84512c129762d08a5c936317fcbae90f3136217fc3a998a903be294492b50f38a4a43ca4d8c9b126e30ff4c2152f987f6611a952c3fd308d26c6b2389a107fa26c4c295259b13e18428d6c3fd317944ce3ce8e9ca25b11b488050df8856437a4b3c81f12cd43ce2ff8465003e119c01292f90a31437e3bf95f2a1972154441503fa54a10f2760d40910fd262e0f0898a94fb10dc96d4a73a79a52d2530c70f1d81262e3a9970692371c0c81f4513881e6082234c91b057262941a4881f1316077c23486410c661194014801f002e) (q (ReplayFast.packedGroup 6 0x4fec70848e7852a18c472748a39da6351c020827730e23ba433985951dca198c775483d800218a40e3883d1d6e4a6c3748eda907b005c00088d10d321ffc11086290d36071c3ab85cb07ca1d4c2e882750b12323cb38872f181e1d346d196730e0e230463b95df19111ffe0008629038e1ffcc2f883d098a12e42bc8d4a907b617c77c84bd103f15e46ab47ff838e18a400082210ffe207c99d86651e75207e34d8f0f1e6e61923ffc4c5095a12fc3ff8f0b1a9d1ffe110933b0cca13146ae857991a202a40ca8f5a875b198c79d40018c52071c73083f100020eb448187ff103e15e441e8d571aca12e46a585611ab920f61f884c5097a3d0c77c85611e75207e76f84c51a8d1ffe69f84c51d4115e61f583e50af2355c25689211a9e4fec1ca4579a79a61f426284b11cf23c3c019950512421fbc9fd923f0af238222b8c5e71182232c90f88570ed61b8c30743ad8c52071c9e680011cc238bc1d68d571cf220f440f8570875b4f34c3e8d371c4206ec3cb881f0ca638ec72d93fb0ffd000631481c7000238bc1d6886911c239144ac8dbf0ff34b840dc83532589174e6bc91368ae31cd47a243ad9c8a38947178df100ce174c71a80492486239a000c629038e4f3449e80011cda39e47328269075a228c4348df500ce174c1268e71097e42b46bc8e7c875b4f347368e6504d239e41d68df503661fe21d6d3cd1d0a39e41f583dd06e61a6c2ea85cb0b86174443485711b86155467d84ad0e9a4feca384001838e18a434d83ad12ce21a445189410e9a4fec0008ead0aaa371a4a0c5c30ba20fac434857111464f341ee83730d3633ecbf98940800318a40e383ad12b224f44a09545112e4ab41198001049925064a0985e92cf256434d89530e9a4fec7878e151df2250602492e90386239a1d6c1c70c520eb44ac893d0fff3894be68df0875b259c2928e4509720eb4c2c8ed2875b25647128df10cf206cca6e87ff257a0eb44a0835530b9259ec31804930c6518479d84bf1e4d256613a825f1d2523ee47d88e092a73b7c1aa8f4291f723ec717462987d6392473086290e720f940e3873f072e4f341f583dd06e60fbc2ea85cb07ca170c2e8868d1d2a371435582c90732197c434856d11464a8477e8d8d12a63cec2a88f5292a732b40688be28c5339240e38629307624846e28d5c92430f941f583968c53392473081c70c5120f69e683eb07ba0dcc76f8f4304e620f2314d3cd1c4260ec314865f0d560fac1f2868d072d18a63ab89530c5224824a9c2731c5d24862e8873f0b8615b49e683eb07ba0dcc4908e5707ca0fac1aa987518f23cec0dd859b16a6593463d49419da60d5478149218ba2170c2b68eeb30ea3b7c76984bb1a8d23ee1aa8e5691474f344518e6d1d0a0d5c6e148a3a6020d541ac8dd08fa32fec680926f1a3d19be9378c4a8a3f4f3474383531bd512d6334874c8713587c0e741c792b2071c28f84b507121314337850d0dca3cfa1c4ce610e8224f439d8389038e147cc4184b51242226c3d788a30a1a1f42451c301279a0fbc1f2875305f631b4c368e251d020c542d9c05d2dd9147e0e384b51146147c28688fa8a3f12d428f85b330be14946bc8f13095a615cc2f451f838e0e2473098830e821cec49e8921112a4bb428f985b1d5d147e2e885cb0b1a620c28f85d10b9616349e68921112e2254956923f128239d474d848d1b764dfc6c28dab1c06010c036944492835094a468ea08a3f147c6a794251aad1f469e68e211cb638ec722865327764e4cb554389838e398425a83890a3e1cec180929b1a6e19bc2e585d10b1a322c7228e3b0af615f41c38e168b6716cc6a7466f898a12c478745b3895a355a28fd3cd04e209f469d43898e764f349f083891c42396c7228dbf1c6a09c433a9432838f071c715438980e252b20e3ce61096a238428f844d0e760e2412f85b3128219bc05481c70392396c7228df10fa236fa4a0c25f098a12c40198f0f0a1a3cfc4a08ddb0a1e36c24a0c7fb255a08c414a86311e7519be3ab8d570972352c5338d5c8b67097c33c86a5112e2254956923f0b6634dc9bf80a9038e37c22d9c25f00661e2c3c982cd25850e26730844d0ea612d43c286050e761d0447082170a3e228c1c48e251cb6395c72298710dea394c33782771a6e01c49f080a91b7e069ca5685b31c6919be33a96ab1396323c4a988968713172c2e889411d420e24c32866f1e1d25062e585d1095a12e42628941071219bc6a7438980e202a40e394ad0712617a4a0ce9b1d2e34fc03994a08a3f1d0449e44b59cc2228c25a851f128125664518e4892a71b2c41c494192823b1c75f8953097e3b0a4a9c9411d8e4f3473486531d1e097c33c87410d4a3b2c44b8895255a48fc100937f1b9a37ec4348895247e3b1c74795491a8525062e585c30ea61134c42493da79a194c3278e849243551435286751d5d240ec3584c3098a3c8a28fc4b50a3e61c4715451f896a38acbdb851f0b1119be1c3866e91f7394c3728e4891cf170c2e8947c8713172c2e883890cdf164446844b5914612d43378f490cde1ba4793466f860219bc3ab97c48cdf4f341f783dd058250ec4dd44b59146392425a8301279a1ba485682710cde1b94795466f9dea19bc6a988e711e70a5431848e7a79a42b402087570f261fd435e92af0cc63cbc6e78f228cdf) (ReplayFast.packedGroup 6 0x5b9c1024db1867a579a6d5c33d07660dd26cfd5870e21352e20d8311277a51ca3b9c77d0bea1c9c3b995ef0c3a16fc6a54d8d82f616841514d898866005a6c2c5dd2bdd35feb48851d02ea1b24a9a48c3860a230a6bcd65b0249116638984589aaf103c2ee956f1aae110a6b2c6011ac348ccb3f88e69abf008400d8a4a9ab716846b84d57b07e32246db4d538f3a577a2f0c48f30090be614482f924be178416040fd8512035407e960c9a9f0f040e74d4b8a1a16323bbc5f50f0210ac3bb46df8dbe3cf2517c3fb145e09026a3c137304d350e911920c9a7f02fc90b4d3b8a864dda3b9c5fb0ee534e620e8d2f87ee5daa00bc5f727ba005c1074d1f8a76187248bc41d1a9122fe2ee96108e6f05ec77b45678db21b4c32542bd8066097402e96f9283d0ab615682bd07e50bb6343864305da18d4a5780152932088c00e82251a3e159c1f987530b961754c4045678d0e18d4a578015293234bc206833305de1b7c112864707ba190c176801d1a3e291c20a80a1117e4c342b3861d251644941dd87370572245a39bd43f28ae08941cb8015004e1c4c39b856d02e2073c81981751a7134be00a801d0d0e190c1768635295e0284a4c8027117e4c342b3832f066a1b7c1778449081e102c9a29457287e4b949458d2f0e261cdc2b69855039e05d469c9033224934e653a9379134d34be11283969a3f5bbc80b42ed85da0ccc21586e09a03027c04e802a99fb515c9bb4c8f84c64e3a644c0b30096005a63dd23307aa07ea63cc637076a0cf431c862f103d312e3948d88981f016469746918d621a4432546f98df24b443884be380b200bcc484bbba23e40540888f8a96a727cc1e2867a962b0ff419297589507230446592230fbe081c53ccd8b1abe26aa533c5410bca161252ec3eb07ba4f341b8871094b317c4a244017802e48d252ac01722111dc600b877094a3005cbfc4a4b802e5f62523c0171e65288600b9520941b005cbe5415f802e057a502c017255527b600b971093c7005c9e24707802e1c1a4e5c0171ef1272600b96fe9363005ca2349a5802e5dfa35ac0170d69268600b96e49323005cb3946dd802e1b7236ac0170da925de00b96f092e7005cacc4967802e527a4acc0172b8d254e00b96789283005ca094921802e4d3207fc01701fd240e00b963a91cf005c6cf48a3802e34e2392c0170e4920f600b8d7e903f005c75a47ff802e3a420cfc017033d1c6600b92988d2f005c9914663802e4c42325c0170c9500ae00b802a8c9b19e402e8273283e19e43298273285d18a615d93328af3553c2d945618bf62c5228cc04909a611fa243c11126090fbe1da92ca875b0144a5b436f8e32550210cc5e70431071e024847c8003121c1d6836f0ffe0004314869b038e39841f7874d2c961464c388d5b00e2528228cc5d50b96148c28c807729d60b9ca568d5a87df005c110869b279a1d5c1f785d50eaa0fc41ee85cb07d619a4921933b2622192c1b886710e22153c2bc807b0a4614642b093d105925474a508d5a8af34f342ea85cb0b8617442bc827528e261ec6fa45799dae37f4a548dd0890f071c1b780010442121c99d8669279a0fac1ee83730ffe31dc110933b0cd223ea28fc03300b6025a243c017075a0dbc3ff8001044218a434d81c7279a1d5c2ea87550b96170c2e8851f28e219dc24383490cc61a5c325864d26ae225497694110af1198e2e885d5279a172c2e194710cc639b43aa874d0cd2490c3888dc30a9e06e48b285ae890f00041d6851f0ba217549e685cb0b8651c433181c70c520dbc3ff869b07ba0fac24387130b1a33f4c0a874c890f005c00083ad0a3e17442ea93cd0b96170ca3886630c521ffc11087570eaa3a1c34b864b0c9a121a331d3cd0af615f47438579872637d228fc1c706de1ffc9e683dd07d615e4921837118ee005c3148653038e00043ff87550eae08841b785790cd2192c9218697075a147c9e48ed706a6375a28fc51f1dd915e600b8629038e00041b782210d361d5c3aa85790cca192c34b874c8af3071c314865300020eb43ff869b1e2619dc9ab889525da1d34a0883931c190eb61b787ff0c52071c9e683dd07d639e476f865304ea15e47879357112e4ab49708ddd24860eb22bcc629279a39e40e38edf04ea0dbc3ff800104420f741f5933b0cd20eb61b9895318ed0dbe3ff8001044218a40e393cd06de39e476f8ef90af24cec1d687a9112e198c9fd8e09311a207a331d3cd1cf23b7c13a86532d563d121d6d3cd1cf2010476f82750ca64ab411983ad12a515e69e68e791dbe09d432987551e1e38549ab834912a6225c94298890a9e0eb4388436f8ffe18a40e38e610af22384329836f1da63bc413a867726ae225c44a889b255a4bb43d792e1282239446ea8e0110d2352a1b7ce2f0ca609d493e883d11ce0dbc78c88a30082194c3aa9285255a6224119854f06921c443318f1291cf194c3aa8d4f1aca38549ab8349112e4a14c44854f0e22198c6ae483d907a38ea451c8972d561cd478e483d84ea531c93e86530cee38549ab8349112e225494292ed311250442a7883d0e3e37c241ec7551bce1c443318de08e3f04bc0e180450e3d15e62bc88e09033044c07a45798002088499d87ff0c52071c41e8579114661c471a82750c9a239c16887f5255a1ebc44b88192d5619cc6b08f592fa2)))) (q (q (ReplayFast.packedGroup 6 0x27a2521c5e9147b101cc294a378bd251ca501c4251406190c31a86bf1c9d287694089aa9407021c9308a030c8618d450e8a370d7e437251bc6430c6a088412c86bf2191287610f86430c6a1afc8594a03937a103cbf3895a932f0f0c050490f84460894206808707e5241e49a814712451b1629d9344890717ccac34451804e287400a82c5121e103c0b489070f06190c31a864708a217dc6cf95870c36120c3628997126a248c4a181472079265e6fe8a2712f204fc81e4451858a28741dc8450921f0b143c1959c920f0b143c18e57058a103432186350446087cb7986bd05910b1616288ff143a190c31a8015004e191c10f89070bba280c487871102de110c20a86c5207a42cc1ac9134921f280c48385dd07fa0b1450e95ef11ba24744cb83a52d061f1c413890f0be25eb2501c2c511f9241e1628a1d0c6a0054013864702d2280c38889071479246e09f8978920f23f44718907027e246a501c2c5143a176caf788fd11ba238c69c891c93db2324466880b105e4c5c1e6843a932f23f42ee95ef074a2474474841d18951dee2ee981e858b1dec4cb86430c6a1af4945800103c2087c217832d24c21054b7983330589265e521877d303e18d400a84830bb617744cb477b8c6a00543bd8483303e1dec31a801508fd1dee736801500461dec06d85dd1273607c51b89c68ef72874521877d127239b43bd85f10efa2874321863d002a009c01180db01ba4c942ee8415088605bc9b987890a861d0439a85911c2e27b4370978307ca38823bdc77b140524e649a8939129e0fdc7294e6d9cda485c1964e6d94861df450e8015003a009c0b489970bb615cc2b787410a8606949af973f1245265e0138a1d002a05a431a86470e2228f46fe89969487290c72bc5f30bba56140ef8a1d002a009c323957f02de22cc2a6844307ba105480985d89487395c70a8027143a00540b486350c8e1c4451e8997257237f24cbca43132e289a72bca1d0bea55fc51e86350c8e1c44013801502d2087c95c8dfd26ca289a6fecdfb130928f650e8dfd1285287650e8e570a7628de31e86350442005400e821f014a1aac7324a1d8c3a1df49a28e6d1cae2874466882f146e0ff49978969131a1074aec4a378c8618d435e9345146e0054323896f147a4a74298871114864ae48f64a1d9d3a5db450e4e6dae7e28da734c8290fb255aa732d0a31eee431c12e90b09caf28dc72b973f12b5380685d90f706a6380272bc9c5080628dc2ee95ef13be570c3c189c71ca70ca4a764e498fb248a4ba497849c77190c31a84151c6b1af4bf84e21a56a4f4a70bc221044a515270ac5f32afd28f651b86430c6a1afc4f48635002a008c70a85dd303e11fc06e8a3d019658e47f8846d148538564f48015004625bc06c80c71fc528de4778a370c8618d4110821f11fe1e0c1e186bd22f128de51b95a111d1312e1fe8f0108760c04189966f11f129d61d1895a946f3c0420d83fd2d0610fc51b8325138928de1808221074628644ef9257062626f491089c094331df46254a118bb657ba228c221003a009c112842508a226b2058c0b103a126b611082251431265e4bc8d3914e91dee0d38027003a069411083f7074a384421e88272446487c4cb89ad14fe584c3f48d930d9203943899265121e1dec50849979c220fdc1d2843d104e487c0d382210f8e26dc2f5969b2bca265c389842d2471280e0d38027003a0694110822511fa28744cc8a2b146e0ff4a9b877b14060e849a54e11883610744db41a18442089421781a10e5e0e7a704c41d1c073774aef4e0186aa50e26fec93524de248a6fdc141028625a26fad07920ee45a26f8c19510d937862f9853b0c2d3776466882f058d35de269858c9aeb17ecbbe4a85802a009c112821f06e60dc4387816a93db088400e8027044a37824f3c221044a1cbc1cb492b936e4834542432d93ce0cb449589bd077227a41918df51bfa24bc0458ddc925737c44de432d93ce088c112821f1c0238247018d771faa35d47ed832d138e10946fd83f312b6102c4e2835528590cb64f38e011c063f6c7048221044a10e418e8fd9065a10b41cb892b12b659443ec88292cfa1ca44ef492b843e3f546bb8635002a088c00e8647004627b44e283a506aa24ac7f296390e2137ee0ef8dfa9c1b2704bc1923d1325382670089e71be3005401180dd1c11379e6f38df09c13088410f8fd51fae096c7ed4e0193ce380c6bb8d751c120c646fa8e01066938264f38e030772271c18e83351fb1380e00a802301b9279e4f380cb137937861ca845188a20e5a4f8cf6d03663e124f3c0bf0442005400e821f1bc25b4c6f580a12c1658e406586350c8e1c440ef89e713e20e8c38189e91cae37ee212840f24c137860658015003a37ec6f08dfd014224bc0458d371a6a3774700c425089249826eec015003a02841808ddc9bfb0edc19a4dfb9be20c9c6fac221217a087c852822125d6005400e825d1ef6529405280a12932524c83090d9093a072486a90d300ce15f48178659117937c6110821f214e42fc12c90d09bd7032c064895e9bcf088410f9713217937861108015003a087c876982f2926029487284e109f643a26eec3351ef5375e07f93869bab032c0648bce9ba317a4c294dcd824a596c3074dc784062c5a6e2d29f10f9370e00c800f01b506fe0df8d8a9b7f) (q (ReplayFast.packedGroup 6 0xab69e682ac8f8f0fdc3e34cfda79a54ba1d6d3cd075927f620589fc99cf0784b4c4c8f80ba502a4d3d07d134d312e9e6950e950b4f34a784a83a79a52da30bc5db0c2d29fe2ed8de094eb01746474a6f877637c2534c04524f12946206973c9477004c6af4a35884a28ea3c4c5db0f1128c61da8d72945f12a4c3f4a2b8bde5ae2513d3cd299d285e330975493770f744dd4a15a79a39f24ffd3cd1d010f2e9e68e8a85af0f2c16b49778c7a25da4f4c1e128d9207e216881e93cf1004ba34991885a26424b9c5f912e50d8e0ae8362939f4acc75549b7882629424d3c6932cc1269621889a493334f347924903876a240a4c6c27319cd261e9e694ee90eb0f0443a497987765da24a9c22512a525a6ba9882692bf209c163494f88561dfc96d4935a07e1832493c943124e23fc19389c6924f24d4180840d124d250e192832911dd24d61808a0313d20c944de492f87fa0c4c77940b1816244e2495c3132955249e32186351c69243e24d851c920f088410f874525d523b62948a34821b0fec20d85e925f210fc08693b491bb109c195890e91b70fdc37b482d883a6002323c87f1b41157620088a6872b5f6c191831913d10b162478cfc848314e4c244215888e10c43c241bf877653920b9c221043e05ca0d0d3f92c2505ce732874513a902c632188ec804f0c5c10a8221002a009c10f81a10162069c09f8d2f1e9e05a4815902d083609644c940b1834208540b9831707f6088410f80b1048238441628df1129e392441481be858b38442a183fb002a009c1d083bb087a394c0b48927129e209c37e92310b7a368a120cd75086205d40ca89e7124e0e8420d839481630684110822501621ca4218923907760e5a058c1a1062e085407083fb1c2209044a783bb016210f41d189de816326dcc078e1107f6087c4138829105a488c3ec922910ae24ac103920f2e8e183c0ba80e5026e14940584241842a0c5c0d08e1107f6572c0dfcee11e721c4c1fd8221087a0e84ba483a307361f940ba920d1325068610a831707f624bc21781a1058a572c0df87130482253c20e8ee11e71090669c8de514fe1f6443f8d5a837f08841128397073e0e840ba8241129e29fc09f85a1037d0b16497842f042a0c5c1fd8221044a1ca41cb83a11a5a20bc3f084411bca237210ac17301c20c5c51898a107f634c42a7920f2b82236c11082151182488c16281a7077624bc6f889991456106c2f48207241a01840be8a82858b230491188cd126a356c51581a1133225e40d5920c82e718d43238711062e0b14013801502e215745138173120e24d490798410fb228ac43f891b0bd206844cc417382e624bc4cc4923ad9a3c220b9c3fb0442087c20d85e902e610f421f89c504c209b48a790450aaa44ca2aec027002a05c4937855d124524be1108225077634f2491c9071286483c69787d9083621fc4d38d5b034229a22aed26f0776273c1d1855d20620e8c10f90a707460d6412c924b25e91576110821f228e41248c342c58c6a191c3888027002a05c407083170442087c5188a6f0e06051c823904b20ba27641d1825f209e1d1482b40e1862e24bc21c82c5130e25a4542841107aa0d24070821f12be4b6c4c689ff0aba0ea4491498dafce0c5a4afc439058a1df4625895f03423842497c439058a261c4b48a8508220c5cbf3892e930f10e41da82c492d308840708439058a0f046f8495f843e25a44af4923938a26f420889229303106cc0e48dd865223724bcc3fb105e1f84b418d8b124e04fc4cc4963844a087c9f840e19432258c0704969afba59f437e88291a8e0dda070c0e112d2253c1d489de92d303841d0831707f60884112896314fe2474ad08e11136e17b445387d724463b441029227142d257ec0e895f1245258e18b80e1074210e4162821f12c61bf41bb81373135258e21c82c51246104462597dc9247089410f837331320dc2070c317124603824afc41113fd248e21c82c507820fec10f95a11c22157453f89b70bda248c0ba8dbe9247087c21c82c507820fec11096bf2ff61bf472940e188720b1418b83b5150a104449189ff01a20382491c439058a0c5c10f855c81c32a142088015004603847ed455d883a0fec72995b3145d0c5e2ae831707fa3c3449183a912b525563938d3a8abb0c944ad43958bd236fa18bc3fd08720884112821f077637c469e898112aa106c1ca8987058a1574aeb831712f10e5611083bb1be226041128d3d12aa17b420d83fd043e257c4bc95d712d20e540ba8a14872b08841128395269610c44b1898d1b2a3a7250ac41b14ea36fa4afc5ed0442089410f85990c1a0a8c43f817524520e543ae95df07aa1bf41b989688abb08841dd8df11302089469e89550bda087c16284112c5a575c1b88373131a25e409b86fd0a821d7446088c72446487c42f8d930aba15fc102431792be088411283bb1a7a25542f6841b07fa28544c3859925760c5c4ad4a15844208941dd8d3d12aa10e4162962d131a2854460921f1b261c4c70b8e0b12c528561108439058a58b44c6895f044a0eec69e8955043e370437e97fb1429380e70183cb2ee5387614c8e1c9ca75c9421e4e2187f65c14b7d4dfd9f8242640d490529bf705d42c246178be2185a48dc5a70c19241e48d89071285246e6fd891b144d312e6258329063e23d2625c8ff0642) (ReplayFast.packedGroup 6 0x3f9c1378299015e50ac05780310f6e1ee43d992ad0f56034c117813f17c5019604090e12082019488f951109b63f9c6d492b11f1642e4048912880cb08c480a80650102438432f90410226134443c84851cb2127426f8f8b225200c441a81b7219a024c3d487a7255a4bb424584890c42419403d8387189643d485c826d29bd1346118852528bd121e2558486810302046d48f8a810344a41189041006206dc040809ba02a197c04d951109b621e4b4b8fe72276444c25794e881374054041911f177613043c5805901261e9c976931b29ce43349d0913a8103410489481b7006208c480a805901060204837807d00f6444c86684af09a22eec04d44d18cbe544426d88791fce53a489d4081a08244a40db80310462020c0ba81cd010644a413190b905d64334040825d0d1613445ab8ddf0982447a175d01500b2020c346807f1bbe444c8328bbb095e4fba131c00f225240549158fe70212542c2c99065153908c68208231001e01d4036807900ee41bc7c59113219a00c434890b904c64384a669757225237c425782eb26064c62131c03104c615e2118d1291cb208c485c88192226312c866805520821fcc7c58031095e1ff487094cd2eae53dc175ce591cc643d4175899890330154a8547fd846242e43f98f8b1cb2312c8668263208206dc018805d095e4e9a3f9c05509be5312118d041046243349e590e10fe6447ca88850f09b63f9c889912901223e2c02494c481230a6401e826f022a06dc02f8e6b012244fc3d492ad1bc61d0c87a47f3a252410411890cd279643843f987fd29423e2a3fec26f0236130456a47f3a0824f2c870803d093a137c2688f8b222609bc08d96c120fa44ea118c2310f17444c26886adab6e44da118c2311f1600f43568e9b04ba4f3a356c1b722511a461188f8b04ba00cc03a807920de444c2bccd51225112a609587f28497077489782311f16097473e824b09a2444c254857728c912a604a90e103ba44bc1188f8b04ba00cc12584d1222644a46a8906f1cfa12a4820805d1cb2396c2bc87a730ce025c7f381a71b2a36e49a4842f24c115e60ee912f04623e2c12584d1222639f4a4644a983ba44bc1188f8b04ba44a402e94148497077489782311f16097473e865f15aa045c9e88fe6846301b4a4941dd812a43841188fe70166077489b423184623e2c26181170af108c604a90e10092092c371913b05de221c894911309520254870823121ea45ac8a1423184be19e41f488ad0461092e024806d1d0d08c682081c320dd02561189113012a3e2c12591050bae1e2c89743478dd2447a167c0491d150966372913a8497092c12c911e8497092c80a823122261b9c28b913a84b3092c80a82310a1e444a125c231222602547c5807304963f9c02182590226522c88f4259812a3e2c1258fe70086018c1678231222601cc12c86ad223e1ba489787fd1d2e0b443f787b5103202b489b9143124e196c39f8691068e00aa3fed11f0dce44ea356c0951f16092c7f3804300c608c488982590a1a44ec33f938f0ff64ab4168829501ba02b43fe424b80c608c488982592aca1fbc91f84fb271e092a04ac231222600cc04a91051d0a12dc88f850f0d5a4052742c78b225e0254882803300ba08c488982590d5a4054287911f02363a14985913b1d2f0a549f691368d5b043c356478b8462444c246c6e50dd2092e755913a812b0174118911304b2092c8978095271e36ec89d8517202902563fd923f255a0254246849d1fce50ec89b424b80660174118911304b213443c58e97202a0b3c60787a90f4e4ab491f824b226e1884a1d94e31fcd3a5e11891130a1e145c88f8e85227539f626091288f1744a42608e97223d1ab616782312226096475682d1226e0a543c5912f27da1ab489d911f096e39f23c5c05d04b212f43c5923f01291ab611886ad22253ab602e87ef0fea48fc3d7938f181e44ec25b8eab8a1a447a74bc2312226143c80a82592a223f9c74b8ea18a1a44ea74bc67f29b508c61188e971f163a6e25791289d2f08c474b9105094244a274bcda91d413a3e28a913a846308c47c58e9b223e3a3c2e991049d1f3a841188f8b1d36447c270848504b23a3c74b90c121e908c60198eab223e08c47f3811510693aae019811b106908c60198ea104b254448828659291a1fbc11888f391e644da750d12f1d4212b489440958066194c3d387ef012a0c841184ea18ca6096499e4e9b9d361ba48974e9b84b250f480a806d1d363f9c021948d0fde544ca4991049d3709648a5913b09f6441426f9567226d3a5e74890411d27531c8944e918d0a01ac38f87fb283d3a3e12c91291917164c8328c8a9d1701cc743c4d301493a1608d8e7d8b664c3c53a4e7984fe3e2a73ad129093a441473c91131cea433473e8e71a1ea09d47384e7d8cee39f40229041106220cc97694111d030e1c8374e7da93a52940d381c920de529c2a990409cf3135c88f8e57219a39d612f8e71a17239b6b5791369caf4c34729c6e3227538d633b98512866225482092ed1c2329a4a08906e9be301d403c90649b2b06dc0d89041191241ba391c723068a0e626b9d1992e89357e02d81b1270a5aaa6a3c4bb27fd34f602394309a77101c18f8f0c9a631cbcba64d2d87f6209c41492230fb248340d6924c93230ed44c84a5d8eaa2972533c59914cd))) (q (ReplayFast.packedGroup 6 0x49f4056d13f01371cfc8a140659cb2396c13982792172438402894cd2eae0b941b0924e806300bc7c5805f093a43d400291052252122441f8847250a1ec46e78e51227e54b485c402f94d201c444c82cd085a44a402290f504420014882906f073206cc1a1802b015a00bc24e84e109b2447c889806900624054059805589f63f9a018c4891082210c3dc92a301ea14bc2d8402f808a5202002c0051f1600bc6d4912e805f00147c5806509ba447c017809b0dd2438401885ad219900c60328031108a226c02a90b90ca6127412f95448137015485c80051f16019426e911f0dd243840ee8e57219900c60028f8b00ca44a424e802f222619dc708803081034d5c889405580ca00147c584dd223e1ba402a402f800a3e2c2eb84d300ca44ba002c081225e026c85c80051032444a002c031010244bc04d90b92a1243d472c8053022641bc54290cd04ce44a40dd821f095e00bc80a8c891fce00143d3923f275900be04d90b9010244bc72c803100a6044c8378a85219a1a1489484af2a1243d413381bb07b644ec34381c521c248ac6ef8fe7223e00bc24341c5993e043caa88800822700c4040912f2252026c85c950921ea06ec0418e5902ea074c08991130b26419444f90cd075a01dc1318b5904f24382089c081225e044c04dc0330062020489791290cbe014ca85847f2226136c88f809b219a09746a8868520de121c80a80750495026e0188081225e44a4029950b222603cc89f81c521ea197c23f849d00660e1c83790650362093413790e127960bac04d424d8362017c9f5851e838b195c0198e5106aa09cca9940818102433412691132252071485c8797037606c41b3ce8121e90716018806522520204866824d222619dc24e866d038a0d9ca91807b21ea153cc3d906e8123020c274408181021ebc44d826b00ca127401880f3227e193caa2408180ba09ac032849d010600c404090b90b6602442679129222603cc442913e8123447c0ee8bba810302040488030810309ac032849d21ea020432690e12172122c2408fe70566369ca918dbd01bd122e33c8065093a122c0184481805e127404cce6322510206032849d21ea09fc01880991fce020486686790c9a323c85c87af2a5a1202040c02f00ca1274126911300be391c85c81c500ee01ec80a906f035e020204cc065093a134404c824d80fe0932268d0f5219a19340ebc1d72171026687a86e5227609fc83e8098838b0714870827d049a444c33b822100ca1274018866d06ce43d42688fe7005e045498244d1a22619dc032849d09a241bc894987b0a9e548a268c27d0062322404cd015021e44a4889867700ca127401881bb0132122e3d780f30903226ca42913e838b00c40298e59038a09fc13b90f5130e42e20e2c24d222619dc032849d0062014c72c9129038a43d44c390b9070e41bc0d894112606147a0e2c03103761e5c85c81c5226d093603284cf223e394c03284cf223e4e240b0c6e921c1019603283a10d3600c4921874c80cb43d412690cd02c23e2c1dd806522521204740424d82c23e2c02e80650062490c89f864f225213141264481898a06c45ab41618062072405440658062019487a8091217209dc12f8f8b27c24332048c66d06cd0196018805304fe09d41348f8b2172433469e866d090205841214055a1c2015474f9136806302448708065225e410472c912909163e2c26280312226134487a85190af242e402a951b19fa44fc866864f04d64d022bcc065225e0244870803122261464894848b1f161314820865304ee15e49a090cc8af30194897848b1f1609dc04890e10062444c26890f5208244a40db84c5070e01fc0e6938916ae44ec26786e3223d146633c8673219a44ec03f938889a30194897912909163e2c820827f09a21fe485c44d180ca44bc01891130122438489b82b50f96447c371933f227500c6820912909163e2c032912f098a017c01890f504fe506cc3b403180ca44bc33b90412252122c7c581b7098a00c404890e11cb2134485c80552a3644fc3278555116a52a4135906f219a01ec4c344d1836e1e5a245d129091642e428c911300ca44bc33b84d10ca6024487090410af243d4348884511361a9412f90cd261a44ec37185d3223d1a46032912f0cee0124a0894a520dd15e613a88ac8a3344a424590b920820194897804909a2134c2bc90f504ea0d4c63b874d0e1a14622bcc0730776029a268c04900ca44bc24e84ad222601cc052448b81220a6673690e084b34c6c866409181224054032912f045f1ba488f86e51d1d0246032912f045e02447c584dd068d0246117849d012242e4032912f04e2410401e8c0f0f5244dc95686650f260a5493a8258845f024485c8065225e08bc7c58059226e50ec7f38e470dd21b94258911f22761434889422f8092518489b4091a082024401b8230812319b402a8e5901223e2c11780711b5e29cc889869322764ac424e8ed504633f9c0ebc1d7226d08be0488f8b00ca44bc8668dbb10022114a5e9113145e447c26e92b0812319b402a8065225e41040878081036a06a487a906f070e43346dd88010f5e60e4c194081a562020488984cf068d0206958849d04fa556c3d392ed00b2505a032d0410462405404090e100ca444c04890cd012a044e40c90b88123175c7c5810f00b2542c40c804f2172) (q (ReplayFast.packedGroup 6 0x15689b805d1fce001488280311f1600d444d87af00ee444ca4a805480bb001488280311f16226c3d78077222613eca0c805d223d01de002910500623e2c0178e13225d01a6709911280cb623c80a85171ca5017e0029105005e44bc3289357009b1a94026911280bb143c80a40558a1e43846079014809b00bc89786731d4100c68948031005e44bc02691130cee00148828c8b10d250cc8204031a25200c4866802f225e015485c827521ea4f84820804d222619dc0029105106220cc9769411218241ba02ac0312b224332026c04d21c244a402a80312902433202ac02f225e00148828043008a011c7f390412172154c70e404d8062433446885770d3258540388221000a4414017912f0ca23a5412b8589202a152c894804d208220c441d879b00aa011c85c92e121ea0e1c8378061117901560388221286200ac0ca83432c4501360228869005604cc2c84031805e44bc01890b9009a099414c404d806242e489b96af21c201348898055287a405202ad137005e44bc01890b92d5e08bc870404d806242e489b96af21c200bc246912e807f058488f4031805e44bc12f803f112e00c201fc005220a0104017912f04be4ab4479879280630014a439104805f00c47c58055208200fc0e480a9005e433402690b9012a43840188f8b00aa410401f81c9000a4414270911f226e13ec0a48fe6807f0154820804d217200fc0188f8b005e4334002910521ea096c894805d09b2444c1f48e9120dd01760178055208200c47c588690735015601790cd009a42e401f8005220a071487a825b1d25013689480311f16013402e90412a120154534859280bb026c01f8005220a017487a913f0caa49ec2bb805e80bb00c47c5804d222600fc01790cd000a441422b805c80bf00c47c5802f219a0134889803f000a441402a9041013601769d9913e80ab43d401790cd00623e2c02691130d0a558450b8411007e00148828e5b2a5a44fc2a8987b20de372ca258ec8809b198434596ba807f001488291290942444c24e86ac8063044401790cd000a441401a8031007e20043d78098806300c485c8005220a127425291130d16022201fc02f219a00148828035007e013441d403f805e433402e8267000a441401f805f202a00c485c91291b9e44fca96904106de188443b913721c20ad49f6403f807e444c01890b9005e433400291050a1e145c88f913b14ea0154870403f805e43340029105006a00fc423804d8f62026201fc02f04b100c601790cd04ce01740029105006a00c40839041007e1ea43d392ad25da0b44a828295009a447c032850f2636444a032d13f0cba0a5491f802f00be49d489b405fa19a44ec4df94fa809b0014882802f219a0254870803509f63f9c89b804b27da18a489d94f5202900fe01790cd000a44140188035013100c600280ad220900be0029105005e41040188f8b009a42e401f90e12796405402c805f21ea02b4083405f809a42e403280311f1600bc820838704961d0c8378837225244fc09587cd029500fe02690b9007e01a40188f8b000a44140179041021e09bc80a850f2226129402f810705ee077487a404d807e00c47c58e590126438408a810f1fce405402680771505024e01f80311f164f2c915901502123f9a01fc06900ca00c47c58005220a00bc820803f0d1a025c9e5901500b2024c3d487ad250a4ab4951824b21ea029c85c8089093a135489491130aa660d4a73906f2d6244ea053c27312fd024e00280932209025e03280311f160014882802f208200fc04b901500b2029c41d87b10127024c056c4bb2251029e870806500623e2c017824b21ea075413c8a8e812f01a403280311f160014882802f208200fc2879113094a017c04987a9250a22740564069a23e00c404b806921ea3e2c05390e104f200bc03281d5151d029e0179041000a44140188f8b223e12dc04b806921ea263485c8055a456015204bd11f1f16046c5dd93cb21c101a60188f8b070e41bc02d8005220a12dc032802f208200fc04987a9250a22740ee406580623e2c0179041036a06a41b34031800a441434680651fce00c427d911e806313840184065800a441472c8a27217219640388899085a00bc8208043014e01949e5907d05e2228ca4c94810142444c24e8187225241bc0348096814f1384a294065a02a010c038802f223e0194089911309b2029c1dd81ce822741bc0308005220a396451390b90cb200bc8208485093e44a404bd065117901960218005220a396451390b90cb201c40179041070e43d4aaf9113093e44a46ec94c7106609b497690e127864c3489d402f805e15dc0328f8b28ce44a4534906480cb044c88f8005220a019485c84fb04610196032906f0226447c04b8111838a43d204bc005220a12dc01a826301590196089911f0d1a08840029105025e0e1c03d939121ea0b3403291290376025c80a8c8900a9025e0029105096e00d402c811109f6025c7f387a700961ed49fb802a822700bc3468005220a09347c5811309aa44a4889906500be0e1c9c890f500ca351c0564263b11a09ccc1e424d805e15dc2709467225221a4832424b800a44143a191291b9e44fa0eec743227d00be01781c58e8a450a017c02f02271a34018d45d226d00be0178f8b21ea396424e8031222601fc2c49129075a019485c8005220a) (ReplayFast.packedGroup 6 0x2f845be814119f50bde35886b284671a248cc94ae80770d643828232802b005401d42f5802a3592178c01519110bbe00a8d0085db00542b342eb802a362200bc015002d0b9600a8dd68533005463c4293802a358213ec0151aad09c600a8a5484df00543b8426d802a59da132c015136d098e00a8a0c82bf00540af4259802a278a12bc0150e0d093600a89ca849700544e44241802a26c211fc015134908c600a86b4845f00544d04225802a2642111c0150db9088600a86d4843f00544b94215802a259a0eec01512b1075e00a89e8839300544a041c5802a248207fc01501fd067e00a890282e700544734161802a1c920a5c015103d052600a87fe822b00540cf410f802a1c62058c015107900ae00a864a804f00ac00ac027002a02c44838015004e04540878de6822b385c00a8221004e087c78887390161043e00a8927021e0a54501410f9286043a089c1f503ee0f54088c5bd041d043e0138a090606249a070c555007a12a206cc7f10401024e2999844804f005411280d9021e271c47781151c56024c070811113b210644e0832d19ce009a049c015021e271c47781151c56044420b80930659044608789c702260444a55411b8a5a612208ac31d124d03664c9801501b2271c5018295124e38ac46e8e0d11dd036620d80d882270a5449394aa81b30ff400a821f303a26f44938e3b214a10fc4ad80d91051043e00a8a03021e38ec05f950312b504461ca88ee821f0054111821f27c6280a083d643020e465412e8fc2820f09dc12f8f9881b348a43ec926d1b16279ca2689bd026e271437e8962815b510c0fa40a7a262097c867409b880e567c96c4099a28a366c8a8826b22ed025e2f38080812b1084120409383be10549304065a43e488c2f780650409020629c984480ef5694aef402388224eba00ec1752e31005600a802300ee024c00a80772e7e0c5a00ac0b10102008c00e85dd1272008c00a8332803b10540ef87850ea608549304015810210540ef80b100460c0400a87850ea610d49304015802a0074228877d243202840b994f313bd024eb9f896e81030cd4011c081081a0054011840f01b2112c03b8deb1fd1020621286430c6a1af47278e4d24c101de03b808111fe1114224844d11de024c72f92608127088400a801d1d660f2c12e89971ad9020603b83a10602020420c841d083623e448e88e9270e4e7c30182ef07161fda040c3fd2b9901de477807711fe0ff4180821f066a020420a8411062e23f41d18e492771020603b80810666024c21688e124c1024e03b8333010223fc19a8093085a38bc93040938442089410f83a304b623f41b98e1724a21cd475940818442087c70f8e2304b638b203bc0770896111c04088fd11de024c19588f9012a1dfc48e40958c8618f4110821f0ec61b84368809524c23b9c753825b1cfd02564ff8ee904b63aa2049c6430c6a1afc47a82291c9a28549304081888e112c321863504420054111801d0046020435f8e4d140a28547728ea504b623ba040c4470896190c31e801504460074011832b11f21dfc48e86e10da202047738ee91409020647c88ef044a087c1b886430c7a1d8c36886e10102096c1338f9314d226b2040c221002a088c00e80231d4e3aa4502407780ee102c212845280ef23bc47e8221043e01dc8c4916304be097411491b11f4a23d41769831065646d43ba88f90da2247203bc221002a007410f96c7014255b42078e0111c501a6911921f1dba0196ae78d9280bf06cc0d78f8480771c1c01d405d8e5e4e32026c56908f2361a023c5430bf2125cc30403b8bbe1c649184035846a2882018c391071a0fca017c061015e1e3a002c005220a00bc8978031097244a2018c005220a011c8708031223e13ec89b94951fcd00c601d8f8b006a0014882802f225e194401887a70f5e4bb444d8e07009900c601d8f8b006a00c4017912f000a441402e850f091e1244894901500b238e4a8f9041034e06c4a2c906e80bb0014882803b1f1600d40178069225d0156b52820e808f00bc89786e5227600bc002803b006213ac01fc50d09cd00ee01f90e1006200bc897803b0cee444c26b8346807700fc8708035000a4414017912f0ca200ec37286e92276447c2868081000a4414017912f0ca2225c94284730a9e225497680350062135c89491130b2a3764a08913f208241bc0e1871f025e4aa485c403b800a441401d8fe70082075a01fd1372d5e42e401f913b261a4334017912f0cf200148828041006a501489f8595225100fe017912f000a441401a80310dc6447c26b91291c6a444a01ac031005e44bc0029137006a44ec01f8f8b0dca39d4870403f808e4334017912f1cb2396c13e827f04ee438487a803f2171011e017912f04d6097c1328f8b21725abc8704035805e44bc02390e1006a4334135825f1f165abc85c4035808e4384017912f1cb2396c01a803f261a42e413b8f8a808f00bc8978e591cb609f4132827104f63e2c86690b921ea011c3c382f4806b00bc89790f51ce239e2018c0311f1600d472d8e59005e44bc13e90e104fe43d413590cd04ee42e489b803f8cce0ad474f823f0022003c1b2835f28524a9c31b8293070500d60029105005e44bc3288077222600d4352805f0a3200fa01ac0772226001488280311f1600d4017912f11361ebc02a8065223d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ac1178a49090225c42418487147e166c2d945bb88c2117c2f588048903120c117862b1492121c51f859b08b6118438284810b62218a240c22f0c5629242dd8a530bd6120c2438a3f0b36118422e84810b0a267c0ba85f722f516ee3828483045e18ac5248487147e166c22d84610b76267c9cf93870c7a27ac203855b10be231c3af47058bba120c315813702863a0c50f45bb890608bc31585191491120e241862b0b76294c5088a448907120c382471982f6174a333c46108ba199a382c5bb14ee56ac4bd926903b208bc53593450a4a1c1c2f689a90a2a36da314c781117d16ee2dd862b0e0a29144b8862b0c52267c2f981db045e18ac52485eb0d8614943834629a8a214942fb862b085e083c9ee863d0c5227aa382c7832b8616ec241897a8dcb08bc2f585ef130609f44d745bb845e16ec37285e30bd6561c53546e58dca16ec38283c3090626a4211878303b2118422f87910f92234c465974f0ed11b962dd85f7045e4d14ac3852514d624242f586e48e0b16ec0ec822f090e120c5358a57128a19dc2f58705135260fc0ba85d28e0b17ac24fc423093e35622ddc1d9045e18ac52485eb08be11842dd87e121b62402374c5eb0ba5009627f80250ab5165622d845f019213fa117c62b0dd224042ca86e90c561c144cf8901045e25c2382c7050c56121c3748a3f03b617bc294870788b6118422f95828e0b18ac3748a530dd2192e3158487147e57bc2ee864b12e11ba62f886e90f065ab2374c45b090e1ba43c1912b220e57e41d7847d226201242628f8c8dd31ba4243864d12e91ba629293448dcb116c230845f03b203242c146e3898a357a314c45b08be572496c422f8c564a2c50585dd0c52589436e83f513d6287cab784432ac603540a98115045d1b7620186288ba7118422e85d28dab4e1c28b95968d7f17c49c646b58b0a06ac21e46b38af21ab62bf8d928d331cbc21a46918002176233bc6770b52168c5354677928a166c4a34673882a485c06a844301ae0baa336c45b08c2577c38192fc8ccf0fa4a9546618bde201232ac47d08f6003cbff462788b6117c3134651890e14a429889048c9f0534125462b890e116c22f83fd0ebe18ac464885509fa14a4482464d88b6117c485464b88b6117c294890a8c873bfc46944878a76121a313c3fd0c4d18f62ee8415242e18d617884428b5b0cf4a9f4487890e16542d684868c570ff4314c45b08be14c4313d5c90ebd16b63bd93d5131e54642d64621867a0ecc7024487890e23ac2fb86210d862422310c48711d6514447285ad27aa247c20e862111be38841d488f08c43121c475945111ca07649ea891f0b5a4ca42df848d0bd624442478a408baf16fc2f045ad8d8a16b22e9c3e910c616122dad2d90a07232442a85028b5b16b448045b388b611840a087db1b1d16c642e855a8b5b14ec9a28487133e14eca2889710b2b116c22f85311215160ea8684fe8a3317b40ed846108be16743c885188af3076c230845f0b761fb41024487890e347a245c48b01ca081c6f987eb0e26235c943853b09a7123c9eb8f30893f1f9c3cf8480890f1e0c243877d093e17bc2f68a810ef6263c2478a530836134c53b8e2107522782269ca810e5e296224fc783090e1df424f84d30ef625c2269c1db08c2117c20488050f221f5c41388c10fca362cb7a8de50eba04dc37e84d30ace05ec0d59683148a59d452445679dba081420d8a5289a704dc2698edd145228e2269c45b08ba06b40d490fd2216134c7c2451990c6120227dc72726ed12a62bf919c890f121c29d981f0c3a16fc2e085dd0ace17bc2f684a90a3214ec3c084fb14911466204845b123e14c428c456783b6116c230845f100a213c46095c111ca14c427e4487890e347a28cc0c91e59136e315862711a61c6c6c94487890e076c26d877d0a32607c2aec5bf0aa31cbc9bb44fb9e621dbc9bb44dbb03e17742f9853b0d86076c230845f0bda20143eb88c125ea136c3be8a77131e15546c544db88be076c23085ed0f221f94469841b2ea1121e243853b09b613ec9a28a4889f7123c22e910a89b7117426d84fa8a3f076c230845f0bde35fc3c880e50fca1fa228cca810bde123227dc1db08c2117c895877d150217bcc0d44db891e442a268c48f130512a64b88781131d127e0ed848d88c2117cc0d448b891e35fa243c4870bda076c230845f1432254421185bb0f921fb446b96130d9214ec6a693aa890f17b40ed846108ba117c41187c90f3e232c2c2858302ea1c4c1dd81d3090e1d3437e875889130eec0e94487813e116c22e84df293246da240c46108ba05ec2c244798bfa56ea0e0c08b074e070222bc40b2629114619e83b50cd60524a7f40dd85560372224cd29180e49bc683444592c24a042ae4015808e177c0ef848f002910d602385f90bbe077c2a1858d26ee005624c8001266a13cc27a801487d3117c230879087b7102433d43cb8b4e577cb8b88cb0b6a215c48d43ad8bee093410743958bce17a462a43919b1e169c4ee436f87f220b21b3cdc719fd09761b38fa104ba45721b3c25b04ce3e3a1b2d14904e646020b4c02702d205bc06a97a086c30144bab435f882a07ea1aac28905fd0d1e1ef9262865b0ff419294ec863b179c1fe867a862f20bcb3e406b80d63662181c303062e2ccc0a38b8c862f04fc0a18bf48607) (q (ReplayFast.packedGroup 6 0x127c53d894f149d127e24f8a490efe1614b8089ae893f253c230845f0c4e127c4cf46278e4e3c24364894f280224045058539062a29922a3c02508b611743288a7b0c4e14942948a5f09f6123c2e785471c5246dc8e9866505d9194629686268ba712045408025150e1614b3589b88b77063c0ac8d4e89a34b641828ece893f076c2f493a882a715240cc815329050b76472849f12e200944c482dd0bce12044c1845b08c2117422f93a90c1a0f3c0ed887d11063ef46a48957243e213436487131b4a2494bda897509a2382c4b244d19306076c4ab85fd09a204149e9449f804a262416e85e70dd2255c2408983093e0e842d989250ca216b44b545b38bfa491216ec98f05ba255c01289890b0b17a437442dd804a2624296858512e210dc24089830bf600944c4861110fa2224407882f270e0394082896505ba1b24b4245858902260ca98939f0902260c012898908ba239429c92910db6162c88544818b0a16cc4ab971d090116ce2c28025131217940ed85b3131e16ec6be45b38b0a16cc4b8842b03b600944c485e50902174c0ba83b70cce1c4c1cc83d70efe55b22e9c585004a26242f285d28b6716144728585004a1c7c4c44585890216cc35a85850bca1d0c296845b08be1824b1a887f0e4a23da3a1c5e508b6117c38f852f0c1258d443f89eb0e4b214420a962709fd1c7e2f2846108be0ff49d483cf0ded161635a80251232293c2c289fb01961c622c2c025253a29c4012866d0b091c6622d845f0a063a7235ac5b3004a116c22f984f017e1ad448c87190a6213fa38cc0251b6629c422d846110a6217c2ac86fd0e0628a451946b58b66613c05f845b08be179429684ff10a221fc30445b382b2056c01286b50b6629c2383c41503e916d622d845f0b691c1622d845f0b6a2652241c24109051b9621980ff041512062408925004a252c2f2846108ba1b9438997b30f3e2204012860d12951b96012894b0bca116c230845d0dca2514336893708260ed4382817514ce218c42e855b0ab204dc37e95d48e0b0cf4012894b073210bc37489288dcb00944a585e51b7a24dc372893b093e0e8c49646e988c2117c0ed93a88dcb00944a58dbd126e100c2f2846108be1094372892903b658ca372c40f05e9127e1fe849e8903120435ac5e50cef118422f8e41275119461fb83a5093f118422f8935079e4ea2240c481004a2624538849f150e19444d981db0bda1c62328c0250c0610dc149841513f636f45198519149e192e1d28d3a8c57043c9ec45b18f0a0ae224fc5eb004a16c424f89b28b63009448c8601004a14645278f4b13f6105421782928a33103c21482928903009424085190b6224622d9c66d146516c6012845b08c2390410185bb1466216c0a1855a8b0b080c5194519890239042dd887d1ae1120e214811122e5120628c84811372009454385e508c2117433685b31ae228e4389887d10c216140ba842f076a53fa240c02508c2117424189b30bca19b46b884811335120e2418d410e2619b42d885b388c21174bd992831ae1120e3bf866d08b61184241855b10ba21fc6b885b1804a13262638a32890719b4012846108ba117c2418a1f14660ff42f2860d275221f444483cf10c220bc35a4483898e1794241860c898f0094243c2031231120e230845d090321f44308585045f05d45184025845e131c26486510902120c243898f0bba55c48b980bf026e116c230845f0049121e240822f0e0a117430e901b221508be26384c90e0a120c243822f0b36298c45f8974845f131c2648705045e2a0445f8982898f132424084830a9e08bc24385b314b62a0421584c70cee58acb0e8a2d081a541c4fa44c78b6613241178a810c56120c22d84610b62131a315c481090608bc0a08147128e58ac51644c78b6608bc2438a5b0ca2116c22e884b098e1a8c4e945b3899216cc2f6864b0dca1ba4315817b12a118ae24084c90b66192c2f686e9084a05d40ec8705076e55b41eb862b07311ba60ec85d28dcb17b40ec84810c561dda325c483090e166c50c8a628b6713243828481090e16cc53189a324d262cc6db45b38906166c32584c909025684b5084830b662542325c4c9090226e42cac5f52eb91326240848308b611842ca86e503b216ec42d84c90c96166c374855b0ab205d409b81470dfa60fc514899a8c9712042418487134660fc0ba86e90b3a568449f44c98b2a17ac24186e503b20fa43f285bb0fae1c14240848708463564264893f2e8657f451144c98dca108c2ca85eb090607641f487e51ab216ec42d884903ce1944240845b08c211742cd84c90dd2199c2ad808302ea1c4c09b864b0786072a372c5950bd61204241848708b6118437281db0e0e213c429886110be1c7c2ee827d22e6268c09b859b0ab51c7e2408483090e118422e897512ae166c6fd983e8e0f194422d845f09f91b962ca85eb0e0d1656240822f0b2a260c372822f090209f44d781db2ae202fc328845b08c2117c2c145958b2a0764383c6510e0d1656117840909061c1432884810bde26bc4fe8911145a03240a3957d0b291c163c184808c9712042418925028e1b0449b462b8e26199a240c62b090224ec32595a1133d192e315864b14a6076c1178a490bd6120449d8483090e28fc2cd846108be1e4433686e90cce234c50f81750e26382c2318a0a8903) (ReplayFast.packedGroup 6 0x10544fd85b5019624620b9c137004a001c0b98a4f012229c44c48167091a28cc209815903f6252c2de826f123105ce00380251312059c0488a710852613c93f85bd246659fc09b8025000e26242468a3301f609620b3c025000e0244538898905ba059c09b81f30cce293c0b98a7b0b3a252c924848d146505ce21485fd0ba654c20b3c007004a262405f809114e2059c2df85bd0b6a27ec06b80d5123205cc527826f12960904088820d07be04d40c0426f804a001c0488a71040628cc3138e0282e70094003898901aa035c16e826f090629ec2ce894a82cf001c012898908b6117c2218e83082a28cc4fd87030a063702048c025000e26242ef809122e6293c33381f680f307c40b283e505e205cc03c8478812300940038989012207c40b389b3085e0bd20b3c007004a0f3c54385ff004a001c4c481671466056c4a587292eba293c21a87c714f50f3e00380250bde108c2bc817513120b7423b8a7b002b00549ef4091804a001c4c485df012249fc52742e5804a1b745194091804a001c4c4816502aa024420e841b08322a1c4d982e51425024601280071312059c519815b1296377474e4007800e131c4c185e507ba255c1f48539079e183c43e88831112487c3e187a1105e02444c79271277e2592048c00701222594269c105270d024600382dd0b3e25d429c83150122038c3bf8efb12e1024636486f10d364e1c07285150a2e024409244c7800e0f744ab83e90a720f3ca8b8da5031e25944b884193092263c249c727124621aa1f4c00711c90f762f481db07d217a432343cf800e249400382dd0b4e25ec2d089830a8616ac2a88974841f596473d40b7886a0054b299804800f0b74003820f016e0f3c1ee85a70b4229dc4a78a6a87bb25444a2894f0b32251a1e7c0b7079e194449d43cf8b4e0f7205bc0b7081e0f3c2d082930d322a021e7c40f12a20a4e3bf959c816f118422f8493098e254449d8603086e02dc1498947082a1794498981d079e606a263cdbd0b5616842638603086e0a4c20a80b7149228b432589f4816f180c05b87270a86133e36a858c898f298c05b8a80892736f4230845f092626e44a88a531472076c2f4841b100a257a249cdbd0926118422f84cf03b617a440283e9104e1f94263893b128e48342bf87290009133e49485a1135d131e2d08a49145a0e94beb44938e4e10d2107c007041e131c37e849308b6117c94e8db32c7202fc28192f51b8227aa263c4931b6607e4a3a83f50ca262f4524449394ee437c1eec6511489083e16e80070a9e194410783dd0926131c5298a391b4a100c6e889b88927153c0ac90332a460f041bb43dd85ba001c2a78651041e116c230845f0926133c209960b0b7602fc26984db09fe38c41ee880489ff013c99644db88b6117c427852d09fd134e22d846108be247c4dc852f03b617a42c144cf898e294c1e18dee898f425c86f8a1f133e127e2018dd089271bf422d846108be04dc0ac80f30abe38c442d885f100a231c2f495df1336425c51c448d88b61184381845dabbe4bec2af43dd8bd2253c4cf420f841e437c540859914ed001e16e80070bce117424983dd03f20fd4c2943dd8bce123429783dc892716842cc89451b7a26d449b447788c2117c0ed958d08ed123622d846108be13f442a88c9102a1d7a22ec48d149224442f3845b08c2117422f852f12c221f443f880510a238dc71884931c7a13fc4a384cf017e36cc3c6984e891b10e42f38763091a00943c28e5c8927116c718845d1c6e16ac52d84cf0a5e38f223bc4230d650f7648885991211083e52485991489002e1fe841d0bce1bda003c3dd0bce118422f800703f24a74b1c947507aa0fd405f86fd2cc61d74460880503b61c12003c3dd05ba001cb35800a830302cc0e695590086009a005c5a50bce002c0ac833f2c1602fc0c083bd039e07540ba81930086009c06a820f084615e2107c45b11d626542979738830349242de85bf067e083c0c089a2841f179c3b1846108be076c211879111a61f943b487130b2205d42b34181ac1602fc0ac87050782035405dc2ef03a9002e2f3800b08c2117c51189a32bbe076cae9400b8bce002c43e88c10c1e577c292899b091e147a005c46108ba117c107400787ba179c230845f0176001c5228da51352076c402887d0a4e183a003c1a70aee179c0058007083a59ac4d4857908ee22e43e9818281770f740d3857705ba16bc43387cf115e295c0d385770bce002c00380bb148a11dc4d48181031e37b4246447788c2117c0ed879109b502ee2f3846108be369405d43dd8bce0b74230845f093e16ac2d3869914ae59ac05dc9a903b6108c402887d0bce118422f860f0a4a02ec3c888d30ed21dac38986c909a502ee22e80ba841f201405dc48f1c6d02de2fe8dbd0a86177c0ef80bb2462110c2b781f70e160f541ee84770df2083c05b8114817717f42a1815502ca0f9405d8115004e124c23c43e58bfa150c2ef81df041a48cc63d811507ca503224fc8df0bce009422d846108ba117c297896110fa20147188e371c7a133c29e42dd893e131c16e466d8806614a263c5e70ced120637e8a2885bb0b7424084c68ccf02fc38c44c7804a29ec01284c7146619b434c8a708c4f00941d292451295174e178820e8b0b558c0e24547886e1cc4b91449f85ba120401285d30a8e))) (q (ReplayFast.packedGroup 6 0x2f648cb8c04823f049c169811e8527040414983dd1a2e16c41f48eef19d50fa65cb82031a060e941fe8c5708360c44ae643dd85260f7477783e8890317a404044779b7a33d21f4c2930202603c23b83e902020a4c1ee8477301e34645c384230f0a397c7308539010227cc3078ffb0a4232e4072887d10fe1c4c36492230fb248a476e817519064994928808b04a233d47c68de52bbe02845f7837d1a2111dec078c4518b20ff420e86f687bb04041ee85e9021a0fa620d811887bb04046228c2f055b0ff4baf411987fa1bda086ca0f19b9042e3f1810d021604644e6429382020a4c1568381084e315c1018d03080634ac1ee8289065611da1eecb970406340c66382b91d7a0c84601840f192a4d8c1d38229214a113485342ad820233ac1568d2b02020e063bf82b8855b5b5462b4293852657dc1ee85e902020a4c1568b990a7202046aa8b66855b040414983dd084e0fa40ef838105120cac1568dc512c10e06080829307ba0fa420781df0bd20ab421183810a7202044f98ffb0a42121c63180e50e261b24226808b1f1a5344037807124c90fa61f484798772367222ac5391aa90fa62f4810101025cfc5e543dd82020a4c1ee83e9175611e4195845488f3308419084c687d33af4610877f2b150f76c078c5907ba0fa2149c10108f20a4c2f4848103be103c28185390a3e183c43f922930a61d6420186fd19a648741d8833d27ea4eba281ca0f0201120628185e9141e2f6429c84090c1e21fc3ec9229249a3794a2681370902334a149c5791756103c1494455881e1152263c77f098d15e62af85e32eb915c6215877f234d159e19e8d908abf14e41ed4479b01e0be427f896110fa488c90f8f351dba364c0ba871330a61b042018cd285f330bc04a8c5885830ec423c42ad8bd2109c2078b990a7202043078cc911060a2419587c3192e0c9c0458125024e039405f928d24be0b0417c83450559147e2f48a0f0102328a281ca0f16e913fe5078cec898f14e41f48c210bc6101cb07858687bb0cac4b0887f24521d7c20183dd1875121e2f385391ff6183c389887d24463b740ba94d7195e100cc2143818bce14e4307838110f90fa60408c20875b1dfcb8042af8d82602451a41358bba55bc221804b016710bc1d680b327b90446ab192492c1605642df80d5048204441ef8135049505161e0948882030abc5868101125e2bda080ceef055e2c340a28ac702022acc94584868203040459185e71642051456385dd07d22ba420a92170886035c06a842f002d0fa61578b0d083a6072157c145158e0abc13e8ab307d2051456382af08521034263961d1539131e0a28ac7055e040413e8ab30812178c3af88cb0fbe363cac38b1a855f0abc590448d881a4ebc1d88161046e4d72175d7b911950abe08085e716460514b508ac6854f1074189921b1c1504060808b21054e2acc15782d9028a2b1c13e8b0d273e4e1c31e8ae9063e0cc43be90e2855f0514563810116420a9c559827d161a1774591841d055e2ba420a92170886035c06a82eb12562bda157c145158e040459082a7156609f45868b23083a4e5c2468826854f0a9c58697e715d20abc5918145158e4bbc243c8a915ee20a448942af883a5f9c5748145158e22a446988291c161dacb3e8af70d920c042199294854f04045908145158e17dc9458af71152234c7058b230f025802080c4c7028a2b1c27f8b23086e1d4c24381e1270e103c08080fb30a63684201840710fe2c0c57492292ac609645028759309e0aac37e82a7055e3f3227fc145158e4a2c57b811b8842046a26dd22d0ae21bb2246d21f1c164a2c57b4145891a17a40a2448d891a05160a28b208993106c495414594320512246c4c7091a1dfc0a244c7a7162c32246d6490289121e55983cf8812614a16cc77d2511091e18292c6828b051457b8b232c2e234c91482472eda2c0a123cb23028a2bdc36895352c2e234c91488d9105e244c586817511aa204c1e784230ebe0f1c16c82471449120eb0b95eb11a511e6205833d1b220b72230c6972c190f3e0a28af7061e2b620a2c145079e2ba418d8ad8879f2c8c0a2830108c22c0c20183cf0512109c23bd29f26cd11861f283cf879e2c321c0c3b92ea505165918461028a2c0c5868423070105160a2846108ee2c84ac487831606562c5748ad9047a5e7223bc4611606100c59185ef30a50516003846116060b345918423121a2acc2008477161a10fc413882924461f6476e87e9241e5fdc09d8145005d11de5598b2305be0fa2230cb2308c22c34b3e8827085a0cf41da952688c30f94574845f880e1d7c91482dc88b73b046d043e9afce2ba21f2c32b07bb0efc8dd43cf864a2b62172c3d52a4d0b763f288d31b263b74137c71302ea1b02012c3fd062648ba003c025000e14b4326420d8e1e28a20f9c5432f2d05ce2069820804b009448c802504060b920b3c6fd1b550246989824c800f0094003898905ba118422f809114e2059c4d981db02e629ec2cd859d0bda297c4a588051182577c51983bb067a104c0ac960b039e07543b3818701aa0bba0b9c025000e02445388167136607cc54381731182577c26441f3804a001c0488a7102ce26cc4a78a4f08360ff40f98a332bbe233441795d913b507ce0128007090d05ce0ed846108be19820b3c025000e26240b3817303ea) (q (ReplayFast.packedGroup 6 0x7ba0c5c74b30761d4201ac503006a062c1c08427002e04041e1878314a257cc06f82f90c623fe21c0c035002e062c0808a1907020404ad58bd9180a5b545d543818bee09f42148bd90f065874ac39619081a2ff45f284ff1795062e00b803503160b64080838102024a2c3b343818cce486467a84030bba3b14c0f864d1a1507762ee8341082a02c422180190c9d062e0ee818b0b0e04020eec03503161df42fa83810201062e33b81dd006a005c37c921902021ba42ee835f017e131c41587c3031619cc23b418b8bba0d7c05f80b12652062c29296fd28f51ba666e8cf51a321b44bd141dd9b0a00d60ee843900690776080803503ba1ba43398c5683bb00d41fe81010dd20774c07875d0ded077677781dc8dd34a2c0ee45c78dca171c0a6947e83bb00d408081dd0dd2494a0eec1dd0df30cc4b8f41dd806a04042c38035002e07742818f1717b1077621b81dd06831054b98410da6b6224201ac10d068200d2376c32b314d0d0600b81010682080c15c8d030efe34ac3768cc71d7a300c6d9840f1a4a1c0c64a9363045242dcb2090b28ddb0f0c213840d06564f9c4c58c5705be300a33ec6f90e150d0694580170682040400b82550a724a2cafb980f0c1e21fc3ec90db0dd90d06080853904aa0f0c6d990df301e0404307887f110648a43e1834125b23304aef8cae86830564b0580bf024e020c0ea42558786109c206832b14a24f9c4c5877f301e157c5d58455180900d60808d170a5e043400b973f17de077c9458c450bd2610c6d0808116a6100c43f88831972039467a92290f420a241e081590eb21bbc07e94890dfa1b246f4964507be0fac1a0803505fa0bfc15a8255052219f2228c41103c20cf40c6842f2cce5384131845085630a9415883f289ff1c0ca6142f9819603245e5410d802e04040868101002e1dbc1e185310ee213fc17c85ef2daa33ac307985310fa100c9118cd31dba05d43ba973f17b11dd60ac81ce85f30be462b44ff9a5613fc62c4771a1be1dfc15c973f17b2283c5d5476fae3a005a1eec15701ae613a086cd17021a0f749f28c448eab1e0cac546738836494a28fc755259d005e00b86730526147c16c81010ecf494c3aec41d08363162339d28b0a3d00be2ee8672800f001c0174743800e29e2392c0072dad0036003800c8e3f001c3cc4719800e21ba385c00710e11c1600388388c5b001c31646f9800e1e52378c28b0499147e00b81010a3e0a4a374c41b083230ba359c4150269147e2f983fd0652147cae584c68a3f1df41c0c32907fa569ca5586c9082e1de200bc017170e0a4c08095ab0a3d005e00b83810d651b6e213840d05124f1c6ce43818a060a4c080838117561bb437486db18091bb60808bcb0c62037cc5846e9adaa2f64213832b05124a7c460875f08060f945f246db87022eac934878125121b245ec80ed0d690e066db80e50db630141c086dd8da21ad236dcdb701ca49a43c086c90d6a4a245ec46b58a620c5491786ef078e0f1491b452b811a14aa359c0170cef0404333d73f17dd194690989aa802f005cad582928c9706c483845d38f065a1a23bcc592b4630ba00bc2930202005c2e984770ef60b6468c8531188a342c046864b0cc202342f784230a62233c6b386510d92039420190a91b0233d2325cd0b1a2211b487d92b308fa01247dc4477820214ec32584770cc30c9c6414477820214ec6858651080611da328cec50c9b1a8c641464b9a1634442d4846d21fa189ea94878d22a9174e622810119ba5b5450c8d188b7703b409187bf0f82488c428959328e5005e945801685a7104c09a4017852609f466e810104fa005cb128cb8802f09f42ee841506be110c05f80d501ae005cad184371a310a4e08082d305262e5c68b82031a060e9478245af882a0bd21bcc41930390a4e169829302020de45c3832929e62e641568b7525de3d2c5b344c79df659f46764379820214e41bc81010526131c77783fd06521d7ca7988cd105e11041d48c96898f04042638587865253cca55841919d9131e08083fd0652161a1bcc101098e0b4c14985af0a720de465c85b581024b642db88c910aa57ea1bcd2ef2cd20de43368cf486f34bbc68c966901fa14e4109810508660784307887f24520a2420a98530eb20f1437e85210d920bfc03d925104b20fac9e683788b5f0b4c2d78cf5052604041ee8cdd08060c5429c85878b0e48ba2d7c29302020b4c1ee8cdd062a14e42638dbd2fbe29942c3c6c90b071ca4784457989ea4c7228fd73f166d131e149928b02020b4c2638503ae7e0402263cbef055a2f62243c5e70abd0f7668c809519b90e069458bd885a70404169838105a634ac1ee82d3052610a40808ceb08421b4418a968887d3022c1938f9e85a70b4c1eed28b05250b4e14982d3075a04043bf80e307ba5cfc3648bd917ca0c54bd143dd8efe27f2169c29302020b4c5ba809517310b4e214810105a60f7420684870a72131c68284030ebe232c17a83e8898f179c8cb866d19a5121e29c84872e7e3012243c5e70c1e21fc3ec919717b2379466943dd82020f7404b962519d90f7629c83dc85a714e41df842905a636f44c58301090e465c4b08c711106022c3e1971b0249121e64b8d270116169c30888830c021f0c984923287d3349c42b85a70c210b4eb9f82d287bb33248cb8ca285a7) (ReplayFast.packedGroup 6 0x1ea42f4860f10fe48a474e879a82ab01e40aa84cd04f118ee29e852d23cd133608a80790bf61c9cb1b84cd025e18ec24784fb0e424f5c2df835f0a060bc411594570a4601bc03d85250d921b4c176875d046e39945698025159d18ee08a86348a4f181429344cd899a16fc9bb86358c0a2a64293c53d0a5a445a08ac079082a04542ef837d1aea05540ad818901aa07f20aacd750e4e17ec2a1858d00fa177ca5f837d082a13340aa8168899b1054221411580f21c9c08a8df9099a164c3ca84990f2d133603c8727022a37e40c9822b099a1e3c9bb44cd80f21c9c08a8df9032608acb1b8605099a070c29e83331e81133603c8727022a37e40c9822b0e0d045603c87270bf6181413c8115099a14f4296852700fa18d406b9529014640dc88b8f8310f643ea31ac07904f2045426687068a4f10542c681f50a92515c03a822a899b17ec302812f10d2133403e822b0a7a3d7428b9760899b1c9c2fd858d0f1e0bc429e9456822b1c9c20a848f26ee16fc2a4811506be140c115806f00f618d42fd848f0e421c9c9eb96370c0a555436982ed0eba08dc3868e650e8e1d348b5900d04f6169c5a88a0f167909ee6378a0f1821045639385fb022909e603c87270bf6164c3ca8591093215243cb4115822a1e3c2c641538346066c0134119a0fa1e1a05bc3150ddd01e608c815304f201e45888b19160e0ff429380b70a860df43c88aa10b560e943088889105e5a0cb388aca816f2c1c58f83cb0b4a16ccc06807680f3054c08c827b00f213341be87910bbe150c31d80b70ee32b0c2d58a8c8c770ff420e85e71b06245c49a887f0e260e8491492f50dfa15b48af874c899b18ec10cc72f032a604c537879500fe37e43cb407980f217f413d815302320ff49228a99043109ee2f3827902a6046458485270c1e21fc914879b04f602dc560427b823209e42f381531612149c307887f245201e43cd427982a60464a5f877116222c7c58c83fd08da1694293861111062224426882f15ba16b456593612d0609e413d84cc8c772a6431d47718ee21eae2f3938a8f532b0c2d28ac48ee3054ca5f877102322c2c584846d0c0a1e1488345ad876a16b20a9c7a502a5190e3218f388f4b123cc0941538d3204643cf97e90f32054cbe487a50e2659b43d3c41d0bce0ff43028edd1b7e1f941d0922925ea1bf4c5c47a58c86364a3cccaa10b4e2c7a0a9c1530f3204643cf97e9083a179c38986430ed1054e0a98d6e8f3f1814a1b479b9616577c57e47998a064dda3cbc22b06bd1e463c88df68f2b16fca6a4791ab8a51d23c7c5bf06bd1e2e2a1980487972a8458f8b0702862a8458f83cb160d1e1e19e839e8ef35d5ca5984e68e670cf43998a468eef35e430847719c1e273a3b7d3cd2d95045606a81148ecf4b2402284e68ebb1a9c354802a8e17050c1e546fb8e72164a374c5a50c21045606b81148dcb17442c640bd8b8202f2352d3d709ce5dc2333d7bb300919863029223243e1fa476e8d93169a584a327c19508c506260c9818884570354115464d8cc221f2219c5f919b625842d2887d0cc233620fcc5f9300a594c2c641198866046433985e903be14bc307887d10fe488c9148a3719c21cbc0cf843519f2577c68a40b78a8602da08cc433023207e2281c4150b7e15241af844301ae05ba0fcc43303f214bc2f4860f03e621f20fcc43312c221f4911921f1dba364c389817503f218142c99437091e6062191c0730df507e6219864d0c9e140c297841503f217a430792a510fe0c8c9148c7f2bbe324a327c64d0a0610540fc84330bd233e468a863f8a5e18fa326c4330c9a046621185e9023119362198605286e140c20a81f90c9a3b740ba864e8cc3123c6d185cf2cad193e4b0887d10fe487c9148d930e26164cbb68cf30b4a123c678464da44621f44b044338866193432783290cce2d3c3308c551b7a30fc33bc3f7074a3c32330c53903be1982333c00b0c9d19862d3861110fe2224914882f2bbe3bec61f819f1865193e219864d2c9e193c6de866d1869193e219864d168a181462185a7286d193630280790a721e1494593830beb18143c2912b302e18143c2919725162dbc66d85a7225510ce3028503086617d46248c3f07ee312419487851d8a1a6c4bc45f58866002c281841503f217d461a463f93a2183a2facc432bbe21944b045878932164a0c4c189004d16160c4814d039d140eab185028af3123c273450382b20cfcb0580d5004e064c6a744ff8c7e0b22263c5bf24fd11de90f927080f310542ef835f00f2110a230c6970af1054e0a9858488670d04125d66307be59940c780fb0496193cb1142db861e1b4416d9270870317a43d28a3685f3006c007816e85371b24bdd4255808a61ca0e0c81b0381043e0aa8461021d075e30094fd03ad09062d2846d0c16432c282422d90120fdc20c828305365e22115c0d7004d0616115822d0cf903de07b86cd0f7a1a9207fc3f90a72032c0c28da10b6e140442c882f101a03fa0c2c3f910fe2224404882f01ff3a341e69396806b0ed4a6b4017830a00d41808017288203fa0c2c101006a0614193832118c5061601a8101030a0c9c64a418581fe005c0808255006a040418a832718e103fe01a810106520404330803480ab10cc14484150682015437280ff04824d649194055830a053402a41ef8802)))) (q (q (ReplayFast.packedGroup 6 0x4563368b808177000c08a840d2656177c93f822b0a86077c4a785f9002a10d4a03807b00de1cd439c873b071e5b442b68231088e0adc05d88fb18d108c6206844f07c252cc16140bb888e0adc29c88fb0175087e61989b5184d045608a8003129e59ac10f872f037e140c9bb85270b4a30ac24f8cce843f0e543368cd0822b14e4b358003129e0e040df8114842b4f3420682a52a7104568cb811483831624346939127bd05168cb8b5c82870e54307887d244628dc8cb8c548177465c63f40798286169c0e0860a804b131425c8fa6800714d4012800300f214d4b1e814516224a2c56085f90bce034c3268da080f3000c29a928b2c7a0514b2785390c1e21f443f87d90a6a01e4945963d028a198c330826080070514118800300cf2bc408d8b10800701e40a282310a6a000c249866322565b542194003800601e40a28535046214e42fa83c1067e019c2478a41042a5d9cbdd80fb04c602ea10ac48f028a14e40018079067e0f040c78a4106660d8c10a81c5082e5eec364852117e6338418a8409245d019e0338279043e343a13cc5a504f25ff2340c6c92f3113a6271804909d1198eb9f8ba484631c9c1184643867a1cbc21683b50c9e53fc1ba931325b916b61858afa87db0f841f6828d0e661106331944a828b051422087a501a511063028003028a18843c241458a6a0514012c543004a034a0a2c535225605142d687130e4e11022d6c1450a6a44ac54c966b2f9239cc11881750f4e1e6229ac5350e4e523a29ac6050f0a08c60018a4d067a0ed4a6582308883190c3cc41458c0a000c2d684410006051438786050f0a0ed4bc341458c0a01e429a84410a8614e4340810b09f614f40a246818a720ca495282ad174111062208605000616b6b1b85178f0a397c0cf44418a6a110408583fb00060ca428b8625087e30b420e8539186618841c88b408a2f39a4220c51700f2110429a95190b5a19cc5d7463b975e28dc5ee45ad911220bc43e92230e4e58dc7398175241a3bec5d044418c0a01e429a80010a2e21f4001852d0a7a034c71f863b0f0a181403c853d111220bc0019637065211041d097e31df616b231dd223175228dc9288bd68b5b23b45ea451780f214d428b852f0c1e18442f48ba9091e169cc098b268a6b16b4001451780f214d4297860f0c2217a428b453580f20ff429789610a6a1c9c78483292c1d14d65fd8c010a6a1ba2312c311204d14fe2a196708a2f2ea42d28ba6899f345467c974317e5124e6248a0f19c109e62438bec84c3436c5f9421f890e2faa025c04b163d060e61a8c430e162d1208acc55187e1c2c5a7406b80925182012c48f222a12749bb85e107160e4c87b90cf0d0a01ac9d282cd04c239ba001c0030a8600942a880d38c0a060a012c0030a86181401284fb0f09009630285f90006045403c80d3032a00920a2d7c3096904566ba8784804b1814293852d0a8617e40ba87850e5258dc2c680250ee217a4307887d244608149068114804b05d4302853d0a5a5d8436485172016009407685e90c1e21f443f92230fb2081490683c5114e2f4a012c21f004a5fb41948f4f04f100965d080251749034e2a187850e4e133a033c6050c75012e55b926f160d000e0a287a50006019c03c80d322561ea42f4804a830714b4b81404b80961694558853307b5034e0338079009614cc03c806700960514a8b800314fa181431985a50a7a479a001c1450f4a000a025caaf162649bc57f40038c0a124c033852d0a7a445c3d4807900ce17a4307887f24521f6443e92230c0a38f40a29117034e17e414a85770f0a1e6c3b18727139a48346fc800500c205d42c8853f0c4a201445888b909e21ecc3e993fd030640dc907800302e2012c0698fde892705140c7860509261e12319cb1f232e2bd2311c6230c66128c68d4633a21a12f47c04623a1f243fc2588f7e899b012402981cc80cf05143d286050a7a14b48908605028a1e14302853d0a5a15dc3b187272c6e00140ca90670b26019c2c490c280cf019c34186251172200c127941f061a12d619990d686075cfc5eb414580f21814181848f028a05b42fc85770e5e1c8425a8005093a523c89591150d024bc441f8843250a21ccc2686230dea37648a09159220d0c0e0a2807902da18141818155096b1e148214303828a01e40b686050f0a14e4895904330320c0c2d285ab166a2e5411cc329081220b20a2c079028a123c24e8731000a17e4bb086d90da659acb1b876302da15dc73987210c4a1d7417688b7108a13340aa823902aa5bdca0e86330969133681d92f3206908e6739966b0d4a08e4199939125d61332352ce730346123cb3585f90c0a18cc3a6866901421a92319c387294a1de473284cd84f6624c3198147165106260b6818884f300945a0421f984e009461a414580f205b40a28189953240e40aac88d15622a6c09f8b00828b01e430287272c6e05b4296853d206e0c0c0a291170b4a16ac5a48a0f16e505169c38f090daa4a448819117075e128487d4079882a055403c85430bbe0df40ad879103fa03540c485e0822b107c578407982aa01e43939097022a17ec3029637099a14f413c8a4d02b2051429682ed257e087c20b80e513e60ccc3d497c3233d13363938df9099909e603c81550e4e37e484b811504f21336aa584fb04561e3a13cc5270a5a) (q (ReplayFast.packedGroup 6 0xc847464551874a380a0e0c32903810a6e20a829a8a6b077cbc6436d86da1dba299c3bd0ee9115e21284568a3b013c00b451b881615c214cc42d0531140e2fc8c5c87db0fe44f643e1883636fa1c8c5a1284d0cfe0e48976863b09d4aae420f8832107420d8c328307234c3f28d932c263b743f487130d9205d4072820e81e3108c07840038a5a000a078c48f0bf2488c90f8207040a03940ba954d28ae1b243b68596800759ac078818300060c749b88c33083a179c1fe860f111220bc21e83a918150c7618e8b7884830c9475d4003830603c4b35964f000508bebb68ccc800761140018c9c830724bc8cb966b01e2593c307887d2446312420f820502ea1cbc739872f0c1e21fc91486050f0a614c336875907ea0f8437e83b5067a1d24436944f06e505ae238846f0cf903c6078937102d505de095800682d703c4b35816b16820ff43af88cb10ae18442d585a718562554616416b925e03c6b3580f1185217a4307887d244617a4c29866d078a3334117820481e359ac0c1841f0bd227cc30780f101de21f4911820502ea35d43988e73303228c42f485fb2ec21b2419f817702d6183c44187a110fe48a442e88510cda1d643758a1b19e61bfc380869d08da090427e85b909de156c31680370e3d0cfe3368b7a830717ecbb086c90e621d4c5a28391067e2e9460d81df082a10d40c1833d076a29349d794cb07d90e461c895c11886232c2a1885726ee5fac30843cb95be0f2c57d44f3b08a4b642db957a89a361145b144c78f32184224fc0d115c50f868cb8cf88797179cc22436587f2230a1b0c3fd09a10cfe2038309245d058e209816303e90ade43f9655110507ceb128b6e83830c541908c9c8313032c64e40bda4660f8405e8c7a82d734243858cf0828b1cec2c8404f800611e40df8003009e5e7a044c04925710176368896c809f000c0b985f90006253c027844d028a150c023805d0aa202a4044816a80bb4e4402e4089ada202244ea416b95aa2b3c56e8533232d051602782b7000611344a781452cd65bdcb1496db02d60c0c549811b1541051602782b70bf2000c4a79721301a062424781450a4a18cc1b2860f10fa487c0f98ab707222a820c4c04f00060adc223844d067e1cbc0278a99015206248758f85259609fc0e09122867f2b5456b8a8f154a14cc1c842b78d32000c02782b72cd618d43979377093e131a15bc003009e077c22385f9129e5c84c068635091e14d429283650c1e21f490f81f307961e6419f833d1c8a0ada0f9c1f302ea0d82219c7572e1d0d9655e919715950d8eb9f8b2886c3164c33387130d92496216dc5fb2ec10b16a91980285374cac11542798a8609740fc80a284bb0124022856e83f301bc03995ba83e707e414d95348333123ca1f41458bf2147428d93d709e61a3c990414383320712027c0030286562c0018143081a0a1402785430286140c397836281a7161c12e836481771cac324404f8006050c0a282db0a06034c35382790d5217e4247872100561a6c05d894f081a07cc162804e84f34e4439784250d8209e2162c003129e02ec0a282c505b6034c35485f9091e1c84353802b09e60c0404184e10a3603941b0404f858a13cc14683012e0e013c15a8525256e183c364843289cb43b427282692d891396858825b218d0b6e0a185032ed1013e79895bf2ece4ae4a91804f05910516001842902861034281845281a7034c0a1c00308f2000c0b98143028a020c001830101ca02ec4a782db1b4a0b141b0c5391b990b6e0a1814500da0284b3596f6828b051424785f9000611340a180bb129e1034b3581f305b62e4ca75881d27be1b940184303a6d23d947be81b91f09050e0a184e4858b179c2f4827bae7e2eba0a1c1bf028507ce29c827a8287000c2268145129e10340a1872f091e39cc9bb806f2f76223c9c496a32ece5e3a0a1c0032a62111c22681450176253c39785f9091e39cc9bb82c50e4207cc0d185432f7614949c48143268e4b2cb6889d529660d84388903321d63e1413390c48287050c18141f38a7207ca341c62f28b5078e31c86aa828b000c23c81bf03c60394001894f028a140e1dc800285b75bdcb6889d50e7228d4bab41458152181429e852d0a4e3e0c87481bb028a023c1338b7105b62e420a2c14516a1078e0df81e289272614893855721f909ee28183811766121c63a41f3b022140c249860f070221f45d98c75072207cc13d41e38152181429e81e31ec10f9e1f3828b2fa5078e29686050a7a02a4001844d0a4e54c47ae8f8321d20acc0dd90ad04e6124a098c1e30261198e63795df18d11986a3198ae8c9b14242ec45f5add207d22c3c25d1f2d14d624785f90a69157623a84e68a6b0b142ae851d28ae1cac35b86e086c71d2c3a7865d06c5140e60a9197181513960b980028177000c05d8172893f4cdc03a85868177000c05d979e89272d441c08b3c86c717e43a7858d26ee125c35540bb800602ecab18447077e103419f80d505660d8c12c849903464f7a219d5bd11050d8e2fc844306e20ddc2df8a210e6a12642c6433f8bf2000c1df81df081a07ec2df833d0e5e0e5ca6594e126ee4c7c2c642798e5e09e2161d6292dee05ba05dc0bb2f3e000a13cc74b0e9e1974388863909ca4e4439142638a86140a05dc003081a02ec130c32b304108c612881a310d9) (ReplayFast.packedGroup 6 0x58a452e8a050b120aac9f481fc83db17940f6866d18fd07b629785e50b42183444187c3081e022c1529821060209843bb80bf01ca07b493f42a58bca1684306887f245216d42d542138006082c00b85a1043e2c1c10983e505e9087e2f2866c8417000c10f852f0416165c1528c05179e1794c2242a5802e28746ad426181160c9c093420b843e14742d0852f0bca182c43f87d904c2082c86d8bbe84170ee419e94cb07ca109428e85a10a5e179430588810faa220c3e1887f0fb221f4911840d0116436c31d959503c20394a70820b02ea06740cb81bd026e0a9435e83e684c3436c2c3421f80062adc2e7810084272b2c14c83e515f502160428213043e0984945842907220efc197898a872314bc2f39845012a19b464d4261843e084c2978003002e179c2d0860d11021f54280840f03be10948cb83b90bc6098419e871d044a57549898373026e0db41478a4b2bce05d40de808b0d09098629798450cda306210fc21f2516087c1098003002e168420798210602098417ac40f304256741dc842903be36f419e82a52ac65384a65821502924ae41b98e89146a1cfc534858909ce149a130c4290a5e179c2d0860d10fe48a420780950c020bd4b90866301ca022c3bb421f843e0cac289421f8006005c10985e70b42183443f92290a02103c0ef84250772025410f833d0eb25384a6586fd029228ec3608a3500f60692109c52d0bce000c00b85a10c1a21fc914850104265f948cb928b0795084e0018017081e077c1dc98212b3a36741098dbd067a17d43198215026e5b0c1c842138bce084c3368aee8427179c2d0860d08ee21f2042c2610d0216842f3860d10fe48a4042852f1152024696c8aa6810b1a042f385a10c1a21fc914826101be1924042868f012a199cc2283b90ebe19b43ac83f517861bf4109854b067a0242333c5e72c6a199a347c5e70b421834b6e887e810b183443f87d92c6a0214c568aa68b7301ec44c42618a5a103413086810d1e179c2d086090c92121c2dc83b911021f54206842903c20cf4a6594e102921af47448175033a065c1f382a5026e06f4045809517650a9619e83b9299610341ba820d06e229741528ec887cf26ec76483e71e2a1a5a2dcc5e70b42182443f9229012a16e2347c5e70b42182443f868f07ca22a43368aaa8d1f179c2d0860910fe22a48cb8aa88d03000c00b46498bce000c00b85a10a02183443f87d90c92037cbea86351fc1192600180170a0214b48cb847917425cfc55e4645863619122f1d845182d173ec508d5a8b6b1684306887f245261e46c645798d924dea295d2d9178914062118d8c8533107c6c6423b833e0fc4b5b40358e5e10b40ef8413076a0a6419e8a4d006a08c438e802b03360894335823b004e0dcc147836c880b0fec2f4841b0bc6183449a8405054513f629c965c870314940c142a186360a82091c58b0e8d01e618f81228007000c9458078810b2a9c6f28ae080f3021403c412387f257fc1e6838080f301e409184fd169e1eac5a244fd929e048c03c8b4f0bce013c5468b3f0a5e5974593840f024601e40278b3f151a0c8429785e72cba2c9c065963525b2101cb9c88931d8a230491783cd0972487c3648769168e1c4c268c48f26ee5eec2df8f54808f011c12b412380f214b40278123129e17a403c8605009e14b4307869910fe220c5508b6b10a21f0c3d0868086df61145b5431995423d2c5b541238bd2183cae884d081ef0c64322407980f20216b1b800280f314b403c804f010a30942da8aca810b013c2f3860f10fe220c42887c30f42192404280f701960c84093852b0a0a1bcc1b78083188211ac34d857881ef179c3078889105e306c1208c08810b000c02786490bce183c44187a10f8621fc4288809059a13f40658e7706420a7c093852b0a02048c37786f30ca6021427880f689fb013c32485e70c1e220c3d087c310fe2144027860518120c9c0459595024e039405f8635081e1bbc37986c90d361a8caaa8c1d09da173c2e0848f09fa07f4c02846b14d2139a324c5e70d1e183a03cc52d0bd2013c307887f111248a4417869900f24b6465e824118cd01e600185e90c1e21fc91492d9009e17a43248c67077208c439784270c1e220c3e1804f064e022c09380bf0b2e152c0ef840f086a331403c8cb3149a0cf412c871d0cd6052a324c5e90c1e21fc91486488d3317a4307887d0c0a1a64027863122351a0606583210a02048c37784ed0d011a662fc853c8d1f21fc91497e48d0b6114604467d885a4c52068caa301a22aea2fec66d1951178e1fd85e31a5a5a0c3eb81b31a85178e90783fb1a5a06e4b4145878cda2fa228cc4091ba1131e296963488cf02fcc2743819ba603443ee42eb8a720bac96c40038a5a119c2da8381009e000c4a783ca88cf0e0402780030aee2b7c4f2973f1782253c65385e712c2614c336887f078a326c9148d450a4252fc3ac86f50d961b3465087010e0a22c438d43818006465c26383812c4a253c0278631184a5cfc2fe8bcf0a32119c89244c7a32e013c4a78aed0c92161cc2288cb0bc6603442b8519098d199e2438bc08c934b6457646358196534a2fcc48f003916e6ae0866d17a116aebb68c3e803b487c91185f92cae3b746c985cf0039169e07297208b2f375455b80d115d9161e55b834f15d910160d584048ae3))) (q (ReplayFast.packedGroup 6 0x25454541e1877e181459d8aa11b7a14e40f082930bca161c30441e18dae10a44c5840b03c221fc91492d916d6558c0fe429380060a4a2d5c4690c11169e96c8b628b2f03fc08d802117160084550800317321794297860f11061f0c06486010b4e34ca2c3c5a10b322e522b3c02116d904d6021934e81ff161c09a856701fe2b841bc8aee81ff10e418381350ace165c07f8c9a8b2f14e421c936f08321894413921f24e24b5cc0e8017212e32ca2b3c5670b0f0ff4c5e851c8acf35ec21c855b860e0cc430297288a8f1c3cad841358872008409a85471e2e2a4a2a3c439004204d42ad8b6d29e62de42a3802316bd151e21c813529e62de40408d3b0bca0e842a380168ab7106429c860500064b5c14943718e520dc21a9c3cb0d924d520d0c69f0d9a0682122d04d06a60d5c8ab824523490d462018350887b061cbb2434b88061c0caee85410b3657a214bc283069a0d2c14b843c8a8b1d8414e44ef804a13ba135c26b0a8a09d412d91948a8b45d4134914c84d746bc8b0825f2309099e135826704d209fc7cc4267a32a099c7e145278a4e151413982751f8515167d18277235d149e8b0917504fe3e42012c527004a08da293c4b3097e13047d54501a24a3e240db903c84d746bc7d1826b230913de81c902303623d92277cfa91f6912367df91ef04d6463a23bc07d0349026e141809a87f3308c1fc8c3c86870d0c0a8854488c30eec9e0443d8612550a1fcc22918250aae1fc82aa87cf25a421e43c987660f221ecc3fd1d710a3614686ba879710c4bc043c9867a27e21c8c5ff06e310c496594ff272a4afa10ec5292a8d053e0a7815d004d086e10d821d10410cee29d833a86d349ac705433b891e187c9b9430d861a2a5a11ac235004d003619d800c86cb1d7c27b95d286c717ac75c40e38efa038a155c2ab2be10ad625c91a085575b841b242a98bde3ae2147c5f72b0d08fe1ec828f1ead08de8de91e309763eda09ac13516de0ca4549413586260c5454b40a7814e04d45b492d91192202c54f820301962dfc3228b5a826b029c09a8a9f040614c45bf8403046e2e6c0b983010656576c5bb4237826a1dfc05382b9153d029e09a80a7045f18c43c19138819f03240728650814f1d5406780a72ae209f431480bf151a2d04ad18b4e814f1d5405382ab045e1b443c191392ece44f2117ca932e7e2cb2053c7812272398472f840d24d210ac75186b108a60ad415486bd070642ec32d80a706c62a3a067c7830eaa033cab8840d22720aec14240cf845e033c59696d51515033eb9f80ce845f08bc59d8b2d151649a407686c90d6908beb9f8a191541033e2f784092b82540c75c88c11196033c49992230fbe3b743f481771b1504d609a8237047e08bc466882f12263bbc5bb431982561d0a11fca19026908de09a8a19171104d611b813517362e2c1fe875f119a20bc4898b79047e106c5a7802f063108fe9298aa0826b08dc11f813517110c3694581f285eb08ac90b4135952e0bd45a2842f026a4f7420a8b63020a07ca17aca972daa2dbc21682f516c60c8496c889311820a0419a929e85eb2a5cb6a8b6f16aa0c9c0ef82f51d8a100c0cf8b7a85eb2d542ee86a3303e2e0a11bc23705572cecb9f8aa0846f08dc11fc41d24a652ac1928a8e846f2a5cb9f8b30845f3a745c4403b8cae00ea061d2d926b61912011c3b5067a07840618023051a532c384823e842b4b4cb1693951461047e205959c818b10440f0842f076a0cf4aea931306e65384a65836d02920312010c0210006047c00b41c187f214b418f984682330c7c60b40c383c2008c1da811926b900860108003046e030c10a80170b423bbc318833103824682061c021046e030c10a92ef0a3a1ca478486c9045e269cb16422f8b4214bc2f2860b11061e8443f9229016e08ba10ac0212d42030e10a868100420bd40618eef1851030e11b82150d020bd42d085e530a60f24297860b10fe1f6486d8ba524525db461a8dbd188615049d484ef0eb21bfc4ce88810faa220c3d087c310ba0c5437786cf0186303211bc23700060aac08085e50b42183443f9229300d0aae01086310efe44e214cc74522dd08de010875300060aac11b83e524a2077c00b85cf155908de0108003061a04042d08af105322b045698603086214b41878a650d925e0208cc75308223b241458431067a0784a708237046a05841268f09023221aa186c2ab00420a9418683690dfa16842f2860d10fe48a43ac436988621d4c208833d03be0fcc14594e107625af42468a4b0d8201ec965430d85560a940108411076216842f2860d10fe0cf417a96a11b222a8a17ac5e50b690aae00181010bca08543368afc854b000c0804261a4525db210ad647004106f6147867c82f331d41238c6682731a5c764411f8bca168489940eb87520da2062c6f11d11030e2a0852f0b42022c186811f0eee030c06280eb02f204e438f816b0c5a1c042ac41798a82156c0de817902d5084e098816e84170ed419e842f29fe5af40ce8197049a071423041ed885e16ba010c0030042005c2d0879e810b0ed42b340218006021400b85a1004218c489240218006082c00b8213004207b20fec75912a61bf410a837280430f941df8003002e168420781df084a0cf46de82f52d7a532ca7081490d8228d403d95152692069451483710042) (q (ReplayFast.packedGroup 6 0x46665b8599197103c63ae874c80c3088403080f125162aea086c11929e503c603082210a322a9a030c221251603c4bf38aa2801b17a4306887f10fa076c151968d07a62084030800c81e3043494582dd01e25f9c5d4859908562eaa078c1fd2fce08842f48ab1012616642f48017156e0244557984501e223020fed7e72bee2604b1b81fc844311441b885e90442183443e922305ba116c7778bcf0846352476e871302ea118a22dc371022208861b885e905ba0f04228845b179216642d28bcb178e08845e7848f003a62da22dc10b08b658dc00b85992bee32da22dc34905ba069c2f484090a72183c43e887f24461f649148d8b289a15544f78cc51dba0c643f4445189020dc21bbc5e909f90dc694583712e7e2e7a1b8c2dd07820dc49458ebd06ee025c1e2442b8e5e193a1bbcba90b32169400b8ba704432934393822125cd0dc6945837108a22e7a1b8cebd05ba0f049458c1f0a72184443f87d92452362c1b881370aae1bf41bb8dad21f908869a9822087970dcc9e6814e86e351346e08b9e86df14bc279414f867a5b7c0a781bd83ca06f216ec2dd069211a430283e5033e08ec2e68e5f0f0a58b417483ca85bb159c16e802106e217949c5842a85bb146c16e8dbd0ace0dc42f2836f069211a421383bf004215e419e952728450dbe0108a3d167d0b762b380210a36000cc07845b05ba14b41b7445b964e116c59f42dd8816117c16e8b2a8bc717a496c8183830661122e7d2d9167d0dc6010800306e2290c5b345b5864a0c6c57145af867a19f49e683728b5752e443f436f80420dba2cbc71d0449161e8e385812111159e1a4928b08d303fc032808908d200842b345798bca161c2638b6a8acf146c1df8597084a0cf42b387d710fa60ac2bc820d1b7a04dc6c58a0f1515165e5468095169d15e654d96d51729159e91195271da22a822adc9491ee1156696c8c1e88d3022403280ff004224bc2f28469079e2cc2234cb45083e15dc3028dbd08d20a8c02e817514622e2a2a9c827048110ae51e8b628343017462440898112005a086c5e9098d0226032810d034203fc2ac804f0111060e2929229030502263188a0f0bd2000c1de8605085649246d981592c16170481e93f32aaa1b249a38d4f224a07540ba80892a6a44042a98b1e8ab3253c0d0442b809e191c1a7d2292b820242086c06501fe0434027842b2e7e0d3a215caa32c4a2e7a1a7c34f157504360d0800300ca03fc28e960b017e10ac2ac810d15751566b1280951849151e5078ab1163e1b444a6442b877a102c215970c88a30bac55143db817e04321e2cacb175e3af4612410d85060c2408692d887570ed4bb44381983e169460e41a18342005a1b8c02116950686032892f00ca03fc0d085e9009e283c51e8ae28343013cbde406581ce2bbc1b88567070233341e180ff184e17a450081a70a72368443e887f244648a4b9f985317a20f143ac90df1b665bac1028cd719a20c0463480650a42351438086ff0342162436585810c5a0eac87343718a3a0dc21c0c0ff01ce5024613437181ce326c07f8a43184d09be732874512b9039e2b380ff01ce0e0422883db06e2102c13782dd810a0b72137c51d081609bc158854717ad09be2118599054609bc6a4445187b60dc42f3840b08a2183c43f82b1010a2e821edc371186617a415883cf17b90dc61ed851906e10e46072857886e317a41c8837102b214b42f4860f10fa488c76e81751a9d0f6e60b8c33080e25f21c8c59717810466373973281cf159c07f81190702039ca04838101fe159c08c80e7041e30cc2f383fd0dee2af2073c4111852593c073854719b5039e670842303b6281c20883c115e214742cc982b0a8235247de82a32d1a21fc9d4833d0e2a1c5c357817f02fa039c42e808517a637a437e816b0ab10e062b383c10e520e4208cc5ab0ace03fc08c83810bd20dc418394f2870333842d78c9d0bd2156c1ed8599308a48a41c08cdc8b5703fc2b381191852083c614981d182d046608c85ab060e14b495245afa76e336a2d5c5e92f62614a08ccc29182e16ac61695d71ac6089c5d081192f5516ae60b92d91196215cc158621185d0ac692485c302b2077c1de840b084a0cf4b7582b122d9165e0408aa8822317a4088431980c20c6492640f18a4a03c206ed5b9016a03722b3c5670b2e03fc0108b410bd20efc6d0887d084a0cf4a93851b16f1165e01080ff168217a49c58b6e8ab71e741ed44518a722af21edd2d919390dc657d8081194d0a4e85a8a2484170c7c5e040ffae3a03fa088c79d2b8103fe088856701fe04441df802115265cfc1498b2c81ff044407f802116dd0446b8e81110416008454a420b822203fc105837100425cfc597437180420eb45bd430d81022f0a105c11100422a5404a8b8083e710a44c5411183e635ec08841fd978a2fb45f792d910ca60aa0f9c1110a36044401180ff00420c345b141e1876a0dc2088c1e103e6078407f81fd162214e40888ebd197a013cb3483da83fb1144088809515c6503c9384111822207ce2288429065e499a088c111155a1144b128bc4822304442ad41e18b2e03fc0f0802116622e2c21085e7152e181400181f30a5e2d8c0fe876911ae215c6de85aa83fb1c4c10541e1877e00840f081fd052710a44c5840b0c025c84b3f80fb04b2613cc34916c83fb) (ReplayFast.packedGroup 6 0x7600e80912e3a307c2f4800d0cda32b200ec09100ee17a4049866d0382437c1e185e9001a32cc57085390c1e3fec43e88832446213462f8edd02ea007404780c3195616642fc8cae803b488c76e84850b02007465740c38a72023c655911703a6135c885409380ee02440e080c303fa17a431f8092818717a400683cf1785023e29c85a5011d024e5538aed012610041a14093954e2b9420085a5023101de048971d157614e40e08093081e003460c86050786437c61285e72bbe01dc46088c90702166490f87a11842382c2c28c17084e18c4227936318120c0437986ef0d361b24293826b05de0b9c0c74093ae3a02440068c1903822e7c55d85392e861f6443f982b0c1e30842f3894f18490246061971d0122070404990df072a0202061d71d0122070404990df072a00345628b0121be2c7c211840f25b2120c4608af5243e1da456b8713018602fc0fa854b02ae082a049c09103825c740068093090203ba049cac50bd2024c96c8b131182232c42b860d0306005c4a785f90095060e11c9647009503be5d484fd0bca0e544a78c50812f032c322409181de17a404880970102060a0c7c4f52aa9060e2f4866d080e070486f840f001a2c1c96c973311821b2490f8d930e26060c2688100830717a42cc84c681df070404880972e3a03bc0c1808105d6032c1b84183a1be0f0c207980d15961c0caef88c1118e487c40b8e0b157a09cc55c813708ce030a077c1c121be5c740068abf187e179c07785990f4a30ea048c18303820244186818f03fb253c0fe418f83060244186926f012e060c048830d0bd2063caef8179118217e400b430d8bd2003427e830c8123025c0c181c1001a0c64048894f0efe005c2cc870307a5024600681c1012e060c18c83ff009602441a1c1192e8616641a187d6812302444608179068717e40804319a5b223044658857305604044a785f9160d060e0e0971d001a0c640c18343129e005c2f2859901dd0d0e93783c508550c66551926f157d09ce2138407089e2ae418082292c7e15120c1cba309fa179c2f28c3f129e30ea08cc1470685025eb8e81190b4a09cc2cc80170382437c00681830902025c62741838b4a1ea457f980d1632060caef4273ae3a04640e0800d0b4a166413980170632253c1e0427397c22bfc1bb8c36823304640e090df2e3a003413982eb21be60346a9427385d660340498afe82330704b8e811904e6253c6a983c58bce17a41e2427383fa0462047c08f0d46132a08cc27302310f4e8ff964123f109ce006971d0382253c1e183d307b643ac85782731f0a58146f743db847a528c0ea4119801a005c2f2982b10fe48a4186965f02310c361868aaa87a7604456884fd17690f062f187d0868717a42d5860c866f0f0c0e943198cde2e9a184c53d121d07060e083092e3a306c2f4800d0bf90c260e0971d0a5a611427985e901962b020e0c3fd1ba20704b8e8abb2716179c2f28c25002e58dc1568c1683830704b8e83092bda11947a58ab886135c740068f4b157d0b960bc8ac485831794584859f0c190afe0c38342854730fc9388064842b234c3f2887f042a1832125c57f002d06461dd819103a108e6911921f042b1ab476e420b87765ea4216843d004d07de9458aa8831f02045e741818a7208e2089d665031e092c00981570302044a0c6d245031a0eec10585bd02ae0cdc0fb420ba48a06342e341fd802e05e64e8982a82bb106420e8bdc823349b457040ef8a7258d2066c313041501860ae809f03a9017694580fe801b0174006834900c202242f280ff01ce131c2cc80cd01de0f6c78340ef81022b12066c34900c2022407380ff0bca0b74006805d019a131c2cc93b718862b1490a8ba8819b0174006834900c2022407f80e705ba146c9db80cd0b3231542ac83090da2108420384da80bb00341a480610112179407f805d0a364e2c60d405d801a0d2403080ff184a00341a48061011203fc07382dd276e307c2cc805c801b0b741e4800c819b1794263400d86920184073841f05ba022408c800d02f2166406693b7303a2fb2006c2dd2e4e04641a4806101ce022416e81a703fa00342cc80cd06f20b749db8bec819b0d2403080890b32039c20f85e505ba069c20483d325b100362f2860d10fe2224914882f048e14ac2f2860d10fe48a43ec887d083e0a8c0be968d01de0a0c20489ab06320334a2686ff001907f61a48061011207f42cc840b06920b7419e887500c2151c07341fd884a0cf4205834901ce0b741e080890bca5efc306887d10fe549c0428ab682f30d2403080890bca183443f922925b204661a4806101ce107c16e80890bca15dc0bc8a3102ea0a8c1029223104e07f408c83fd062610fa0fec77f042905e61a4806105ba02242bb81fd02f216649db845082334edc08c417983fa0d2403080e7083e0b741e080890bca1834444882f05820ff495d82bf061605e2160c87f10fa0cf45e28cbd05ca02120fec33d06920b741e08061011215dc205887508b635c4c1581fd05822f2222dc42508160cf443e887f2a4e02145e7445182322b9c0858bc88633102418c442b81022a8a1b7caa30c6a0dba1e9c8c11196488c3ef82050633488c0ed820704360c62030c2dd276e01821b8c60709e508860ac841303be0cf421685971b55018603083c905b907f666285991991))))) (q (q (q (ReplayFast.packedGroup 6 0xc0108c47186236cc86f8c5318b60156aef85eb06d10086001802108060d2402a8cdf1b66437c6748cef2bbe230490f8d930e265bac02e832e80cb100c06085410ae25b641e8818502fa04f4096405d80065bac1808425078610f46d9840f07ba31cc76286a30d36338c03b874d05160354a6c84fe80ab000c0ed802101da107c02a8db30b620c5494e8cbb05060d4440885ff06a5015601085ed0806015486f805d00063ae4694405d80065bac18084250786437c20f80ed0bda100c2a087032bbe23044639223243e203c40b820902ea0b5c02e81372e2e0d6c1ae857f1b26326413a8ec480bb0f0c0e740558006100c2d883150a620a3491740218006100c5878af9159236cc2f690df163a2c94381958f1c1500762f68d4a801b000c972400b9b0a2c42001c003001a0b7403286ed0c0a046428b4003803a000c243800b043e00840fe40038016087c0018068803b002c10f800302322c1c5f48b811d7a32cc28e85a100a9002e11685e5079e087c005801d081a0194195805d27ce000c55584551745017611685e5043e000c08c8b070abe2fa2005c21f00ce0224005808100b902260018119043e01945838be919f2042c9458c3e80cf019c0058409317a08b2005c21f00062aac0058bde80cf087c001806502322c1c0338be8810300840c08b7a80bb087c0fe8afd080a017455f406980422cba033ccf902164efc61f40558a3a62846b840038042000a027c3a7214d000e02a85e7009e03bc307887f24523a7402780550bce03bc307887f245202042d383b90102019c02780550bce03bc307887f24520194001928b0b9d000e31885e701de183c43e921f000601942168605084627cc6c9961300d2549c07287130d920944129834505220c2412b80f08103013c077805505ba01940408b7b06560ee46aa81f3168502064da805480cf013c02a85e701de183c43f92290006005c0338e9d0111019e02780550bce019c077860f10fa000c00b8065085a0ee404a8081251609aa04ac055009e0194144832b03e64a7c16e809480ab04640278055169e4a2c03240558bd2046402782dd0229013e033804f021a019400e8055045a1794144841503be14e4061860f10fe19b49148c350eb20ecc37e85ae809f019c07f822d08461794032801d0512013c302842d0a72183c4f98d450a4221f407287130d92488cbb18edd04a2094c0ba83bb01fa0c2421e820b05de055c0e8410da35a08b207fc673045a179400e841500ca046406185390c1e19b443f8cf9245205640b38758818752d400e408985ba07045bd406780ce0a94033806501fe019c0618a9102322a84af580888187019c03280c301ff4a2c54640c380ce030c032832b0512109c08c8aa10bce4a7c43e82ea8187019c08c8aa1152e10740fe8a8f0746399a033c1df00ca007411685e5296a019c9c5819f15f9019e0618065003a0154033841d01fe007420a81ef01aa0df4032820b0e2614b46a240ff845a0b94116841d07ee01940bc94f306020eec1f383a315ad019e0618065003a0154116827300ce2b02061c349045a17940b0406580ca087c07f4095969205e45a140898bd20852033c41503de03540ad83bb057e08ac0c882ef00e20b04034887c80cb046403280c3045a063a032c1190006603c010808900ce01946198b4f1b422224417973f12262ebc6d98c4880cb02540108065168211140868ba11b6630a2061c1190006603c044853900ce18146d0887d10fe220c444921f24521e844178111001a0b7420880c3062a025462a85992e7e02dc4898baf0d9206843ac815907ba49241de960b0dfa16f42e080bf01aa0dd444582b71442124429e4111823219b4151410d8232083c46d408980ce0464565811b1579019e11a80c3141e030c08d82dd011217a408c985308120ff455b8db300cd022604480c305ba17a40888e0b0da2234c46b953510ae05d4c15810d11522c2c2998ab08223046458f81190112166416e800d0bd244cc088806705622ada11ac5e9046a283c17b42358bd208d417bc66d00c908d62f4811b02c304643368b0680cf0464033410fa8d210441d981bd021e0cf48b696df046904667778161043e04620b0c02105ee1794b23821f01fe058456085390c1e220c3d08065016e0a36364939882c3087c07f826b05ee17940329647051a283c57e98531b42102443e8aad244605842cc8dbd16150bde10f96470112147400e8b7a82c3105410f80652c8e107c507968d040a2bf4072817502b210c41d996bf02c253fa175c0ef0c1d02062f2817901022d9210fc003043e005a146c021168a2a5c5078b6e84e705e458540038006013c00e426b803a00345b08a9509022d0a116c51d0039058619e85ff0cd605842c482f7051907f616e8a9483eb0eec0a48eb083df177cbd341e3a42607ba0d2c06f0349063e0018021031e2e620e0c1791709063e001802102362dd20c1c66103c61c420a7c3f70616578a08cc92f00c904361fe85e9021a19ea087c3b3029d03be29680a681cf019466a408986920222061c34901cd00860d3802081270c1411640918ece05ba047c0350c8500f61be810e807700f401d401dae3a023c0e0801d1b66003404985e91b4221fc3ec834f21b60242049cb9f2e7e2aea048c66d1785023e52197e7038200746d9971d06dd01de177923b004d) (q (ReplayFast.packedGroup 6 0xc648416780062ef20b0c00315b5056e0018c8c829f000c54f414d80062f6a0a3c00319bd04f60018c5a825b000c5924121800633ba08dc0031a4504660018b16822b000c67f41138006338a086c003197d011e0239230821717bc24540ad82160434088825f210e15f48d4401b801e006c056835e822345fc2be907e821b46ac12f9180821745749ed915a81ff01b48b340f19f1a192c89540ef9b86514a026c5dd2492020200cc01909ea0132074c3d529610376039849a8187000c8758f7d20c6074c0d880a68043076401040b180062fe49378d1c812f472495991f8803f419400f80048043051c2a095df1182232c40287df004207a204ac46109ae604a014c0030102002c00b8113159201545828aeb0836000c0058017063e00a43e28db528f22c72014c00300510206005801703be02042ef804728e902060408055012a000c0058017012e311c84b85b0812f18c42ee92e30a4a017460d8321080e032c3bd8ec5224a3cb425c8c4080bb002c00b966500ba598a04ac08100aa002c00b80971b0a1c9ca008094812f000c02a8631010216c42ee92e30a4a1dec3138097196e44b465a409781964b64b9c912511822324911921f0f86202c3d080971a120c8425c86f2812f032c237846d08e233c468780971dba364c19086f30dc6049a040c0810016005c0898d8500aa19cc7a5951918490206001800b002e0154040811301821c9cb1b8065274610d405840c1800616c2058c43f105248a406080030161030621f88292452030415680e68183000caef837919d1011e2198046816332c4aef8cc2812b000ca37402589de009404a8237096e470a04ac4c31dc5019603280031db1022600183f88103000cbca406580062c3c575830515f101560058219002d007600180551609002e00e82210015007600e83bb00161dec00080650102056c94e936b03a90206005801d077601942ee92e30be61dec2bb8081011101968aa956f0a96055c0a68064811300742ee800b047e0eec216857703be5fd4947945303aa055c0f890130a3e555a040c5f3085a17740ef8415051202c428f83f300360944081854d0c9a0d1a032c02707ae5b7a00ec003003a002c582842d077601944c594b5060231f465884070ebe232440586312db201a6762827521dd0196001801d01022c1200ec00b003a103c6d994b52dd64d8c180806921be063404480650452024e31890b280cb000c20196eb060236cc6098c911932275c2f695df0846230446497332446487c40586cd0d961da438a806502fe03a451540898006100cb758301076e52d42138db3059a27dc6118ccb18ca330c0ed85ed08461504aef88c11192487c40287c310aa584c3b486af0d9a1c4c38a843d0c6214c476284f10d361a8c3508527197e1c6404182ef050e152c41080bf0672141409080e902d501a6001840f163a2b6c575822907fe1c0caef8545118e23241e8881710160d74afa829e80530e8c56d401d8006002c034801d0006002c0c68ac91d3a106c466882f00522b6a040c5b11dde002a034c00300162c3c00eceef0b61002e03495ab00d24864005801d15de333433995a1184d007603495ab00d200742f5808103ba514418385251385020600e85eb00d2486400580812daa0f6461a4081803a17ac034921900160f6457e401d80d2361490c800b19f22c1c00e81dd2c4a32ca00ec3fd00d236140059219160e007461f40698006002c03480e715f201de001820280d3002c03490df2e3a01dc15883c880ef000c5828c3d2daa341a034d71d0006002c034841302b236ac37e80770406000c5648b0f1b2e2c9203bc41302b20eec19e916d03be4ebc06e960a80d3000c5828c3d19ee0c448798ed080bb0f547aa4055abbe2c72005d71d00ba002c21c834900aa056c0349155253a02fcbe0833100ee305c1dd81d51d3a18c4021824507d901de0ad9155017e361494e840300ee3bec713902f104e20a490f80932d36309203bcacb157617ac40340698006056c21c8403274630c45648311253a58e46118331017e0a0c93982ab06ae372414b405580ba002c0348d85041e015455e8c2d06521f141d18c0a80ab002c02a805d00d2361477d88271052487c91495df2d36315202ac00b00ba01a46c2805480d3000c9d18c5318622b24381831115120e8c609405d80ba002c21c8403253a0c1c20d8ecc80bb002c339806900ba2bd438195df118e217c2a0877b15e6166cbc5405d80d202042f6840300ba1c0c005841b087201dc183955280ef15042ee841b0bda100c20a80b10682110c00c801b026e5c5c2cd8089012a0e8403b409586261f12044c2a7163101a6001800b163a01a457c40818006002c6c28b1d15f2000c6c28069abbe2334417814f15b5008638184f908b9002e01095ab00d2002c01084030a625db446488550ef633640408307066232740c486311d8a0ad4b9c4081a42e4a7405f821d19b501a601095ab00d200842018d8506c63122034c0212b56002c07680211b0a020404480692c71022618396d501121c0c68a4089adaa530c65e4081a53a5b5468a85dd082a110c09b834b0ef6343a034c331060e18c49f99018801700840058ac1157a36cc3148055958a0154565400b8042002c5788067881e1e0cab6400b8bda0084ad5800a80bb3ae458f400b8042100c75c800a8043) (ReplayFast.packedGroup 6 0x17bc006408987fa022209dc5bf2991045e8c591910b024202085c57b0afa427207dc3d52ae9030e061805f1eda039e0dd9068819b09bc4ea409389ee024c0d481b720d1024e7c281ad1ed90226ae58b1480e31e5497140698a8615240b7404f82f641c201bd8292df500360ec80368013063c0048b9f0bee00345e280691656013cac387831792186c6ff85bf2ce22f2a034c009173e56840c7404f809e2f14006c3fd001a2f3c0048b9f25162f0406686d12b4e2a9a027cbc300122e7c0c7802d8f0627f200dc33d07965752004caa7031e00243c18673178900260048bc50ce62a9a004c18f0b2a006c595818f179e108c2f7944107864d1418085252b5a2f042138bb12c32002200ec53b0215006e0c7801b045e2f1200dc18f00d22f2c00e8bcf0efa006c0278bc8803b00740168bc280d300343e38bcf003a2f0a027d5f9031d00b62f783a507ee106c0c787c7058e0f845e5882702ea487c6c987130d7e38245e4401b834e153c0068bcf003600762f783fd054e2f0421683b5067a2ec4a93855280372f0c0b6976e801b28640c74009884e1e0cb0e934507ae002417382e90a7656a49f4969f11a1002619583db268a1e0c27280090e96275432e878309c217ccac381828013139411989d4800f006c19580070012003400a8291003a002c00b8a6f08c21e9408b9480803b0cac00a973f031d00560a680fb06560c04203863100d2024a006c32b01f60534151844b0efe003403b928b045a0224027400d8116005469a800c802b0a8c0d3808b002a007403b80a9005a1ce439f84d909c2137c2c993d702ea29a42b982ab2a6a1b24714402d834e02a427282e905ce01c42ba935f0726123c9eb9554803b01dc0ff808b002e05ec0d3801d0a221b1ca608302803b069c7b680e726bd00560d381df001a5344038806f09ca1ce41cd400d9a6e27547be92a700be0e347b640098036001c151814d06560704203800d03de3af40b3800900ee07743bf81790846005437e870311f605acc1285df22e6059400e81e92e5a356200ed0130a690056211875b1182231c464922310be21546ac8edd03d205d42fc801502b605ac29b9692801b006c003832b0382053400681e9001609f2006c23108c206540e780450f4a0292004c16700a20682003c01b01f6072c19581f302c200240a68267032e053c00680072516087a006c01d24da36cc0be40078036072c00680fb029a0584004832b03e6101c13382190602076c114877f025a108c1a682810bde065c0a78427118223244659223243e202c3ef8d932c26191438986c9017e10f4bd4854b004e09c41738edd000e05f40ab984e800f00b41468fff000e04ec6c5427185fe58bc1cd400d829a109cb04800c84cf109c205833d0b2e0dca0e5c14d06565cda0a6c44d077e003207dc3b904e20a8c195814d2c06112c11e8301294603ec13996031c9a528c11e9573279a0704148826703960b840184273a6c6528cab9960304e6099c13ecebd02cd09ceb018e4d26c6528c11e93cd05c200c475e81cb040509c60a6821902c20caca9d94a3047a55ccb0193cd04ce0b8413891b320b60d5c90542719c9a0c0422580fb0062072c0a7414d844e0cac2138301029a01dc0f984071c9a09c40be875f1192202c14f829d017e0a041b6984e84e301dc19581f3044e0c04bd5414d865618c200dc28b0546006c0a6973f05150936bab85b913a9071629897a481cf5cecba0401b838a0a1c225844d00aa0a2c0e88273011601dc07383a721de3df415d801b29a1071614a832e836b3f447f781b91fe5065e10c83a702c1058e0b1855b037606e47b141639ede42140db902482731dfc00640fb81f6113486e4051acd6014208bc0450086613a028c429292e005c0058197033a491c00b800b032e06740018051309e08ac9c083b90c6203ee8778f89036a40f2028c3b9081e10a422782f103f6170c0ce827101ca005c005827d03be0eb407d86db0aea093409c933900a2045c171803113a904e60fd85c3033a065c0b18138822f005c005819d0aea000c8778f890376449207dc3ad01f60bc40ce8271002e065c13e86311fc6392c88d82b1022e3e2402281c4856304b40f9825f0bd6101c2a0836481f7103c07d8105065e608207dc017001606742ba96a103be103c17881fb0b861b6c13880e5032e09f429e80fb038a143c12c805107720934048889913a909360b081790dba074210dd68f104a5db2103c42f049a525a0f1c0c90a62078a0bbc1ef02f6068201bc4092b82626ca8188c1006e488c10d820502ee081a0f0c7850bfe0782058c0b102290ab628385d8814f448c2be910c8007000c05342ab80061122152c00306cd0a8e00182b8852f000c790429180062da2146c00312290a2e0018af8850f000c652427380062dda135c003161d097e0018b1c84af000c62942538006344a122c0031a4108fe0018c02846f000c626423580062eb2116c003187908860018c46843f000c564421d8006343210cc003160908560018cf68413000c683420380062ce20fec003171d07ce0018aea83e3000c61141ef80062d6a0f4c003192907760018c7c83a3000c63941c1800631920d0c003182506460018c84831f000c5e6418d80062fc20c4c003180d06160018bf88303000c5f3417f80062ffa0bec003156905e60018c9882d7))) (q (ReplayFast.packedGroup 6 0x97c071814f076a045403281bb02021ca40ef8413275e09ac19e95d50cd61bf4384812125ea3c24460811b043d0196096802900460454135833d0826077c08981f300ca1bf497a88cd105e023c145842d0b2d023e08a824704d50196096811504d6044c0f980e3083a00a41da833d0046104cb678373044e023c14580650135023e01483b50046104c19e8373279a053c6de825f037a023c2168a4b020236c40ce82510b3a15040ba821f08b20fba089c0290046077c0cf828b022604541ec826a81c700a4011815901c5045601481150a3604b208ac42500520ec4011811500a2087c09380310232005c368953502ea3952093c02300a2087c01483b1022a120c0f9411b82f617b491188612a7a4954ac0828a8233053c0118051043e05ec2f6857700520ec42098dbd04be591c09684231dba1cdc3f287eb0e2648a446b82af2baa1bf40148e0b1b820a2c1f281f2822b08c401441138bde0462014c2190226008c1358029029e04542a8825e822b044c1358219004600a40a783a507ee045410f8f012d05045608a81ed004504560f9811304d604544c0821e822b4a2c08a81f28233086c10f4115822609ac10c80230052053c1d283610515044e0118051043e103c10c98212b3a001c3bf812d08060aa2071c02300160402065c1f1043e103c0658283000e6082065c321112502c60df80cb01622c24b9f80e281fb108c0ab40b18226032c07180fd21b602c457f40fd81fa044c0658de501c502c608f87830161044e065989701c503f607e8002821b5dd4bbd40b1823203f40fe80cb01c601dc15182a5027e02c46c58ebd0fae04343bf921f0236044c0b98237000e14fcb4d8244822703f40fe96d5000e056c05488a481fb03f41e180cb022629440a0411381fa5ebcada40fd8f0603f421280cb2d3e34c419e80b081fb1e0c018810d076e032c07182450efe046c93688c11192487c405969b0226001c8dd8023022a031c07b815a8197032c07e8349054903f606581bf043a014411b811502320a8c3bf811b08065db4b6a88c11192044c003880b084e4a7c14082890ae20432065d5c30f0600042ee81bf0196336407e9625196a10540938c41242e110c05f80d72b46075c21b8d0e824f06fc0658cd901fa589465a83150a6234fc2dd40fd837e2c22065c1bf1612077c0df928b1882013400180cb01fa17cc20a80010bba485c22180bf01ae049c08181c904ca04cc67881950bb1049e0df928b1882013400180cb242e14c409381d1057602a49d88c8083a30a240df8c410dbe343c21185ef119e1b2421682fc824f06fc0e840cb837e14c465a863101964b6419088c11192224c91187c310aa0f34093968f0b6e08140d8912483a30c9c64041bf83c6090c0df8ce5083249dca5541bf925e090c0df81d1185506fe12181bf049a56845b8424d84862bcc0d381bf08720ccc63680a90efa0fa2121c24305b206fa121c1e32516313c339928b1dfe20a45618b1515a9078e196841d24a62b520e8c67315e506fe0df841d0832106c08d811309a608da0dfd2530231034631a80d08127024c001419798fe0e9464341918b92186a0c2c18507520e9c10a418583220e940ee41218d721102082d585002d038e0718beb030a065c5d38105030a065c5d381212b422cca090c0e317d606140cb8ba702422fdc6ff828f17e9065e0718beb030a1e0c1dc81971666038c5f5811f21ee2f841d38bb8832f061450c8bfb01c62fac1dc84252c3a0f5c20695272e5e00220bcc57d22210486b35812117f62abc5d380e317d65b545ea81850eaa050606f8631032e3f8a090c0e3129e2faa082c02d17c1038e0718bfb083a0412071caaf07fa06141948121174e038c36495a68243106c082d253155d028605080a900e6138a018c1050efe0edcb8e814104ce1034a5a95e1000e06fc0e886d1027a04840bc90051c5e38b4b7b81d325be00c412696d083a306fc20695e1000e52d41db971d0282099c02a802303a25b540768179200a43c4b7b907d268e090c4ea41d180aa008cb8e826e837f0154011971d081a5784003830104ce020c0df96d5045a08d420081c4837f0154011971d296a1034af0830104ce082409e81890242078a0bcc05503125c7409e826704121034af08007296a008c0df80172e9256ba0a0d71d028205e402a816700460684b6a82df03a109beb9f823484cf01540bec077004505063bf810482730cf42128292820b0154151802382725c74137826b04ce04e40be814f028204b49c38023020a086414584191a5d050669c8219018a1bf438794390282097a137c267027205f420698212d4204b4204821b1d72001a133c1f32fce05f209cc21f027204b4211815702f904e6133821f0272132413541398a3604e2133ceef051508c61458007237508462ee915508863e6c0368210845f4e7c03a9386843717acb35810083df07c4028800883d308b40288180824304b407681208377104c0ef833d08624ebc39882db28960e6434981bb27210656276821a82b305640ca8d4e83b309ac0608215080610c40ec81db864e06420ecc26b01821c9c78d95a68397072c001416daafe05b20e5c16d060506ee179944a835b19fca1041a98f12014cb3a419782c25a020c7c5db2669059618a832919b502de29886d1016d058606480cb0011055e20482a9001b) (q (ReplayFast.packedGroup 6 0x608201ec091034e051c0288115011a00f4212840f03be098c0b393770bc204fc1c796a88123020c096403d810604b40a3811b011a069c0a3808300a2144c0a6830301ce01dc0cd81a30196098c115803d091e4ddc39c8090819718c40659010828f020c0a3812d825a000a0a3d3450a76023209fd8871c5d039e041813f035e039a096c1f5076e4f02065c00701da032a040c023023a008c0ed802300ee0204001812d002e051c10186770459051e0118077025a005c10a82211dde051c76882610fc9006e208810f00361d5c1124207ab42094a0f7c3bb3026118424c961f1bdd07760ad80b1239506161238fc082e75244003416b87720a3c3c1870f041a05cc15787510e5a35cc53f86aa829342442bf91e0810b496c0a48003010a2c1c1d18adc8293496c1d48adc810b0fec21c80232b422b2cbf38aed0822021456e88292eb20c0411d8258816f06ec7ee400d8846003202fc05f1f41017602e80b681f30664a0e833a816705241cf405d816603e402a85dd00b903e6059805104ae008a059c0b3022a0b4c059c0f90166035c06a82068167014405981ef02d502ce0c280f900a202cc06b816a8167008c05980f8830b008c359805104bd03e602880f9242e097c07c921700a205ae19a971e81f3000c0288185004607bc0609387045e04b4072801703ba37fc0b585df0c560d7c07c86f883bb06140ee8265042905ae0b5825304cb022c29887a284bf4a2c18342598b5a2c42122cfd31fe606cc7f74231a56a5fba0cec2311f0a43f40ce910a846308c405881bd21f108fe8758f7d0162439211ec23d037a02c48dc423d9f66058c7d74235833a475a114c6150d21084e0ac818d075e47ba101d80b07fa488c413975883a30194a3081d083e3390c71980b102fd07460e881f1037606fc7df41f19f62056c8e941d19f8647bc0de91d8831b07440e691c483133e140dd8f80830347cc0ac91e6826704cc8e491e703a23f02099c133238207347d74133826602c47dd417f9f0e09147c2417d8e5e0fba0b9c3b50e1e5e1a0b3d3770716178208ed73f002902de12c8015802a0634011807703023ca40b34015802a02dc003817d004606041dc8167064e0e9c86840b7816e08d401182a32daa1dfc0c44015840600c400481670046047400a832e823b00c4004816706360edc0be818104520a841098da7047a54ec381857302fd02de05b8023243a059c0ff971d040607c40b9802302c2037c08e41f1864e059a05bd6a1000e59ac11f802303125a6c46a87a1016d032e0f880cb000e5c5411a425d88421b4418a9621245e1bbc2f583c70806228400b822d101e1cbcbad92ca84b35cfc0114213a14a55cca51953b22a63e7413f91a2823f0a24216925104250476011811d01163d7cb9d974129463f3c7f5811e84af01dc040416fb09e60940b7424d885a0a24b71424b8be2401a123cfc503ae3eba122c1d71efd090eb648194846f3f047e281bb1f6508c67c081631efd08161dd94ba811f076c018808e83b70ca40ed41f58016005a0f4c1e903df4a2c19481f483d3586c94581e900620a5a0f4c31506420a1a04dc32706420ca46304049809211fc0e3862f013504162f885db0c36150cb3a856f0cd21d0439a80bd1aee041209fcf7d21d606c48314113840a044a050c0a10049047e09f81ee823b5cfc0f4410588fe490c12e80bc81ef014408e8125017e1494c27982504aa0b0c7ae40eb8bba002c08240c784ae031c6218c11158a03dc0268b4907fa572c07540f797525cfc56240ab88160ef405540c784ae1e0c6088a19077256ac62a8ba90812031c60f840d14a20a1461683010da208c2063d5c11192202c56280c701ee047c61c4231ab4e2b12087c42d021d089e05c81e10de501c62c984d700e108161028a6d23f9087e3ca9584843b40cc2494179a24e05e48364195832a4434891816321fd06560ca81bb03ae43e20cad10b032a43f210dd1230afe41aa10cc5d7303d0666c0f853b033106462e08190840b15f42bd90a083fb161c8db41f583ea2b4c1878af083eb0c9c18a8c6a814f029c83541f3825a03020f6c01f002d078e24e8472816312ec05841e18d4602c20ecc4bd0161075e25c80b083a312dc05841cd898202c20e4c5a3016107062cd80b0837f12c405841bd895e02c20ddc4ad016106b625580b08357129c058419d894a02c20cac4a30161058e25080b082b713140584159898602c20abc4bf0161042e21681f48203042c0804139876204e200dc3b30035018e03181ac829f17748aa80451165050628886c6826712cc058412d8ee659ac0998023025a5cfc3398234825b04b4011894f010204ccb1b83290df2098c27d80b10a7a14dc25a4133825a17ec4a781d8825b0ed4b1b812d0ee6253c0f0412d949a1c9c2b092db07be0f541768127afc24a5a090c5a90161046e15180228233581cb09411580ee008a085c10b212a16048f8401f803e62aa089d1df23aa423c2c9824a820342348e8857f23b5038e3979348811b023405840bd83aa0c0c00140b58c8202d40b14093839a024a012c02509d602c205cc529016102d60d581b3035e3d9a04dc0730a0e063c24d408f86420c9c0e040658c4602c2014c46d0161008e01180290826077c1da80e300ca4ebc518962d037601ec047934904b2180c05c80b50179023e01480231b7a) (ReplayFast.packedGroup 6 0x3ec19a805501de0ccc94582cd26da0eec041868301720c0408580e502065314be7961f286a3a6410e83f5018e0544092804b001a2ac20a8c7bf0f821f0c91187d910561fa4bac84ce821718dc31783470215051e343813f0102035c03280a50339035e05583350c5e1a1c040806900fe11ec34180ab028e148c075819d077603bcbe7818b1d3210440c140ab8d0e18bc31c80750786051c075818b0156020429180d72d9203bc0bb40ab878601d40c586870c5e18e41e181d52a5a074c03a81470102148c06b96c905e202aa07dc289010229840658a170e7e5b242b980fb008a054419f4177af9e02ae05580fb2c3102966d488bb00d21d1405e409d83ca0b2a028c08b013a02940bb806d022a07bc02884d90e72163204ec177011601bc039809d300a16fc03481918df60652052c0a5013e07ba0c7c0750e9d02960bb80a509c201420bbc08b02ee02840fc94ac82ef0eec6f782cf0386601408a84dd0f1905ce1fd81c482df0fecbac416b8cba46643a5400782d6001a0b6c229000d0416082800681d703ac00341698332001a0b3c219000d01c6038800682a7087c00340498092001a0a7cd1f000d053636280068297053c00341478322001a09fd331000d04f60d4800682774cbc003413182da001a096c18f000d047e1088006823b4f54003411b851e001a08bca11000d00b60168006803b007400341158276001a089d585000d0136026800682230cec00341018c4e001a07fc77b000d03e6b56800681ef185c00340ed9432001a071ca59000d035e6cf800681ab561c00340d3a68a001a066d5f9000d032eabf8006818757bc00340c1a882001a059d3ab000d02b68aa800681434dd40034091a5c6001a047c6c3000d022e2f88006810317cc003407f8bb6001a03dc53b000d01de3be800680eb1e0c003406d8c3a001a034c61b000d019e30c800680cb1854003405f8bba001a02ec1cd23dd00be00385d10b86172c1f885d500b9008e00385dd082a110c011802f000e105414481df070617542e585d10bba186402ec61b303e08a2017c007005e017c02a806526921054a68805500b90196128802280bf001c20a85dd0886001c011805500be003c03f807b00d2163a02fc00705ea1524097872f000e17c42c8405d8186000a02bc58b0055014607c8006808337f4020968b1ee901060db81b1205100fe87590630afa439a01ed2b528b1008e00384150bba008c221402b89ce0192011c0070046001cae1800700aa00f499c802b03be0a2421684150a3e00bc01f97570082158cb4b865f04964d2403a822305fd010600387390e7e29a42a7812f00aa00bc14a8789002e11dc0ce8051000a15ec06690f9008242aa028c0d321fa42bc020c04129f100fe0038a69085a015420a8289005e17740ef803f072e1d341f5856b0aca0284309863d0bb2142417f403f885a147c1c780e30e3a0fcc0a5807d0aba000201ec007005601542ee8003007a00fcc0f80a8807f039c02f403d8056015400180c3000e21b400b839b0e7201540e4803d296614ec050403d800e11e4436801700aa105401794d1000e0e6c3898a19085a0a241668057049a01b4039830105fe1b24028803d20ea41ec8398269007d01460bd81b3015a30342548c14807b072401e803f0222421c33c82490ca64c1cb53403f832e17ac3b2953511b20c5c606403d815a09d412d90828057001c2168055082a0a242ee81df000600ac01e811f07e604c41c2854f06fe1afc00b80670e8a02840fd8169010201440e480ff2ad200fc039801e807f00fc0e4405180ae1d043a28295059a017400290fd00a201da040c28905665acc17d40778e8a0a6485780410cb20b443f787f5247e4abc12781e31f2e07648c6405d80ae0b34054824d00e60acc6fa8113020207f408b865700b9019e00381df00aa105401e8e15023d01760208679049e49740f140518cea086a01ec007005610b402a85dd0ba2172c01e856d0e8255fa01ec75707d6095417c933901660e7c31791990e761cbc01e849b00c900f66f080068057001c2168055082a17740ef802b023e4ce41f585cb073e1cec30d402b800e52cc2168289007a172c015873b2afd00ae00381df082a147c3ab80510b960fac2b180f3052a17741cf8a690002501c23a82c90056035414d867102a6125400b8d6911c2389415e8657127a3d32028c75d117500f6003803d0cca500cbbb82bb242d00f60038289082a077c1c28563296603cc2ee82c9053600f49718007082a0a242ee81df0c26040c2ec85092ad100f600387472a221872018d81f000d008e06b9216800f001c0114015918a003c8af40118022003c021862a800f001c001805d007a00c4047801500a25c7a02ec03d006218c404781e702c2037c0b98fec807b07cc003800303ea0472003c00703fe00f2003c00700ce0174110406780ee3c141d2805d045900f600380810182001e08e851300ce001c028803d0ba5017e02f8f7080cf1dec003405180ce001e08d8447000e0534180817300621dfc29880510116097409e408b822a0b3401e80ed2daa03dc10482610f8100f60288083028e00f40fa8003011602340658513000e053418180e7025e144403b816f034203b404840cb828e00f40fa80030116005c028817681234d241788ffd00fa4004b859008807b051c207803d02e6)))) (q (q (ReplayFast.packedGroup 6 0x406c8746808f3f040df91d71e8e000428786950126407c00188d1093614348c991fb0cf20b5402d40418056003c0248041008e08dc0ad81bd23b9011e02880bd0002024c02380d925622344073809900a6056c7ca8fc901c23daa029d20722ee038482c40519ad6056c7a8404781261952020c00f017a0124020857f002e010e045938d256600ea020cfcb02b64822015c00f017a000402480412486014c01581c90362005c11b8d6b01261d1a015c0bd1f8247cc0df91d7115600ea007c00f090a01f40158047002e010cc1d9200808f197c04580468057003c24280490afa014400b400f801e014400b983b0055015e006800280a302ec2c9400f81e2015c00780512599015e02b805c80b7016c0758dc31fea042405780f50f760dea02ec1051f81015e8af80f100ae02c40288049002e15fcc1d8fca80af012402b80170afe60ec8e6405780923ebc0d8805180ba000a024c071212601ec84c8051213e01c48498e191c36075c0dd815b211642440248f7480a301c4849807309c236a4845909902c6424402b805128cd01ce038909300f63dd470c8e1b213202c40de908b21220ebc00a807f0a0501c6292806c80af02a484c8f750162056c845909f1176010400140438b0215ec84c40138026010c0a5403f801a026c2da403988160efc212833d0e5e0eac0be81272d3900be0e18018804b0064244401f8032074c04581150289006600f8713005e006439781f48033009403b80190776073c09b971d0106003401c8327007e14c402b8ba517e637cc2f78423119e0394364807b0165015e1938f012cfa02245d7403f8a62032490881ea807300e40b380168073626c55b982d155900be1dd81cf026e5c74041800d005e07d401c989b154900e601c973f176d00e6194867302e62e72017c1670031007e00c809f0776073c03881f5002e007c01c802f0b12082c23193508073047c00cc01900e60eec1c4402f87760e6a00cc02500321ce42c981ec8033009400280810002069c0ca84cd08fa4ac423f878b0cd2005c0fa8179014e51dc1dd81cf007e006418e80db007202dc892402580da01ec012402b8292475a012c051004a020406581c7032a0e7496a402580da0144a3380170466007a006c0d300f6009400683bb005e519c08380ab295d0096006802f077600940ca839d031d0096040800d01aa071a006c0c1005e07d4006802b006201ec0a785c30b8a01fc012844d03aa074c097805302e20b1422b402b801a01d41e1818f0ea207540e980f327f600aa006c05700ea0f0c060816b029a0034355405780ae135406940578d1600bcbf78336805f00bc0a68075078605aca80802f00ea044c2df814d0176526a017c0510786074c0ea802f029a063c3c68056805f074c0c9802f011601fc2a1809d02bd00be2e1802f0121035e06b8f87224606f4886411f80fe00c2085c6310369041e32e919900ea1d2a082c08302075b2401d4045823e0114434983728d503be02a81c680c7127c5564059866a0d54199403b80764492023c0cb08f500ee7c481bd221e3e2401d80b1224900ee019803b1e923bf432f826c807700ec0198e4d008e141c88080d900c6125c0968059075e024c11880650e8d018e72680d92562143c28688d10caa005408380e700c5016672680d92562143c283812d2a521e341d791ef1fee41548ba9021240a426c09581b7042e01641ac872480bb074c39e874502a5011e023803b031a46fa023c03b00663934023805d025a0ebc8f481cd0425011e01d8033008e017600a805c80c745d48109203232a481482a806324820802023c5c1007600cc726804700bb01748f44047875e22ec023403b806639347d68fc31aba197c23d847f00fe003c46293350a0e0242019ce4d00663eb46ae8fbf02ae3ee401d8fc701b3383c040850725a100ee7df81571f72357434d8e4d007644dc28593fb1ee64ac47c885070126234432a81070ad2005c7b481c901c1024e28393fb025a1e34049403b8dea3efc0ab8fb91aba1a6c72692b11f2203642a7807f3096041c01d8f6901cf0204283856881b34ac47c88fbf0f1a3da42aa81e1007500ce880803302b2056c7268f3b23ca0364283812d0f1a140206ccf3b1c9a020428386550ad21402019c15902b61a6c8f280d911a212348c7850f0a1a407400192b123ea07d48b88ddb0ff6200495680330f5e1e4c5f1829501be3fca06cc15b02b2479479d8e4d01164ac48b8827701b201fc2a182ac81b34ac48b895291fe6143c3c6901d1c1e41445f180d923ed037606e80e71f6606ac7dd40e7839a06f48e740dda3ce3f040d691d6814b022c03f8543014902f60c281dd23e607648e440a582da01a203ec23d239208d47e0406b8a224ba201ec07d0a1e00f2002c005014a01ac12140a5800a1a0c06e804b80a202a2002c005017a55e402596c90049012e00280bd2af21a0c0008065047e0674025823103a6000c07389f0809738cc69a80b11c8500163a28005004a012c95940058e7600143a087450d06000403280ef014a55e407dc17f01f6056c0ec90fc81f7448c05890fe81df00ac0e892b3027a005c06b91230af6443206bc18902b606fc88540a5812608c4bf781f1020a4aca02ac08b00fe09e2025c07f01210036343813f0102035c03280a501561a34344814706660cd439f805501de) (q (ReplayFast.packedGroup 5 0x16cc560802f01fa2ab200dc08100460074036806702762ab4ae084091182488c00d8017003e16cc0ba8ac12e660e44515401b8102007409d8aad00465704460921f011e2c2c2f5969b00422bc457e83bb00360cf400c804101be5b7c0c38fe10a96009c03081c08047007400380ed1621007600e80032e3a0074001802f004610e401680ed008652ac1928ab8805b03f420d8048803b02040d38e9d11822334911882f009e0074c4d8051048201fc55c841b25ee00b40b781b9002e0c042a18087280e449200ec04f003a008e0298aa2803b00dc1fe8e9d1182488c466882f009e007474e88cd105e10e44898dbd01da010c163981d00462b8200ec439018e2ac420d980b2eb20b1c00b801d006a2c02027c04f00a33a74466882f006e090456b404f9d3a2334417804f00a201e4120870f018a2b32028c04f1b7a015a027c04f1d3a2334417824115a1013e74e88cb0fbe069c0288de5009e045c55b4051874a3a74466882f07fa069c20e8d3908760c4c0fb804f810201fc02780ca806f00dc02880579d3a233441782411549014e0448aa4802b005400b405180be153c01880290242040487e404f80620014022803a80472aac0118aee809b00a487e404b866603a2024c0ed010a2ada015c02b2e95011e05280a0802702540f740118022004a006c00d040d00ce006804c805f03ac02f8031006600bc10280ac8087010c211841b1621010e560841d159501060b08062807310dc2c1900f0a2a0472016cd590005001e003814d001d001e03a80070e5e063c0b5874b029a00e4355868b01c6060a003c041010200b4003805700ea03e400680df1b86294409c888f021a02d2020c0752f3e0204016800700ae01d407c8631048a03440278016805b020402b842500ea03e40068129023600b422981cb0262103409a810b0c6205840aa905a800f0034020805706060204006851100ea03e40a0800725b9006600c81d280835cec0d2401d82ca2bd41898b0a801f0074007804101ad00ce002803a801f003c1dd80a9003a03ea007c01d001e0eec00b846b0102000c32a81c900fe02a40349123000a00ca020c3bb0151003e00780410e7601d400e80650002012c24b84990a1e143400280fb00860e1c11883e300b20daa020c04b0172007488c911702b63e0a007c01d0116010400780cb1c1d003e091800e8083012c07d401d87760072015c07f256a038a00ec0a902050056211801c801f003c00c80a8801f003c06e8133002a00ac02091eb039a3f12020c15b02ae3eea015c0dd026600540c08fc0802b005407b83ae801f012400780bd005601047e091f3008e47cc0df91d71e8e) (ReplayFast.packedGroup 4 0x2e9400d90ef003a230491182391dba005c0d98013000500760038e4d25b25db4004819f17bd0066b9f800a8023002cb9f800b2516030c339800b2a322eba000c031001600cc05480110002002c0198003002e07240468f848003002c019800103be0334050804700aa00ac283873901ad0046040800b00660064018810100d2019c00e80110646028c0378190803b0204005803100ce00cc001808d020200040ef800f060606747be803d13e1006600c8031001600cc0018017011a072400f801d018d00660188018803f002c04681ff02f63e1403590688033005c0808018803b01147c2401983820132005c007003a002c0018019002e007c5858021024200a404b8005007603bc8e240218102006400b8023003a00c403d811102d2123c0b385bf00da1b24072858d02ea1ce408c84e902862b0200fc0810032005c005807f019a00c400282790075006600e8019155a03fc00580030392007400f80191559007e040805f00d2006e00291248033008c2f5800b00060074ae0840911823ae49118af122fa4a2c560400b8046007400d801f0bd6002c55680212b82102446088c91d7201ec911921f0f422bc43b4876b25161c4c3648ac1001e10b4b188019071a55dc56980e5044e0c04949803e8043008c3b1971d0085007e00b8023003a))) (q (ReplayFast.packedGroup 3 0x24945800d03d216cc00b81c100f612d2004c00b0002003c00180130b86017c012817500322e94b6a8edd17a61f9491492d92eda00240878bde801f002c2988013001e4a2c00c800100fe017c5f68ba5000a04842ce8014801f002c29880130ec6000402f801900222f4cbb386d1227a019488e4005a256019488b4001806202e406180070002003c002801f00360074107401f8652002a00ec0810016006c20b815d019e48ca00dd2530015004ea8c800a800b0204034800500320046005808117e62f4cb6a96252b461b745d28009017e03940259232801f02040188069000a019c00780c3000e4a2c008801917e6) (q (ReplayFast.packedGroup 1 0xc000805f000a002c1948531001203b400d841b04f50026945803900390016001800101da017c00c8bf28007002c000807f002614c40078003000a) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38336 : (runProg 6 (evenMask 217) (s38336,get4 s38336 0) p38336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h64 h72 h80 h84 h91 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R (R Z7069 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z741,Z4369,(R (R Z7832 u64 64) u108 108),Z741⟩,⟨(R u29 Z1506 29),Z5177,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6256,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z139,Z3760,(R Z7325 u108 108),Z139⟩,⟨Z1042,Z4691,Z1042,Z1042⟩,⟨Z1762,(R Z5363 u84 84),Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6388,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4007 u72 72),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u103 Z344 103)⟩,⟨Z1201,(R Z4831 u72 72),Z1201,Z1201⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z5616,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u62 Z2963 62),Z6558,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z534,Z4166,(R Z7581 u108 108),Z534⟩,⟨(R u91 Z1390 91),Z4990,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2209,Z6062,Z2209,Z2209⟩,⟨Z3300,(R (R Z6784 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7158 u54 54),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4428,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3826,Z7395,(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1119 u54 54),(R Z4750 u72 72),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1820,Z5424,Z1820,Z1820⟩,⟨(R u56 Z2641 56),(R Z6424 u108 108),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z376,(R Z4048 u72 72),(R (R (R Z7467 u16 16) u64 64) u80 80),Z376⟩,⟨(R u56 Z1217 56),(R Z4889 u72 72),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2028 103),Z5774,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3028 124),(R Z6602 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u91 Z557 91),Z4212,(R (R Z7668 u54 54) u108 108),(R u91 Z557 91)⟩,⟨Z1413,Z5059,Z1413,Z1413⟩,⟨Z2249,Z6118,Z2249,Z2249⟩,⟨Z3335,(R Z6832 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R (R Z7200 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z932 u84 84),Z4516,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5258,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z250,Z3873,(R (R Z7414 u16 16) u80 80),Z250⟩,⟨Z1142,(R Z4773 u72 72),Z1142,Z1142⟩,⟨Z1836,Z5488,Z1836,Z1836⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6466 u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z472,Z4084,(R (R (R Z7487 u16 16) u64 64) u80 80),Z472⟩,⟨(R u93 Z1287 93),Z4923,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5982,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3091 124),(R Z6642 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4258 u84 84),(R Z7747 u64 64),(R Z591 u16 16)⟩,⟨(R u124 Z1455 124),Z5088,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6178,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3393,(R (R Z6868 u64 64) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R (R Z7295 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z994,Z4572,Z994,Z994⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5316 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3976 u72 72),(R (R Z7432 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1175,(R Z4800 u72 72),Z1175,Z1175⟩,⟨Z1863,Z5541,Z1863,Z1863⟩,⟨(R Z2835 u120 120),Z6510,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z501,Z4132,(R Z7517 u54 54),Z501⟩,⟨Z1341,Z4953,Z1341,Z1341⟩,⟨Z2170,Z6016,Z2170,Z2170⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R (R Z6733 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4311 u84 84),(R Z7796 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5117,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6216 u54 54),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3458,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R (R Z7073 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z750,Z4378,(R Z7842 u64 64),Z750⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5193 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6268 u108 108),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z148,Z3764,(R Z7355 u108 108),Z148⟩,⟨(R u93 Z1070 93),Z4708,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),(R Z5375 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6398 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,(R Z4023 u72 72),(R (R Z7453 u16 16) u80 80),Z354⟩,⟨(R u56 Z1205 56),(R Z4849 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2006 103),Z5710,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z2976 124),Z6570,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z542,Z4171,(R Z7587 u64 64),Z542⟩,⟨(R u91 Z1395 91),Z5007,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2230,(R Z6074 u108 108),Z2230,Z2230⟩,⟨Z3318,(R (R (R Z6788 u16 16) u54 54) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7187 u64 64),(R u65 Z32 65)⟩,⟨Z894,Z4444,Z894,Z894⟩,⟨(R u93 Z1582 93),Z5224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3832,(R (R Z7401 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1125,(R Z4754 u72 72),Z1125,Z1125⟩,⟨Z1824,Z5432,Z1824,Z1824⟩,⟨(R u124 Z2668 124),Z6436,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z406,Z4055,(R (R (R Z7472 u16 16) u80 80) u108 108),Z406⟩,⟨(R u56 Z1221 56),(R Z4905 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u38 Z2042 38) 56),Z5846,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z6614,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z567,Z4227,Z7699,Z567⟩,⟨Z1430,Z5066,Z1430,Z1430⟩,⟨Z2257,Z6134,Z2257,Z2257⟩,⟨Z3352,(R Z6841 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,Z7216,(R u65 Z65 65)⟩,⟨(R Z957 u27 27),Z4531,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1643,Z5267,Z1643,Z1643⟩,⟨(R u113 Z2520 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3877,(R (R (R Z7418 u16 16) u54 54) u80 80),(R u38 Z262 38)⟩,⟨Z1146,(R Z4779 u72 72),Z1146,Z1146⟩,⟨Z1840,Z5498,Z1840,Z1840⟩,⟨Z2787,Z6478,Z2787,Z2787⟩⟩,⟨⟨Z481,Z4100,(R Z7494 u108 108),Z481⟩,⟨Z1307,Z4930,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5990,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3100 124),(R Z6656 u54 54),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z605,(R Z4272 u84 84),(R (R Z7753 u64 64) u108 108),Z605⟩,⟨(R u29 Z1471 29),Z5095,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z6185,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3401,(R Z6882 u64 64),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z103 1)⟩,⟨Z998,Z4650,Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5327 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6356,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,(R Z3982 u72 72),(R (R Z7436 u16 16) u80 80),Z305⟩,⟨Z1181,(R Z4807 u72 72),Z1181,Z1181⟩,⟨(R Z1869 u108 108),Z5567,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2859 56),Z6520,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z506,Z4138,(R Z7532 u108 108),Z506⟩,⟨Z1348,Z4961,Z1348,Z1348⟩,⟨Z2180,Z6024,Z2180,Z2180⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6759 u54 54),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4326,(R Z7803 u54 54),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),Z5126,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6226,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R (R (R Z7077 u16 16) u54 54) u80 80),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z4398,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5201 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6280,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z162,Z3773,(R Z7369 u64 64),Z162⟩,⟨(R u93 Z1083 93),(R Z4736 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1798 103),(R Z5398 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),Z6406,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,(R Z4027 u72 72),(R (R Z7458 u16 16) u80 80),Z360⟩,⟨Z1209,(R Z4858 u72 72),Z1209,Z1209⟩,⟨(R u103 Z2011 103),Z5732,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2997 u126 126),Z6578,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u91 Z546 91),Z4188,(R Z7616 u108 108),(R u91 Z546 91)⟩,⟨(R u91 Z1403 91),Z5020,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R Z2238 u108 108),Z6090,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,(R Z6801 u54 54),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z7191 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z906,Z4450,Z906,Z906⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5230,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2507 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3852,(R (R Z7405 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1132,(R Z4761 u72 72),Z1132,Z1132⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z6446 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4063,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4910,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 (R u38 Z2046 38) 56),Z5962,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u91 Z3044 91),Z6622,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z574,Z4232,(R Z7722 u64 64),Z574⟩,⟨(R u91 Z1440 91),(R Z5073 u84 84),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R Z2267 u60 60),(R Z6144 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3359,(R Z6851 u54 54),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R (R Z7273 u54 54) u108 108),(R u65 Z69 65)⟩,⟨(R u91 Z979 91),Z4536,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z5292,Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3881,(R (R Z7423 u16 16) u80 80),(R u38 Z267 38)⟩,⟨Z1155,(R (R Z4786 u72 72) u84 84),Z1155,Z1155⟩,⟨Z1847,Z5514,Z1847,Z1847⟩,⟨(R u56 Z2796 56),Z6494,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z489,Z4119,(R Z7500 u64 64),Z489⟩,⟨Z1316,(R Z4938 u84 84),Z1316,Z1316⟩,⟨Z2150,Z5998,Z2150,Z2150⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6670 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4288 u84 84),(R Z7776 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1477 29),Z5102,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6192,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,(R Z6912 u54 54),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1002,Z4655,Z1002,Z1002⟩,⟨(R u38 Z1730 38),(R Z5334 u84 84),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2575,Z6364,Z2575,Z2575⟩⟩,⟨⟨Z317,(R (R Z3987 u72 72) u84 84),(R (R Z7440 u16 16) u80 80),Z317⟩,⟨Z1186,(R Z4815 u72 72),Z1186,Z1186⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5598,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6536,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z510,Z4147,(R (R Z7547 u54 54) u108 108),Z510⟩,⟨Z1354,Z4969,Z1354,Z1354⟩,⟨(R Z2185 u108 108),Z6034,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3246,(R Z6772 u108 108),Z3246,Z3246⟩⟩,⟨⟨Z714,Z4342,(R Z7821 u108 108),Z714⟩,⟨(R u93 Z1498 93),Z5143,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R Z6996 u54 54),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R Z7113 u54 54),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4420,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5209,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6290 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z166,Z3797,(R (R Z7382 u64 64) u108 108),Z166⟩,⟨Z1107,(R Z4741 u72 72),Z1107,Z1107⟩,⟨(R u103 Z1809 103),(R Z5411 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z369,(R Z4031 u72 72),(R (R Z7462 u16 16) u80 80),Z369⟩,⟨Z1213,(R Z4867 u72 72),Z1213,Z1213⟩,⟨(R u103 Z2024 103),Z5742,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z3022 u27 27) u60 60),Z6592,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z551,Z4202,(R (R Z7626 u54 54) u64 64),Z551⟩,⟨(R u91 Z1409 91),Z5046,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨Z3327,(R Z6813 u54 54),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u1 Z41 1)⟩,⟨Z928,Z4467,Z928,Z928⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R (R Z7409 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1136,(R (R Z4768 u72 72) u84 84),Z1136,Z1136⟩,⟨Z1832,Z5458,Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z6454,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z463,Z4078,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z463⟩,⟨(R u29 Z1260 29),Z4916,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 Z2050 56),Z5974,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3083 124),(R (R Z6633 u54 54) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z581,Z4251,(R Z7740 u64 64),Z581⟩,⟨(R u124 (R u91 Z1446 91) 124),(R Z5078 u84 84),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u45 Z2306 45),Z6158,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,(R Z6858 u54 54),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R Z7282 u64 64),(R u1 Z89 1)⟩,⟨Z990,Z4564,Z990,Z990⟩,⟨(R Z1658 u80 80),Z5302,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3886,(R (R (R Z7427 u16 16) u80 80) u108 108),(R Z294 u72 72)⟩,⟨Z1170,(R (R Z4793 u72 72) u84 84),Z1170,Z1170⟩,⟨Z1854,Z5532,Z1854,Z1854⟩,⟨(R u103 Z2830 103),Z6502,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z497,Z4124,(R Z7511 u64 64),Z497⟩,⟨Z1327,(R Z4946 u84 84),Z1327,Z1327⟩,⟨(R Z2157 u46 46),Z6006,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z6696,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4294 u84 84),(R Z7782 u54 54),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5109,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6202,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R Z6934 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7313 u108 108),(R u65 Z127 65)⟩,⟨Z1006,Z4672,Z1006,Z1006⟩,⟨Z1758,(R Z5345 u84 84),Z1758,Z1758⟩,⟨(R u49 Z2579 49),(R Z6376 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,(R Z3994 u72 72),(R (R Z7444 u16 16) u80 80),Z340⟩,⟨Z1195,(R Z4821 u72 72),Z1195,Z1195⟩,⟨(R u38 Z1931 38),Z5607,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2927 113),(R Z6544 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z516,Z4162,(R (R Z7560 u54 54) u64 64),Z516⟩,⟨Z1358,Z4978,Z1358,Z1358⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,⟨Z3261,(R (R Z6780 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z720 u80 80),Z4350,(R (R (R Z7826 u54 54) u64 64) u108 108),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z5152,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6246,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3498,(R (R Z7030 u54 54) u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R (R Z7070 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z745 u16 16),Z4370,(R Z7833 u54 54),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5178,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2424 109),Z6260,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z141,Z3761,Z7326,Z141⟩,⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1763 u102 102),(R Z5367 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2590 49),Z6390,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4008 u72 72),(R (R Z7450 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1202,(R Z4832 u72 72),Z1202,Z1202⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z5638,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u62 Z2965 62),Z6560,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z536 u27 27),Z4167,Z7582,(R Z536 u27 27)⟩,⟨(R u91 Z1391 91),Z5002,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2210,Z6066,Z2210,Z2210⟩,⟨(R u124 Z3309 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R (R Z7173 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4431,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z5217,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3827,(R (R Z7398 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R Z1121 u54 54),(R Z4751 u72 72),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨(R u56 Z2647 56),Z6426,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4050,(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z377 u16 16)⟩,⟨Z1218,(R Z4893 u72 72),Z1218,Z1218⟩,⟨(R u103 Z2029 103),Z5782,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z6604 u108 108),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u91 Z558 91),Z4215,Z7675,(R u91 Z558 91)⟩,⟨Z1424,Z5060,Z1424,Z1424⟩,⟨Z2251,Z6122,Z2251,Z2251⟩,⟨Z3337,(R Z6834 u54 54),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R Z933 u84 84),Z4526,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5261,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3874,(R (R Z7415 u16 16) u80 80),(R u38 Z251 38)⟩,⟨Z1143,(R Z4774 u72 72),Z1143,Z1143⟩,⟨Z1837,Z5489,Z1837,Z1837⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6468 u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z475,Z4094,(R (R (R Z7488 u16 16) u64 64) u80 80),Z475⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4924,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2110 109),Z5984,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3093 124),(R Z6644 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z593,(R Z4260 u84 84),(R Z7748 u108 108),Z593⟩,⟨(R u124 Z1458 124),Z5089,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),Z6180,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,(R Z6869 u54 54),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R (R Z7296 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z995,Z4587,Z995,Z995⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5321 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z3978 u72 72),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨Z1177,(R Z4802 u72 72),Z1177,Z1177⟩,⟨(R Z1865 u108 108),Z5546,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2846 56),Z6512,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z502,Z4134,(R Z7521 u64 64),Z502⟩,⟨Z1342,Z4955,Z1342,Z1342⟩,⟨Z2171,Z6018,Z2171,Z2171⟩,⟨Z3211,Z6748,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4312 u84 84),(R Z7797 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5120,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6218,Z2382,Z2382⟩,⟨Z3460,(R (R (R Z6941 u16 16) u54 54) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R (R Z7074 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z771 u80 80),Z4379,(R (R Z7847 u54 54) u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5194 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6270,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z158,Z3765,(R Z7361 u64 64),Z158⟩,⟨(R u93 Z1076 93),(R Z4733 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),(R Z5376 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R Z6400 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,(R Z4024 u72 72),(R (R (R Z7454 u16 16) u80 80) u108 108),Z356⟩,⟨Z1206,(R Z4852 u72 72),Z1206,Z1206⟩,⟨(R u103 Z2008 103),Z5711,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z2986 124),Z6572,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z543,Z4172,(R Z7598 u108 108),Z543⟩,⟨(R u91 Z1396 91),Z5011,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨Z3319,(R (R Z6791 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7188 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z900,Z4446,Z900,Z900⟩,⟨(R u93 Z1583 93),Z5225,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3847,(R (R Z7402 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1127,(R Z4755 u72 72),Z1127,Z1127⟩,⟨Z1825,Z5433,Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u120 120),Z6438,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4058 u84 84),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u1 Z408 1)⟩,⟨Z1229,Z4906,Z1229,Z1229⟩,⟨(R u38 Z2043 38),Z5856,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u124 Z3033 124),Z6616,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z568,Z4229,(R Z7712 u108 108),Z568⟩,⟨(R (R Z1436 u27 27) u60 60),Z5067,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨Z2260,Z6136,Z2260,Z2260⟩,⟨Z3353,Z6842,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,Z7224,(R u65 Z66 65)⟩,⟨Z959,Z4532,Z959,Z959⟩,⟨Z1647,Z5270,Z1647,Z1647⟩,⟨(R u113 Z2521 113),(R (R (R Z6329 u16 16) u54 54) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3878,(R (R Z7420 u16 16) u80 80),(R u38 Z263 38)⟩,⟨Z1147,(R Z4783 u72 72),Z1147,Z1147⟩,⟨Z1843,Z5502,Z1843,Z1843⟩,⟨(R u56 Z2789 56),Z6484,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z483,Z4103,Z7495,Z483⟩,⟨Z1309,Z4931,Z1309,Z1309⟩,⟨(R u109 Z2128 109),Z5992,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6658,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4275 u84 84),(R Z7758 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1473 29),Z5096,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6186,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3412,(R Z6883 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R (R Z7301 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z999,Z4651,Z999,Z999⟩,⟨Z1712,(R Z5329 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6358,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z306,(R Z3983 u72 72),(R (R (R Z7437 u16 16) u80 80) u108 108),Z306⟩,⟨Z1182,(R Z4808 u72 72),Z1182,Z1182⟩,⟨(R Z1870 u108 108),Z5572,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),Z6524,(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z507,Z4139,Z7533,Z507⟩,⟨Z1349,Z4965,Z1349,Z1349⟩,⟨Z2182,(R Z6026 u64 64),Z2182,Z2182⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6763 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4327,(R Z7807 u64 64),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1495 93),Z5138,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6228,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3465,Z6947,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R (R Z7078 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z776,Z4403,Z776,Z776⟩,⟨(R u93 Z1532 93),(R Z5203 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z6282,Z2469,Z2469⟩⟩,⟨⟨Z163,Z3774,(R Z7376 u64 64),Z163⟩,⟨Z1091,(R Z4737 u72 72),Z1091,Z1091⟩,⟨Z1800,(R Z5402 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6408,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z363,(R Z4028 u72 72),(R (R Z7459 u16 16) u80 80),Z363⟩,⟨(R u56 Z1210 56),(R Z4861 u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 Z2012 103),Z5733,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2999,(R Z6584 u54 54),Z2999,Z2999⟩⟩,⟨⟨Z547,(R Z4190 u84 84),(R (R Z7617 u64 64) u108 108),Z547⟩,⟨(R u91 Z1406 91),Z5036,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R Z2239 u108 108),Z6094,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3324,Z6802,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R (R Z7192 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z907,Z4451,Z907,Z907⟩,⟨(R u93 Z1593 93),Z5234,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R (R (R Z7406 u16 16) u54 54) u80 80),(R u65 Z221 65)⟩,⟨Z1133,(R Z4762 u72 72),Z1133,Z1133⟩,⟨Z1829,Z5442,Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z6448 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4065,(R (R (R Z7479 u16 16) u54 54) u80 80),(R u65 Z441 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4911,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2047 56),Z5966,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u91 Z3045 91),(R Z6626 u64 64),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z575,Z4235,(R (R Z7726 u54 54) u64 64),Z575⟩,⟨(R u91 Z1442 91),(R Z5074 u84 84),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R Z2268 u60 60),Z6146,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3373,(R Z6855 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R (R Z7277 u64 64) u108 108),(R u65 Z70 65)⟩,⟨(R u91 Z980 91),Z4551,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1655 u80 80),Z5293,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z268,Z3882,(R (R Z7424 u16 16) u80 80),Z268⟩,⟨Z1158,(R (R Z4788 u72 72) u84 84),Z1158,Z1158⟩,⟨Z1848,Z5515,Z1848,Z1848⟩,⟨(R u103 Z2827 103),Z6496,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z491,Z4120,Z7501,Z491⟩,⟨Z1321,(R Z4939 u84 84),Z1321,Z1321⟩,⟨Z2151,Z6000,Z2151,Z2151⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6680 u54 54),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4291 u84 84),(R (R Z7777 u54 54) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5104,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),Z6194,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3430,(R Z6927 u54 54),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,Z7307,(R u65 Z118 65)⟩,⟨Z1003,Z4656,Z1003,Z1003⟩,⟨Z1736,(R Z5335 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6366,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z3988 u72 72) u84 84),(R (R Z7441 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1187,(R Z4816 u72 72),Z1187,Z1187⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5601,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z6538,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z511,Z4148,(R Z7550 u108 108),Z511⟩,⟨Z1355,Z4972,Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z6038,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3258,(R Z6774 u54 54),Z3258,Z3258⟩⟩,⟨⟨Z715,Z4345,(R (R Z7822 u64 64) u108 108),Z715⟩,⟨(R u93 Z1499 93),Z5147,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6238,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3493,(R (R Z7017 u54 54) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R Z7127 u64 64),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4425,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5211,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6292 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z167,Z3799,(R Z7383 u54 54),Z167⟩,⟨Z1116,(R Z4744 u72 72),Z1116,Z1116⟩,⟨Z1815,Z5418,Z1815,Z1815⟩,⟨Z2628,Z6416,Z2628,Z2628⟩⟩,⟨⟨Z372,(R Z4032 u72 72),(R (R (R Z7463 u16 16) u54 54) u80 80),Z372⟩,⟨(R u56 Z1214 56),(R Z4883 u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u103 Z2025 103),Z5746,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z3023 u27 27) u60 60),Z6594,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u91 Z554 91),Z4203,Z7637,(R u91 Z554 91)⟩,⟨(R u91 Z1410 91),Z5050,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2244,(R (R Z6110 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3328,(R Z6817 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R (R Z7196 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z929,Z4468,Z929,Z929⟩,⟨(R Z1628 u64 64),Z5241,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨Z1137,(R Z4769 u72 72),Z1137,Z1137⟩,⟨Z1833,Z5459,Z1833,Z1833⟩,⟨Z2731,Z6458,Z2731,Z2731⟩⟩,⟨⟨Z465,Z4079,(R (R Z7484 u16 16) u80 80),Z465⟩,⟨(R Z1278 u27 27),Z4920,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u103 Z2061 103),Z5976,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3085 124),(R (R Z6636 u54 54) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z585,Z4252,(R Z7741 u108 108),Z585⟩,⟨(R u124 (R u91 Z1449 91) 124),(R Z5081 u84 84),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6170,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3388,(R Z6862 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R (R Z7286 u54 54) u64 64),(R u1 Z90 1)⟩,⟨Z991,Z4567,Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5306,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3923,(R (R Z7428 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1171,(R (R Z4794 u72 72) u84 84),Z1171,Z1171⟩,⟨Z1856,Z5535,Z1856,Z1856⟩,⟨Z2831,Z6504,Z2831,Z2831⟩⟩,⟨⟨Z498,(R Z4126 u84 84),Z7513,Z498⟩,⟨Z1330,(R Z4947 u84 84),Z1330,Z1330⟩,⟨(R Z2158 u46 46),Z6008,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z6698 u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4295 u84 84),Z7785,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5110,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R Z6206 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R (R Z6935 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7314,(R u65 Z128 65)⟩,⟨Z1007,Z4675,Z1007,Z1007⟩,⟨(R Z1759 u102 102),(R Z5346 u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),Z6378,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z3996 u72 72),(R (R Z7445 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1196,(R Z4825 u72 72),Z1196,Z1196⟩,⟨(R u38 Z1937 38),Z5610,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨Z519,Z4163,Z7567,Z519⟩,⟨Z1359,Z4980,Z1359,Z1359⟩,⟨Z2197,Z6050,Z2197,Z2197⟩,⟨Z3263,(R (R Z6781 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z721 u80 80),Z4351,(R (R Z7829 u64 64) u108 108),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z5156,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z6248,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3500,(R (R Z7038 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R (R Z7071 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z747 u16 16),Z4372,(R Z7834 u54 54),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z5182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6262,Z2435,Z2435⟩⟩,⟨⟨Z146,Z3762,(R Z7346 u108 108),Z146⟩,⟨(R u29 Z1050 29),Z4706,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1765,(R Z5368 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4011 u72 72),(R (R Z7451 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1203,(R Z4833 u72 72),Z1203,Z1203⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z5642,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R Z2970 u60 60),Z6562,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z539,Z4168,(R Z7583 u54 54),Z539⟩,⟨(R u91 Z1393 91),Z5005,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2211,Z6068,Z2211,Z2211⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7177,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5221,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2496 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3829,(R (R Z7399 u16 16) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨Z1122,(R (R Z4752 u72 72) u84 84),Z1122,Z1122⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨(R Z2652 u60 60),(R Z6432 u54 54),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4051,(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),(R Z378 u16 16)⟩,⟨(R u56 Z1219 56),(R Z4897 u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2030,Z5838,Z2030,Z2030⟩,⟨(R u124 Z3030 124),Z6606,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z560,Z4216,(R Z7679 u54 54),Z560⟩,⟨Z1425,Z5062,Z1425,Z1425⟩,⟨Z2253,Z6126,Z2253,Z2253⟩,⟨Z3339,(R Z6838 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z7202,(R u65 Z63 65)⟩,⟨Z934,Z4527,Z934,Z934⟩,⟨Z1637,Z5262,Z1637,Z1637⟩,⟨(R u113 Z2518 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3875,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u38 Z260 38)⟩,⟨Z1144,(R Z4777 u72 72),Z1144,Z1144⟩,⟨Z1838,Z5493,Z1838,Z1838⟩,⟨(R (R Z2785 u102 102) u126 126),Z6470,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z476,Z4095,Z7489,Z476⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4926,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2116 109),Z5986,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3096 124),(R Z6648 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z594,(R Z4262 u84 84),(R (R Z7749 u54 54) u108 108),Z594⟩,⟨(R u29 Z1468 29),Z5091,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3397,(R Z6873 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R (R Z7298 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z996,Z4588,Z996,Z996⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,(R Z3979 u72 72),(R (R Z7434 u16 16) u80 80),Z300⟩,⟨Z1179,(R Z4803 u72 72),Z1179,Z1179⟩,⟨(R Z1866 u108 108),Z5550,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2847 56),(R Z6516 u54 54),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z503,Z4135,Z7522,Z503⟩,⟨Z1344,Z4959,Z1344,Z1344⟩,⟨Z2172,Z6020,Z2172,Z2172⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4313,(R (R Z7798 u54 54) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5121,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6222,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R (R Z6943 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),Z4380,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5197 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6276 u54 54),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z159,Z3767,Z7364,Z159⟩,⟨(R u93 Z1077 93),(R Z4734 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R Z5377 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6402,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,(R Z4025 u72 72),(R (R Z7455 u16 16) u80 80),Z357⟩,⟨Z1207,(R Z4853 u72 72),Z1207,Z1207⟩,⟨(R u103 Z2009 103),Z5712,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2987 124),(R Z6574 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u91 Z544 91),Z4186,(R Z7612 u108 108),(R u91 Z544 91)⟩,⟨(R u91 Z1400 91),Z5014,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R Z2236 u108 108),(R Z6084 u54 54),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3320,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R (R Z7189 u16 16) u80 80),Z35⟩,⟨Z901,Z4447,Z901,Z901⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5228,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3848,(R (R Z7403 u16 16) u80 80),Z194⟩,⟨Z1128,(R Z4757 u72 72),Z1128,Z1128⟩,⟨Z1826,Z5436,Z1826,Z1826⟩,⟨Z2681,Z6440,Z2681,Z2681⟩⟩,⟨⟨Z429,(R Z4059 u84 84),(R (R (R Z7474 u16 16) u54 54) u80 80),Z429⟩,⟨(R (R Z1248 u72 72) u84 84),Z4907,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u56 (R u38 Z2044 38) 56),Z5954,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6618,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z569,Z4230,(R (R Z7713 u54 54) u108 108),Z569⟩,⟨(R (R Z1437 u27 27) u60 60),Z5068,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R Z2263 u60 60),Z6138,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3355,(R Z6843 u54 54),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7233 u54 54),(R u65 Z67 65)⟩,⟨(R Z960 u27 27),Z4534,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1650,Z5272,Z1650,Z1650⟩,⟨Z2522,(R (R (R Z6330 u16 16) u54 54) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z264,Z3879,(R (R Z7421 u16 16) u80 80),Z264⟩,⟨Z1148,(R (R Z4784 u72 72) u84 84),Z1148,Z1148⟩,⟨Z1844,Z5510,Z1844,Z1844⟩,⟨(R u56 Z2792 56),(R Z6490 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z486,Z4104,(R Z7496 u54 54),Z486⟩,⟨Z1311,Z4932,Z1311,Z1311⟩,⟨Z2133,Z5994,Z2133,Z2133⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6664,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4276 u84 84),(R Z7768 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z5097,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6188,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R (R Z6886 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3730,(R (R Z7304 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1000,Z4652,Z1000,Z1000⟩,⟨(R u38 Z1723 38),(R Z5330 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2558 113),Z6360,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,(R Z3984 u72 72),(R (R Z7438 u16 16) u80 80),Z308⟩,⟨Z1183,(R Z4812 u72 72),Z1183,Z1183⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),Z6528,(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z508,Z4140,Z7537,Z508⟩,⟨Z1350,Z4966,Z1350,Z1350⟩,⟨(R Z2183 u108 108),(R Z6028 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3237 u61 61),(R (R Z6764 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4328,(R Z7809 u54 54),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1496 93),Z5141,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z6233 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R Z6977 u54 54),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R (R Z7080 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z830,Z4404,Z830,Z830⟩,⟨(R u93 Z1534 93),(R Z5207 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z6286,Z2475,Z2475⟩⟩,⟨⟨Z164,Z3793,(R Z7377 u108 108),Z164⟩,⟨Z1095,(R Z4738 u72 72),Z1095,Z1095⟩,⟨Z1801,(R Z5403 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2615 113),Z6410,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z365,(R Z4029 u72 72),(R (R (R Z7460 u16 16) u64 64) u80 80),Z365⟩,⟨(R u56 Z1211 56),(R Z4862 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2013 103),Z5737,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3011,Z6586,Z3011,Z3011⟩⟩,⟨⟨(R u91 Z548 91),Z4195,(R Z7618 u54 54),(R u91 Z548 91)⟩,⟨(R u91 Z1407 91),Z5041,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R Z2240 u108 108),(R Z6098 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,(R Z6805 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7193 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z926,Z4452,Z926,Z926⟩,⟨(R u93 Z1594 93),Z5236,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3855,(R (R Z7407 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1134,(R Z4763 u72 72),Z1134,Z1134⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6450,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z4070,(R (R (R Z7480 u16 16) u54 54) u80 80),Z455⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4914,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2048,(R (R Z5970 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z3079 124),(R Z6630 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z579,Z4236,(R Z7729 u64 64),Z579⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z5075 u84 84),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u45 Z2302 45),Z6154,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,(R Z6856 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R Z7278 u54 54),(R u65 Z71 65)⟩,⟨Z981,Z4552,Z981,Z981⟩,⟨(R Z1656 u80 80),Z5297,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3884,(R (R Z7425 u16 16) u80 80),Z281⟩,⟨Z1167,(R (R Z4789 u72 72) u84 84),Z1167,Z1167⟩,⟨Z1850,Z5516,Z1850,Z1850⟩,⟨Z2828,Z6498,Z2828,Z2828⟩⟩,⟨⟨Z492,Z4122,Z7506,Z492⟩,⟨Z1322,(R Z4941 u84 84),Z1322,Z1322⟩,⟨Z2152,(R Z6002 u108 108),Z2152,Z2152⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6690,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4292 u84 84),(R Z7779 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5105,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R (R Z6932 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,Z7309,(R u65 Z125 65)⟩,⟨Z1004,Z4670,Z1004,Z1004⟩,⟨Z1752,(R Z5339 u84 84),Z1752,Z1752⟩,⟨(R u49 Z2577 49),Z6368,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3990 u72 72),(R (R Z7442 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1192,(R Z4819 u72 72),Z1192,Z1192⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5602,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2895 49),Z6540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4151,(R Z7552 u54 54),Z512⟩,⟨Z1356,Z4973,Z1356,Z1356⟩,⟨(R Z2188 u108 108),(R (R Z6042 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3259,(R Z6778 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z718 u80 80),Z4347,(R (R Z7823 u54 54) u108 108),(R Z718 u80 80)⟩,⟨Z1500,Z5150,Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z6240,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3495,(R (R Z7021 u64 64) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R (R Z7153 u54 54) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5212,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6293 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3800,Z7386,Z176⟩,⟨(R Z1117 u54 54),(R Z4745 u72 72),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1818,Z5420,Z1818,Z1818⟩,⟨(R u56 Z2634 56),Z6418,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4046 u72 72),(R (R Z7464 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1215,(R Z4884 u72 72),Z1215,Z1215⟩,⟨(R u103 Z2026 103),Z5769,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z3024 u27 27) u60 60),Z6596,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R u91 Z555 91),Z4209,Z7640,(R u91 Z555 91)⟩,⟨(R u91 Z1411 91),(R Z5057 u84 84),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2246,(R (R Z6112 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3331,Z6826,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R (R Z7197 u16 16) u54 54) u80 80),(R u1 Z43 1)⟩,⟨(R Z930 u84 84),Z4514,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5242,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6317 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3866,(R (R Z7411 u16 16) u80 80),Z244⟩,⟨Z1139,(R Z4770 u72 72),Z1139,Z1139⟩,⟨Z1834,Z5463,Z1834,Z1834⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6462,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z469,Z4080,(R (R (R Z7485 u16 16) u64 64) u80 80),Z469⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z4921 u84 84),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z5978,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u124 Z3087 124),(R Z6638 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4254 u84 84),Z7742,(R Z587 u16 16)⟩,⟨Z1451,(R Z5083 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3390,(R Z6863 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7291 u64 64),(R u1 Z91 1)⟩,⟨Z992,Z4568,Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5313 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z3974 u72 72),(R (R (R Z7429 u16 16) u54 54) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨Z1172,(R (R Z4798 u72 72) u84 84),Z1172,Z1172⟩,⟨Z1857,Z5536,Z1857,Z1857⟩,⟨(R u103 Z2832 103),(R Z6506 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z499,(R Z4128 u84 84),(R Z7515 u108 108),Z499⟩,⟨Z1332,(R Z4951 u84 84),Z1332,Z1332⟩,⟨(R Z2159 u46 46),(R Z6012 u54 54),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z6716 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4296 u84 84),(R Z7786 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),Z5114,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z6208 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z6937 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,Z7318,(R u65 Z129 65)⟩,⟨Z1008,Z4676,Z1008,Z1008⟩,⟨(R Z1760 u102 102),(R Z5347 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2587 49),(R Z6384 u54 54),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3998 u72 72),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u103 Z342 103)⟩,⟨Z1198,(R Z4827 u72 72),Z1198,Z1198⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z5611,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨Z2946,(R Z6552 u54 54),Z2946,Z2946⟩⟩,⟨⟨Z525,Z4164,Z7572,Z525⟩,⟨(R u91 Z1388 91),Z4981,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2198,Z6054,Z2198,Z2198⟩,⟨(R u124 Z3296 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z722,Z4352,(R Z7830 u108 108),Z722⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5172,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,(R (R Z7053 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R (R Z7072 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z748 u16 16),Z4377,(R Z7841 u64 64),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5186,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2440,(R Z6266 u108 108),Z2440,Z2440⟩⟩,⟨⟨Z147,Z3763,Z7347,Z147⟩,⟨Z1065,Z4707,Z1065,Z1065⟩,⟨(R Z1786 u39 39),(R Z5372 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),Z6396,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4022 u72 72),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z347 u72 72)⟩,⟨Z1204,(R Z4837 u72 72),Z1204,Z1204⟩,⟨(R u103 Z2004 103),Z5646,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2975 124),(R Z6566 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u91 Z541 91),Z4170,Z7585,(R u91 Z541 91)⟩,⟨(R u91 Z1394 91),Z5006,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2212,Z6070,Z2212,Z2212⟩,⟨Z3317,(R (R Z6787 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7181 u108 108),(R u65 Z31 65)⟩,⟨Z883,Z4442,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5222,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R (R Z6301 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3830,(R (R Z7400 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1124,(R Z4753 u72 72),Z1124,Z1124⟩,⟨Z1823,Z5430,Z1823,Z1823⟩,⟨(R u124 Z2662 124),Z6434,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4054,(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z379 u16 16)⟩,⟨(R u56 Z1220 56),Z4904,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u38 Z2041 38),Z5842,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u124 Z3031 124),(R Z6612 u54 54),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z565,Z4226,(R (R Z7681 u54 54) u64 64),Z565⟩,⟨Z1427,Z5063,Z1427,Z1427⟩,⟨Z2255,Z6130,Z2255,Z2255⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z7212,(R u65 Z64 65)⟩,⟨Z936,Z4528,Z936,Z936⟩,⟨Z1641,Z5263,Z1641,Z1641⟩,⟨(R u113 Z2519 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3876,(R (R Z7417 u16 16) u80 80),Z261⟩,⟨Z1145,(R Z4778 u72 72),Z1145,Z1145⟩,⟨Z1839,Z5494,Z1839,Z1839⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6472,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z478,Z4099,Z7490,Z478⟩,⟨(R u93 Z1299 93),Z4927,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5988,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6650 u64 64) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z599,(R Z4270 u84 84),(R Z7752 u108 108),Z599⟩,⟨(R u29 Z1470 29),Z5092,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3399,(R Z6875 u54 54),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3725,(R (R Z7299 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z997,Z4649,Z997,Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5326 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6354,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,(R Z3980 u72 72),(R (R Z7435 u16 16) u80 80),Z302⟩,⟨Z1180,(R Z4806 u72 72),Z1180,Z1180⟩,⟨(R Z1868 u108 108),Z5566,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2850 56),Z6518,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z504,Z4136,(R Z7524 u108 108),Z504⟩,⟨Z1347,Z4960,Z1347,Z1347⟩,⟨Z2179,Z6022,Z2179,Z2179⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6757 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z671,Z4318,(R (R Z7802 u64 64) u108 108),Z671⟩,⟨(R u93 Z1493 93),Z5122,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6224,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3463,(R (R Z6944 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R (R Z7076 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z4382,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5198 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6278,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z160,Z3769,Z7367,Z160⟩,⟨(R u93 Z1082 93),(R (R Z4735 u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),(R Z5381 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z6404,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,(R Z4026 u72 72),(R (R (R Z7456 u16 16) u54 54) u80 80),Z359⟩,⟨(R u56 Z1208 56),(R Z4854 u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u103 Z2010 103),Z5716,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2988 124),(R Z6576 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z545,Z4187,(R (R Z7613 u54 54) u108 108),Z545⟩,⟨(R u91 Z1402 91),Z5016,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R Z2237 u108 108),Z6086,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3321,(R Z6799 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7190 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z904,Z4448,Z904,Z904⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5229,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2506 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3850,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z195 1)⟩,⟨Z1131,(R Z4758 u72 72),Z1131,Z1131⟩,⟨Z1827,Z5437,Z1827,Z1827⟩,⟨(R u49 Z2693 49),Z6444,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4062,(R (R Z7477 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4908,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u38 Z2045 38),Z5958,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6620,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z573,Z4231,(R Z7718 u54 54),Z573⟩,⟨(R (R Z1438 u27 27) u60 60),Z5072,(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R Z2266 u60 60),(R Z6142 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3357,(R Z6847 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,Z7245,(R u65 Z68 65)⟩,⟨(R Z962 u27 27),Z4535,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1653 u80 80),Z5276,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2524 49),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3880,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u38 Z265 38)⟩,⟨Z1154,(R (R Z4785 u72 72) u84 84),Z1154,Z1154⟩,⟨Z1845,Z5511,Z1845,Z1845⟩,⟨(R u56 Z2794 56),(R Z6492 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z488,Z4118,Z7498,Z488⟩,⟨Z1315,Z4936,Z1315,Z1315⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6666,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4286 u84 84),(R Z7775 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1475 29),Z5101,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z6190,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,Z6905,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R (R Z7305 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1001,Z4654,Z1001,Z1001⟩,⟨(R u38 Z1729 38),(R Z5333 u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2574,Z6362,Z2574,Z2574⟩⟩,⟨⟨Z314,(R (R Z3986 u72 72) u84 84),(R (R (R Z7439 u16 16) u54 54) u80 80),Z314⟩,⟨Z1184,(R Z4813 u72 72),Z1184,Z1184⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5580,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z6534,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z509,Z4146,(R Z7546 u108 108),Z509⟩,⟨Z1353,Z4968,Z1353,Z1353⟩,⟨(R Z2184 u108 108),Z6030,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3242,Z6768,Z3242,Z3242⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4341,(R (R Z7818 u54 54) u108 108),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1497 93),Z5142,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3488,(R Z6987 u54 54),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7082,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4418,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨(R Z2482 u108 108),Z6288,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z165,Z3794,(R Z7380 u108 108),Z165⟩,⟨Z1101,(R Z4740 u72 72),Z1101,Z1101⟩,⟨(R u103 Z1808 103),(R Z5407 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,(R Z4030 u72 72),(R (R (R Z7461 u16 16) u80 80) u108 108),Z366⟩,⟨Z1212,(R Z4863 u72 72),Z1212,Z1212⟩,⟨(R u103 Z2022 103),Z5738,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3016,Z6590,Z3016,Z3016⟩⟩,⟨⟨(R u91 Z550 91),Z4198,(R Z7622 u64 64),(R u91 Z550 91)⟩,⟨(R u91 Z1408 91),Z5042,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨Z3326,(R Z6811 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7194 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z927,Z4466,Z927,Z927⟩,⟨(R u93 Z1595 93),Z5237,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3856,(R (R Z7408 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1135,(R Z4767 u72 72),Z1135,Z1135⟩,⟨Z1831,Z5457,Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6452,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z4071,(R (R (R Z7481 u16 16) u54 54) u80 80),Z459⟩,⟨Z1254,Z4915,Z1254,Z1254⟩,⟨(R u56 Z2049 56),(R (R Z5972 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3080 124),(R Z6632 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z580,Z4250,(R Z7734 u108 108),Z580⟩,⟨(R u91 Z1445 91),(R Z5077 u84 84),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2303 45),Z6156,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3384,Z6857,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z7280,Z88⟩,⟨(R Z985 u84 84),Z4563,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1657 u80 80),Z5298,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3885,(R (R Z7426 u16 16) u80 80),Z290⟩,⟨Z1169,(R (R Z4792 u72 72) u84 84),Z1169,Z1169⟩,⟨Z1851,Z5520,Z1851,Z1851⟩,⟨(R u103 Z2829 103),Z6500,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z496,Z4123,(R Z7507 u54 54),Z496⟩,⟨Z1323,(R Z4942 u84 84),Z1323,Z1323⟩,⟨Z2156,(R Z6004 u108 108),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6694,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z618,(R Z4293 u84 84),(R (R Z7781 u64 64) u108 108),Z618⟩,⟨(R u93 Z1485 93),Z5108,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6200,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z6933 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7311,(R u65 Z126 65)⟩,⟨Z1005,Z4671,Z1005,Z1005⟩,⟨Z1753,(R Z5342 u84 84),Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R Z6374 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z326 u39 39),(R Z3991 u72 72),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z326 u39 39)⟩,⟨Z1193,(R Z4820 u72 72),Z1193,Z1193⟩,⟨(R u38 Z1928 38),Z5603,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2921 113),(R Z6542 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z513,Z4152,(R Z7556 u64 64),Z513⟩,⟨Z1357,Z4974,Z1357,Z1357⟩,⟨Z2189,(R (R Z6044 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3260,(R (R Z6779 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z719 u80 80),Z4349,(R (R Z7824 u54 54) u108 108),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z5151,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z6242,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,(R Z7022 u54 54),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3587,(R (R Z7157 u64 64) u108 108),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4427,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5215,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6294 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3823,(R Z7387 u64 64),Z182⟩,⟨(R Z1118 u54 54),(R Z4746 u72 72),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1819,Z5421,Z1819,Z1819⟩,⟨(R u56 Z2635 56),(R Z6422 u108 108),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4047 u72 72),(R (R Z7466 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R u56 Z1216 56),(R Z4888 u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2027 103),Z5773,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3026 124),(R Z6598 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z556,Z4211,(R Z7660 u108 108),Z556⟩,⟨(R u91 Z1412 91),Z5058,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2247,Z6114,Z2247,Z2247⟩,⟨Z3333,(R Z6828 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7199 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z931 u84 84),Z4515,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5246,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3868,(R (R Z7412 u16 16) u80 80),Z247⟩,⟨Z1140,(R Z4771 u72 72),Z1140,Z1140⟩,⟨Z1835,Z5468,Z1835,Z1835⟩,⟨(R (R Z2782 u120 120) u126 126),Z6464,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z471,Z4083,(R (R Z7486 u16 16) u80 80),Z471⟩,⟨(R u93 Z1286 93),Z4922,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u124 Z3089 124),(R Z6640 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4256 u84 84),(R Z7743 u54 54),(R Z588 u16 16)⟩,⟨(R u124 Z1452 124),(R Z5087 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3392,(R (R Z6864 u54 54) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R (R Z7293 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z993,Z4571,Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z3975 u72 72),(R (R Z7431 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨Z1173,(R Z4799 u72 72),Z1173,Z1173⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨(R u103 Z2833 103),(R Z6508 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z500,Z4130,Z7516,Z500⟩,⟨Z1335,Z4952,Z1335,Z1335⟩,⟨(R Z2161 u46 46),Z6014,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),Z6719,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4310 u84 84),Z7794,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z5116,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6210,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3456,(R (R Z6938 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7321,(R u65 Z130 65)⟩,⟨Z1009,Z4690,Z1009,Z1009⟩,⟨(R Z1761 u102 102),(R Z5351 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),Z6386,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,(R Z4006 u72 72),(R (R Z7447 u16 16) u80 80),Z343⟩,⟨Z1200,(R Z4828 u72 72),Z1200,Z1200⟩,⟨(R (R u38 Z1946 38) u46 46),Z5612,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u62 Z2952 62),Z6554,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z530,Z4165,Z7579,Z530⟩,⟨(R u91 Z1389 91),Z4986,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2199,Z6058,Z2199,Z2199⟩,⟨(R u124 Z3297 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z724,Z4366,(R (R Z7831 u64 64) u108 108),Z724⟩,⟨(R u29 Z1505 29),Z5173,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6254,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3503,(R (R Z7068 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38336 ok38336)
