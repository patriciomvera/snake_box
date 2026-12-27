import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 1130533264412213352) (lf 57349)) (node (lf 86441664369572614550798358) (lf 963857187447791646) (lf 1098992666072973344) (lf 86441664369572614550798358)) (node (lf 35737953443865) (lf 6420178592157042720796) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553853078) (lf 918839885556187200) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 8560081958509419560968) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 963875879145463872) (lf 7674674293757002055728) (lf 26940786663461)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 15101296848) (lf 1130494775330652172) (lf 15101296848) (lf 15101296848))) (node (node (lf 26939175837705) (lf 3211625) (lf 8781713105571002810380) (lf 26939175837705)) (node (lf 34637770711055) (lf 783713199668314128) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 954862082686615592) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 1130512368188047382) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118207768879239) (lf 734173610880778264) (lf 108861583835156) (lf 118207768879239)) (node (lf 93091568025198314593337380) (lf 112158508154896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407054862) (lf 7896026214343152943150) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9224480056519836713138) (lf 1130517867491098672) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 3375377) (lf 5534662808028219293704) (lf 1089541)) (node (lf 53328528793617) (lf 107215269134376) (lf 6789194542823244169252) (lf 53328528793617)) (node (lf 499763) (lf 6715389547731715719196) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 954875279644983372) (lf 1827019) (lf 1827019))) (node (node (lf 13624254603) (lf 3178821) (lf 129751499767816) (lf 13624254603)) (node (lf 31339370061833) (lf 112158508154947) (lf 107764488110136) (lf 31339370061833)) (node (lf 106115624304824) (lf 810734802667208734) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1130485979371716622) (lf 1990891) (lf 1990891))) (node (node (lf 14161191059) (lf 3375485) (lf 1044913185855111182) (lf 14161191059)) (node (lf 131403384938639) (lf 112155286634512) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 109959484866600) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 108862053597216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 954852741401444376) (lf 91269531746326) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 6420178589958019465240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223377) (lf 7084369478396991160372) (lf 6510223377) (lf 6510223377)) (node (lf 69826975031351) (lf 1130531062167699512) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 675614713043927048) (lf 13221601413)) (node (lf 1368227) (lf 864786790463569966) (lf 114360215797796) (lf 1368227)) (node (lf 1466539) (lf 810733703155580956) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 90170356359204) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093893) (lf 3490125) (lf 675616912067182604) (lf 112710479093893)) (node (lf 15772016811) (lf 123153758814275) (lf 114362363281476) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 7896107270340352737310) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1044920335231418382) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657349) (lf 89620666875920) (lf 107761669537806) (lf 86321931657349)) (node (lf 35737416622097) (lf 900815587817930768) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344237589254090412032012) (lf 7527082324569524437036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040935598) (lf 1130512369127571492) (lf 16040935598) (lf 16040935598))) (node (node (lf 101715094462601) (lf 810737553593761820) (lf 134150485868566) (lf 101715094462601)) (node (lf 93696104730989123407757334) (lf 7084333434206809341976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200348022960848916) (lf 8265060178308352278580) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16510779576) (lf 936857584546742342) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 6493992579054663139336) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 101166210285606) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 918820094346887196) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 10402988040) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938911367) (lf 3473751) (lf 6494001588452941152268) (lf 96217938911367)) (node (lf 130304007577765) (lf 83571339624464) (lf 129756331606096) (lf 130304007577765)) (node (lf 127008023060679) (lf 918828887084204072) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 1130504671472320532) (lf 7986798663) (lf 7986798663))) (node (node (lf 17044108140563) (lf 109964249595920) (lf 747678904554356756) (lf 17044108140563)) (node (lf 12886352046) (lf 900819985864507408) (lf 12886352046) (lf 12886352046)) (node (lf 8117504253868195217548) (lf 900814491930394668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893009) (lf 11141341222) (lf 893009) (lf 893009))) (node (node (lf 18143888187405) (lf 85770363232284) (lf 1071947978161569824) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 864774699795087384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 900819989488533558) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523849793) (lf 1130533262801600592) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1130537662458789992) (lf 1204357)) (node (lf 999886538786652302) (lf 86869740642334) (lf 16375513120) (lf 999886538786652302)) (node (lf 106115288719541) (lf 8264852999531353325596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 963875881829974080) (lf 1007709) (lf 1007709))) (node (node (lf 79791760605869320014209030) (lf 3506487) (lf 8707691939896383438856) (lf 79791760605869320014209030)) (node (lf 31339370061863) (lf 107215269625920) (lf 107763951239216) (lf 31339370061863)) (node (lf 12819292319) (lf 6641611579735509680158) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 882790748511567884) (lf 843843) (lf 843843))) (node (node (lf 26940249612297) (lf 3285391) (lf 675618011578810382) (lf 26940249612297)) (node (lf 91277957880799342247591950) (lf 900806791724777488) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455614661) (lf 900819985864507432) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 1044920335768289302) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 774708756306296856) (lf 130851816718356) (lf 100615985488007)) (node (lf 101716973740181) (lf 117656066375696) (lf 101716973740181) (lf 101716973740181)) (node (lf 663629) (lf 864786794288775214) (lf 663629) (lf 663629)) (node (lf 13724936101522781667380) (lf 1130531061630828592) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 4630585349) (lf 3490065) (lf 6789041405042750504968) (lf 4630585349)) (node (lf 53328528777241) (lf 10939760680) (lf 8781442902787499622436) (lf 53328528777241)) (node (lf 516139) (lf 7895981168451274506268) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1008918475173527628) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3342661) (lf 8707908112678497615880) (lf 1155085)) (node (lf 89462576903014139050622984) (lf 963886874261880899) (lf 8560226100085774745656) (lf 89462576903014139050622984)) (node (lf 565315) (lf 7527091324072197799966) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 747682759824424974) (lf 1990819) (lf 1990819))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 6789140487533087719438) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 8456044560) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 630859) (lf 112158642372648) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 127553751547936) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759301641) (lf 89620399243288) (lf 8781442895090918227990) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 711652312329994264) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034097864) (lf 7379562419573154644020) (lf 15034097864) (lf 15034097864)) (node (lf 16577880247) (lf 1107986673805738040) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1105927) (lf 3522847) (lf 82472499068936) (lf 1105927)) (node (lf 29140078370853) (lf 918829992434565166) (lf 134151425392676) (lf 29140078370853)) (node (lf 2056363) (lf 8265006121918684200988) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130480481410842632) (lf 15101305045) (lf 15101305045))) (node (node (lf 918820095354028164) (lf 3440975) (lf 747674506507845644) (lf 918820095354028164)) (node (lf 59926672416781) (lf 13087260796) (lf 130855037943876) (lf 59926672416781)) (node (lf 125907840344261) (lf 7896125284738862252062) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 1071941932995690510) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 86865915133968) (lf 8781587005880947834894) (lf 117108257235077)) (node (lf 26941055115281) (lf 1008901980485435408) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724082885) (lf 810742499382820908) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 1130534359360454692) (lf 909421) (lf 909421))) (node (node (lf 101165338640532) (lf 878307490923020316) (lf 828752495148040224) (lf 101165338640532)) (node (lf 105015777091751) (lf 7084360455804573614104) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 954862085505450036) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 1044943975603830854) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 8560027915313891016712) (lf 13355835527)) (node (lf 56628003282983) (lf 98964502765620) (lf 8707745999584586399782) (lf 56628003282983)) (node (lf 12685058205) (lf 963856090620674076) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 1130533257969762312) (lf 8523603999) (lf 8523603999))) (node (node (lf 95668115988618) (lf 3473755) (lf 8707655913298387664908) (lf 95668115988618)) (node (lf 130303739076749) (lf 783712100156669968) (lf 130857453863016) (lf 130303739076749)) (node (lf 1035937878814244998) (lf 94566456066088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 1130517865612050452) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 117660831105040) (lf 1062930883167911956) (lf 47832447000599)) (node (lf 12148170899) (lf 100064014286864) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 918828890439909420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860209) (lf 1130533259983028262) (lf 860209) (lf 860209))) (node (node (lf 85837127663781805736280076) (lf 810737553727979550) (lf 1062946276330831904) (lf 85837127663781805736280076)) (node (lf 9076653869361651826838) (lf 900803496814116888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 954863184882860086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024097) (lf 1130537660848177232) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1130537662727225452) (lf 1204359)) (node (lf 18144022470681) (lf 107212987940894) (lf 1071986461069115424) (lf 18144022470681)) (node (lf 12953526455) (lf 783712100156768284) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 918844283468480584) (lf 614427) (lf 614427))) (node (node (lf 83572078723204) (lf 3359035) (lf 8781532959386884407304) (lf 83572078723204)) (node (lf 57728185999399) (lf 918844280247222307) (lf 127555160834096) (lf 57728185999399)) (node (lf 4362543153) (lf 7527055295275178770462) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 1130517865075179532) (lf 1925349) (lf 1925349))) (node (node (lf 82209907429028706310520840) (lf 3277173) (lf 8559964868217642598414) (lf 82209907429028706310520840)) (node (lf 97318524510351) (lf 86869740339216) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614601) (lf 918839882200645672) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 90170355646496) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 819738699561877528) (lf 828744798566613014) (lf 6715326495144419672198)) (node (lf 103916265447589) (lf 8456732688) (lf 103916265447589) (lf 103916265447589)) (node (lf 794705) (lf 900815591442022446) (lf 794705) (lf 794705)) (node (lf 16443662517) (lf 1107982275759226928) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 8781289765007005958152) (lf 4630683653)) (node (lf 35736342700049) (lf 783720904101576748) (lf 8707691955289546227748) (lf 35736342700049)) (node (lf 1548467) (lf 7084333436405832597532) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1008922873085821012) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217707533) (lf 3375433) (lf 5534662810227242549260) (lf 42334217707533)) (node (lf 1400875) (lf 116556688949315) (lf 129754720993336) (lf 1400875)) (node (lf 1614019) (lf 7379562407478526738462) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 828747553117241358) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3383707) (lf 8781388847497343172622) (lf 46731190542357)) (node (lf 1450033) (lf 900814488306286608) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 117656200593448) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 138004682096672) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188937) (lf 711654507528044572) (lf 107762206408726) (lf 31338296188937)) (node (lf 65424767508503) (lf 819738698689347608) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 864790092823658548) (lf 16309199059) (lf 16309199059)) (node (lf 135805995245751) (lf 1130517868833275972) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 792708304429383688) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 95668451377198) (lf 8781713118765142343716) (lf 88255274414894044026257412)) (node (lf 4362575925) (lf 7822320292945868685340) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 747682759421771784) (lf 14832803997) (lf 14832803997))) (node (node (lf 918828892453707908) (lf 3375445) (lf 1044912086343483404) (lf 918828892453707908)) (node (lf 90673421184014633310388236) (lf 774702701744422928) (lf 9003074065242245660740) (lf 90673421184014633310388236)) (node (lf 8412670172896167502018) (lf 954849990877544478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1107970730014720014) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283269) (lf 94568939094032) (lf 135249460641806) (lf 117110136283269)) (node (lf 35737416572945) (lf 864790088797028368) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510062301381) (lf 819749698637578284) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944145) (lf 828753601303609382) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269787) (lf 954852741669879836) (lf 1062939679260966944) (lf 1269787)) (node (lf 135802102669479) (lf 810731504266543128) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1008905281033994292) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 1130534361642156102) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 7305658325498614562824) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 100066497888310) (lf 127554489745446) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 774706000279437342) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130481581190922252) (lf 1843297) (lf 1843297))) (node (node (lf 18143082831885) (lf 3375457) (lf 108861046964236) (lf 18143082831885)) (node (lf 8707709976289488486540) (lf 900805692213133328) (lf 135255768875116) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 900815587817930792) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1071941933398343700) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 8322048016) (lf 9002749779680795328532) (lf 84023517546404981246148614)) (node (lf 8929043885775664726162) (lf 105561572507664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449698375) (lf 1008900882853265452) (lf 7449698375) (lf 7449698375)) (node (lf 7986913395) (lf 1130538757541249062) (lf 7986913395) (lf 7986913395))) (node (node (lf 990878240020267148) (lf 864777994370547742) (lf 1062950674377408544) (lf 990878240020267148)) (node (lf 31339772813353) (lf 954846692342661144) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 1008906380411404342) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 16846225512) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 76974940848136) (lf 1335435)) (node (lf 18144022437905) (lf 107214061027368) (lf 7305658340891777351716) (lf 18144022437905)) (node (lf 12416622745) (lf 954848888546983964) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 963880279876485192) (lf 1810635) (lf 1810635))) (node (node (lf 109961364447366) (lf 3350935) (lf 8560226073697495678984) (lf 109961364447366)) (node (lf 57727649128485) (lf 109959619084355) (lf 135251742343216) (lf 57727649128485)) (node (lf 106115691389105) (lf 783713205037154334) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1071941932861472780) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3342711) (lf 792711602964267022) (lf 1543675923)) (node (lf 131403519221927) (lf 98959536488464) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 105561572507688) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 138000520839200) (lf 8389500973) (lf 8389500973))) (node (node (lf 7896026205551489900678) (lf 900803493190197272) (lf 1071939182068498454) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 7379400274593406222360) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 963865986225324078) (lf 53331750395921) (lf 53331750395921)) (node (lf 1103514964915290292) (lf 1130517868027969592) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 81372987424776) (lf 11074084997)) (node (lf 87045020344130017658339344) (lf 94568939749420) (lf 107763145932836) (lf 87045020344130017658339344)) (node (lf 1564851) (lf 7084360458003596869660) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1008923972731666518) (lf 8389402717) (lf 8389402717))) (node (node (lf 95118293049483) (lf 3375437) (lf 8781289767206029213708) (lf 95118293049483)) (node (lf 11745468587) (lf 117660831432790) (lf 8707908139066776682552) (lf 11745468587)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 891797947900542990) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190675) (lf 3506559) (lf 8707655914397899292686) (lf 99516071190675)) (node (lf 3288719405) (lf 94566456066064) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 7084333445201925619756) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 1130500274499485732) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330428900450345598984) (lf 774708756574732316) (lf 114359276273686) (lf 10330428900450345598984)) (node (lf 93694038668630720082395158) (lf 83571205537816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 7896107282434980642868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577798329) (lf 1130531062973005892) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 1044909887320227848) (lf 4764917767)) (node (lf 810742502000967812) (lf 819754099167117364) (lf 8560081975002093977638) (lf 810742502000967812)) (node (lf 8389107765) (lf 900805695837372444) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 828747552714588168) (lf 794719) (lf 794719))) (node (node (lf 3154255887) (lf 3539285) (lf 90169349013516) (lf 3154255887)) (node (lf 97318390292621) (lf 900803493189845008) (lf 130855172161606) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 1008893186406088734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 747682760227078164) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230218758660702340) (lf 98966985670672) (lf 675621310113693716) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 1008905279020367888) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 864785694911365164) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 891803996086911014) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302683) (lf 89620667662364) (lf 936839987327189024) (lf 1302683)) (node (lf 135801968418967) (lf 819738703521300504) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 864791192335286326) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800687) (lf 13959913552) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 22541666230281) (lf 3506479) (lf 8707610875103090622472) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 900825483422752832) (lf 135251071254566) (lf 1035927981531652258)) (node (lf 8523341879) (lf 864777994169024542) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 85221546655756) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26940249612303) (lf 3514795) (lf 130851279847436) (lf 26940249612303)) (node (lf 26941189316623) (lf 85770228695056) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453641) (lf 819754091852234792) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 792718756635082774) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301511) (lf 8456265744) (lf 8781442893991406600212) (lf 87421443301511)) (node (lf 31339638464533) (lf 1008916274136809488) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 7084360467899201519662) (lf 7449665551) (lf 7449665551)) (node (lf 16443662515) (lf 1130511270421233712) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 918823944785068062) (lf 13288128544) (lf 1302559)) (node (lf 31339772715033) (lf 1008889887871205400) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951430) (lf 900825486912454720) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227907) (lf 16846274670) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 1071984265065775208) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 1008895937332641822) (lf 15570108448) (lf 86441664369572614550798350)) (node (lf 11511025036863824265240) (lf 7084261378811794538524) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 954868682440998976) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 8781442887394336833544) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 1008913531800387648) (lf 101166881374256) (lf 31338833174565)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 792718755963994124) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3260777) (lf 9076870017950147264524) (lf 44531361882121)) (node (lf 61026049777679) (lf 810734797835190288) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 98964368425000) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 936833944711200790) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782161559) (lf 711652308504789016) (lf 114359142055956) (lf 118209782161559)) (node (lf 93091568025198314593337364) (lf 112158642372624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407022094) (lf 8264961095818015064110) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2007157) (lf 11812429872) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 3408145) (lf 639585916024897544) (lf 872488965)) (node (lf 53330676293663) (lf 112155286634531) (lf 96768029491236) (lf 53330676293663)) (node (lf 499755) (lf 7084324429206577840156) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 963882478765523020) (lf 2056415) (lf 2056415))) (node (node (lf 11476787339) (lf 3195205) (lf 130851011411976) (lf 11476787339)) (node (lf 57728186064937) (lf 112163273277516) (lf 108863999754296) (lf 57728186064937)) (node (lf 106115624304816) (lf 810734802801426462) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 85221680873486) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3391869) (lf 1062927584633028622) (lf 12013723795)) (node (lf 131404458745999) (lf 116553870016528) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044945627757707400) (lf 109959619084328) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 114359611818016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759301653) (lf 89620399226904) (lf 7674638250666331865110) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 7084261376612771282968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 8264961099116549947444) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798700558169410289718) (lf 1130533261190987832) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 6124994647185017716744) (lf 11074183301)) (node (lf 1400995) (lf 900815587817930787) (lf 127554355527716) (lf 1400995)) (node (lf 1466523) (lf 7084369465202851627036) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 96767426125872) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835717) (lf 3539277) (lf 82472767504396) (lf 112711552835717)) (node (lf 1417261) (lf 123158389571680) (lf 8707800059272789360708) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 900806795214782494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130531059349127182) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339658901) (lf 85766403489808) (lf 108861181181966) (lf 99516339658901)) (node (lf 4362477615) (lf 918829986595848208) (lf 4362477615) (lf 4362477615)) (node (lf 100344827885064449117683724) (lf 7822230229749414133804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040902830) (lf 11007123492) (lf 16040902830) (lf 16040902830))) (node (node (lf 101715094446217) (lf 819744752848519196) (lf 8781695096670051434518) (lf 101715094446217)) (node (lf 101717107957927) (lf 783709906368053272) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879316) (lf 918833288352202804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135256306679992) (lf 1130517868967493702) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355786375) (lf 3375401) (lf 6789140484234552836104) (lf 13355786375)) (node (lf 1368103) (lf 1008905283517022260) (lf 8560118003799113007142) (lf 1368103)) (node (lf 12953559213) (lf 7896161312436369653788) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 16845438984) (lf 6376054815) (lf 6376054815))) (node (node (lf 783713206178758790) (lf 3490135) (lf 8707610877302113878028) (lf 783713206178758790)) (node (lf 103915728511117) (lf 711654505045000208) (lf 130855843250256) (lf 103915728511117)) (node (lf 127008023044231) (lf 963864884028997672) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 891797948303196180) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238247673875) (lf 112163272884240) (lf 828743699054985236) (lf 30238247673875)) (node (lf 12886352044) (lf 918834384642424848) (lf 12886352044) (lf 12886352044)) (node (lf 8707800064226900869260) (lf 7896125292435443646508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892977) (lf 16845684774) (lf 892977) (lf 892977))) (node (node (lf 85835946946058649289785356) (lf 107212853723164) (lf 828759092217905184) (lf 85835946946058649289785356)) (node (lf 9076653869361651925158) (lf 7822320290746845429784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 7896125297933001785398) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040481) (lf 1071971070926241872) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1108013062084804712) (lf 1335429)) (node (lf 999903581552459926) (lf 107212987924510) (lf 16509747232) (lf 999903581552459926)) (node (lf 101717107974297) (lf 711654511353249820) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 1008911877969543232) (lf 778323) (lf 778323))) (node (node (lf 79791760605869320014209028) (lf 3178809) (lf 8781478916191355863048) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 105564056043584) (lf 108863462883376) (lf 26940786663433)) (node (lf 12819226783) (lf 6715398556030482104350) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 891797947766325260) (lf 942187) (lf 942187))) (node (node (lf 44533509398537) (lf 3375473) (lf 6493929531958414721038) (lf 44533509398537)) (node (lf 91277957943850287122169870) (lf 918821190502694928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147973) (lf 963870381587218472) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1130531059885998102) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 810737553325326360) (lf 135249863294996) (lf 118208171532423)) (node (lf 99517816152213) (lf 117656200593424) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 864786794422992942) (lf 5436448785) (lf 5436448785)) (node (lf 13724904574675183108148) (lf 1130533260654116912) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 78074452492296) (lf 2483134469)) (node (lf 35736342732817) (lf 13087244328) (lf 7305739405685070168100) (lf 35736342732817)) (node (lf 417835) (lf 774704906136551452) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 112158642765900) (lf 1728667) (lf 1728667))) (node (node (lf 24740957888523) (lf 3162439) (lf 8781695088973470040072) (lf 24740957888523)) (node (lf 89464347790445215167578120) (lf 116559172304980) (lf 8707800052675719594040) (lf 89464347790445215167578120)) (node (lf 581699) (lf 7896026205547059920926) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130494775464869902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3506557) (lf 7305649321597894688782) (lf 1220629)) (node (lf 8781505959783715651726) (lf 783720896249823248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 116556554731560) (lf 15772262603) (lf 15772262603)) (node (lf 130307833036972) (lf 138004279394336) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 18143619751945) (lf 83571339976728) (lf 7305739397988488773654) (lf 18143619751945)) (node (lf 1499191) (lf 711652312464211992) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 7527136372163099492404) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781975) (lf 891820488761327684) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1006706695) (lf 3277089) (lf 8781325793804024987656) (lf 1006706695)) (node (lf 55528894341157) (lf 918841538044854318) (lf 135250937036836) (lf 55528894341157)) (node (lf 2056347) (lf 864776898684125212) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 85221278220296) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828891447050372) (lf 3457359) (lf 792710503452639244) (lf 918828891447050372)) (node (lf 59926403915789) (lf 702645106632753168) (lf 134153572876356) (lf 59926403915789)) (node (lf 112713432342661) (lf 918821193724297246) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1071934784895041550) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136316053) (lf 107212987154448) (lf 127552879132686) (lf 117110136316053)) (node (lf 3288703017) (lf 95665833492496) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323595) (lf 7379517379178834346028) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976913) (lf 1107975678689460260) (lf 7449976913) (lf 7449976913))) (node (node (lf 828746454143238280) (lf 900805692213452828) (lf 891802890870751264) (lf 828746454143238280)) (node (lf 105015777091735) (lf 7379508360984463310872) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319253) (lf 963869284625989684) (lf 134704470319253) (lf 134704470319253)) (node (lf 1040507) (lf 1130531063107223622) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3440941) (lf 8707601867903835865096) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 864791188510081078) (lf 108862791794726) (lf 88858040197222780681601030)) (node (lf 12684992669) (lf 1008892086760243228) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1071941932593037320) (lf 15101321431) (lf 15101321431))) (node (node (lf 95668115988614) (lf 3490139) (lf 8781442889593360089100) (lf 95668115988614)) (node (lf 6936768500368374268044) (lf 810733698323546128) (lf 135255500439656) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 810743593928343592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 10403086356) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327059) (lf 123156241842192) (lf 1071938082556870676) (lf 30238650327059)) (node (lf 16308936883) (lf 900825483422728208) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 954857687458938924) (lf 7449747527) (lf 7449747527)) (node (lf 7047094321) (lf 1071947981182058534) (lf 7047094321) (lf 7047094321))) (node (node (lf 85837127663780156267462668) (lf 810734798842003486) (lf 1071953475719790624) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 918817895189413912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 954863185017077814) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1024065) (lf 1107999867945271376) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1108016360619688046) (lf 1335431)) (node (lf 18144022470673) (lf 94568939094056) (lf 6494001601647080685604) (lf 18144022470673)) (node (lf 12416639129) (lf 810733698323644444) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 954873080487510088) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900803497552822404) (lf 3391803) (lf 108860778528776) (lf 900803497552822404)) (node (lf 57727112241161) (lf 918844288233209928) (lf 129754184122416) (lf 57727112241161)) (node (lf 4362543137) (lf 7822203200455068467230) (lf 4362543137) (lf 4362543137)) (node (lf 1990885) (lf 10403020812) (lf 1990885) (lf 1990885))) (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 8781325797102559870990) (lf 82209907429036952849072140)) (node (lf 131403519221931) (lf 86869874556944) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147913) (lf 963875879145439272) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 91269867290656) (lf 8389501035) (lf 8389501035))) (node (node (lf 7895918115861830975622) (lf 864780748853870616) (lf 10066591766) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 5829873772398985314328) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223377) (lf 918829989951537198) (lf 6510223377) (lf 6510223377)) (node (lf 16443547861) (lf 891813891691561016) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 666607513789169672) (lf 4630814725)) (node (lf 53328528744465) (lf 810742501865848876) (lf 8781478931584518651940) (lf 53328528744465)) (node (lf 1548459) (lf 7895990175650529263644) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1008922873220038740) (lf 1810525) (lf 1810525))) (node (node (lf 42334217805837) (lf 3408201) (lf 639588115048153100) (lf 42334217805837)) (node (lf 3154485291) (lf 117658683932758) (lf 130854232637496) (lf 3154485291)) (node (lf 1630403) (lf 7527136360068471586846) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130504671069667342) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801155093) (lf 3408255) (lf 6789149494732342476814) (lf 46732801155093)) (node (lf 26941189365801) (lf 918828887084204048) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928551710789) (lf 123153624596520) (lf 59928551710789) (lf 59928551710789)) (node (lf 1040495) (lf 747687708499165220) (lf 1040495) (lf 1040495))) (node (node (lf 84626873552489231146975240) (lf 878288799225069596) (lf 8560172038198548529174) (lf 84626873552489231146975240)) (node (lf 30239992635415) (lf 864774695634141208) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 864790092957876276) (lf 14295916691) (lf 14295916691)) (node (lf 1112522164304265398) (lf 13154607172) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 828737101985218568) (lf 1543626759)) (node (lf 99517413499013) (lf 107214061666350) (lf 9003074047650059616292) (lf 99517413499013)) (node (lf 4362575901) (lf 7896107269240841109532) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1130494775062216712) (lf 14832738461) (lf 14832738461))) (node (node (lf 1171471) (lf 3391829) (lf 1062926485121400844) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 783709901133381648) (lf 114362497499206) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 963857189998084126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1130538755930636302) (lf 15369543845) (lf 15369543845))) (node (node (lf 6641530511650192507012) (lf 94562496643088) (lf 8707908115977032499214) (lf 6641530511650192507012)) (node (lf 4362477609) (lf 900818886352863248) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323589) (lf 7379562415175108132908) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 1130504672680280102) (lf 7449944113) (lf 7449944113))) (node (node (lf 237595) (lf 954848888547205148) (lf 1071946878649925664) (lf 237595)) (node (lf 135802102669463) (lf 7084369463003828371480) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 98964503232564) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 1130537660177088582) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3408175) (lf 7674593206973476683784) (lf 1122313)) (node (lf 100617059360903) (lf 100063880175670) (lf 129753513033766) (lf 100617059360903)) (node (lf 4362592287) (lf 783713199668396062) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 1130484879725854732) (lf 6510223393) (lf 6510223393))) (node (node (lf 26939175854093) (lf 3408225) (lf 114358605185036) (lf 26939175854093)) (node (lf 8707709974640019669132) (lf 918820090991050768) (lf 134156391448686) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 954858784151683112) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 137998775877654) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 13087244304) (lf 6494001592850987663380) (lf 87421443301523)) (node (lf 1482805) (lf 918844280247222288) (lf 1482805) (lf 1482805)) (node (lf 5033746447) (lf 1008900882987483180) (lf 5033746447) (lf 5033746447)) (node (lf 7852679251) (lf 828759098861748272) (lf 7852679251) (lf 7852679251))) (node (node (lf 990895282651873428) (lf 878307491057238046) (lf 1071957873766367264) (lf 990895282651873428)) (node (lf 31339772813337) (lf 963853891463200792) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 1008906380545622070) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 15838961772) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 3162383) (lf 8559919828922833928200) (lf 1597579)) (node (lf 35736342749209) (lf 98966985670696) (lf 91270471270436) (lf 35736342749209)) (node (lf 12953526425) (lf 963856087935942684) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1008916276016054344) (lf 2056413) (lf 2056413))) (node (node (lf 109961364447364) (lf 3375425) (lf 8707800026287440527368) (lf 109961364447364)) (node (lf 31338833158153) (lf 109964250038344) (lf 8707908134668730171440) (lf 31338833158153)) (node (lf 106115557171377) (lf 6715425577628246376478) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 1130534357749841932) (lf 1990887) (lf 1990887))) (node (node (lf 5570224147) (lf 3449251) (lf 828740400520101902) (lf 5570224147)) (node (lf 105015240155279) (lf 100059182333968) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 918844280247222312) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 138001057775648) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551422750854) (lf 918823944382414872) (lf 7305649325995941199894) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 8264843990133075312664) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448785) (lf 1008901982364893230) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 12349300792) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 8707529810309797806088) (lf 13221568645)) (node (lf 303139) (lf 107213927448620) (lf 8707745998485074772004) (lf 303139)) (node (lf 1564843) (lf 7379508363183486566428) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 117656200904790) (lf 6510321693) (lf 6510321693))) (node (node (lf 112710479093899) (lf 3391821) (lf 666609712812425228) (lf 112710479093899)) (node (lf 11611234443) (lf 123156242071648) (lf 8781695115361749106744) (lf 11611234443)) (node (lf 46734412161093) (lf 864777998195752990) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1130512367651176462) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235091) (lf 3539327) (lf 8781442890692871716878) (lf 117108257235091)) (node (lf 35737416622121) (lf 810743593928343568) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162573) (lf 7379481350381815316524) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040935654) (lf 828752501791981604) (lf 16040935654) (lf 16040935654))) (node (node (lf 10330428900450345582600) (lf 878296495806578716) (lf 127553416003606) (lf 10330428900450345582600)) (node (lf 93696104730989123407855654) (lf 83571339755544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 900818889842688052) (lf 1744981) (lf 1744981)) (node (lf 16443580601) (lf 1130533261996294212) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 1062924286098145288) (lf 4765048839)) (node (lf 1026919682631049378) (lf 864790095440904244) (lf 8707655927592038826022) (lf 1026919682631049378)) (node (lf 4094009373) (lf 7822338307344378200092) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 1130504670667014152) (lf 8523620447) (lf 8523620447))) (node (node (lf 3154370575) (lf 3359063) (lf 8707601870102859120652) (lf 3154370575)) (node (lf 95119232770189) (lf 954846689523597328) (lf 134153707094086) (lf 95119232770189)) (node (lf 1630279) (lf 86869875327006) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957683957892) (lf 105564055535632) (lf 6789077440436839301140) (lf 7822230220957683957892)) (node (lf 105564995961004) (lf 98964368424976) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 7527172396562072010796) (lf 130306960629957) (lf 130306960629957)) (node (lf 893033) (lf 1130512369261789222) (lf 893033) (lf 893033))) (node (node (lf 1269907) (lf 85770229014556) (lf 11140382752) (lf 1269907)) (node (lf 105015642742935) (lf 7379562404179991855128) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 864791192469504054) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 115457101795695841518534718) (lf 16846028880) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40133852274697) (lf 3522863) (lf 6789194527430081380360) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 900827140743299136) (lf 8707908129171172032550) (lf 1035923583015338118)) (node (lf 4228243487) (lf 86869740421150) (lf 4228243487) (lf 4228243487)) (node (lf 15101313244) (lf 137998104789004) (lf 15101313244) (lf 15101313244))) (node (node (lf 44532435656719) (lf 3162467) (lf 135249326424076) (lf 44532435656719)) (node (lf 61026184060967) (lf 85770362912784) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259986953) (lf 864790088797028392) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 828747553654112278) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985504407) (lf 13087260688) (lf 101165002326036) (lf 100615985504407)) (node (lf 64325255864357) (lf 109959484866576) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 7822230230848925761582) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880275) (lf 891809493645049904) (lf 16577880275) (lf 16577880275))) (node (node (lf 18144022421519) (lf 918821190502998046) (lf 1062958370958917664) (lf 18144022421519)) (node (lf 35737953542185) (lf 83571340443672) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 900825487046672448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293443) (lf 16375832692) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1130534363923857512) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 1008913529518686238) (lf 15838576672) (lf 86441664369572064459407374)) (node (lf 11511056563710617518104) (lf 7526983236581629083676) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778333) (lf 954868682575216704) (lf 778333) (lf 778333))) (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 101164197019656) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 105564056027200) (lf 8560118009296671146032) (lf 22542605918217)) (node (lf 12953575583) (lf 774706005648179230) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1130500272888872972) (lf 942181) (lf 942181))) (node (node (lf 26940249612301) (lf 3309929) (lf 81373390077966) (lf 26940249612301)) (node (lf 91276186993368266130636814) (lf 819741997224149008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12101424440460528091144) (lf 98964502642728) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241481) (lf 10403102742) (lf 15638241481) (lf 15638241481))) (node (node (lf 118208171532435) (lf 89620398538776) (lf 127553281785876) (lf 118208171532435)) (node (lf 93091568025196665124454420) (lf 116556554731536) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 819750798014988334) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 16845766704) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 3440913) (lf 6051171642093026263048) (lf 1409359877)) (node (lf 18143888220177) (lf 112163272884264) (lf 8560081973902582349860) (lf 18143888220177)) (node (lf 1007677) (lf 7379472334386467536924) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 963882478899740748) (lf 1826971) (lf 1826971))) (node (node (lf 13624270987) (lf 3227973) (lf 134149546344456) (lf 13624270987)) (node (lf 57727649128457) (lf 112158642372675) (lf 8560181064089500958776) (lf 57727649128457)) (node (lf 106115624272048) (lf 7084369466302363254814) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 137998239006734) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3416479) (lf 1071934784021987342) (lf 14161207443)) (node (lf 7010555477762724118670) (lf 117653515862032) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747592) (lf 954875276826345512) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233612) (lf 1269792) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 18143619768329) (lf 83571205759000) (lf 96767089967126) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 7379409281792660979736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027423944) (lf 819754096549871668) (lf 14027423944) (lf 14027423944)) (node (lf 113039213249465437307715638) (lf 1071957876786708536) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 6789077433839769534472) (lf 13221666949)) (node (lf 1466531) (lf 900815593925050414) (lf 129753378816036) (lf 1466531)) (node (lf 2056371) (lf 7527091322972686172188) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 130852286586990) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552966797) (lf 3359055) (lf 8781325796003048243212) (lf 112711552966797)) (node (lf 26941055082509) (lf 10939777148) (lf 127556503011396) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 900806795349000222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1130533258372415502) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525703317) (lf 107212852920336) (lf 8781541969884674048014) (lf 117108525703317)) (node (lf 3288719377) (lf 954858784151683088) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 8264952087519248678956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 1044925283906158628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 828746454143238280) (lf 864780749122306076) (lf 747687700647411744) (lf 828746454143238280)) (node (lf 101717107957911) (lf 783709906502271000) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 918833288486420532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16510681272) (lf 13288824902) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 10134610055) (lf 3424553) (lf 7305649318299359805448) (lf 10134610055)) (node (lf 30239724216359) (lf 98966986260532) (lf 8707691956389057855526) (lf 30239724216359)) (node (lf 12953559197) (lf 954848891231698972) (lf 12953559197) (lf 12953559197)) (node (lf 1040479) (lf 1044920334828765192) (lf 1040479) (lf 1040479))) (node (node (lf 86871016292486) (lf 3359067) (lf 6789194529629104635916) (lf 86871016292486)) (node (lf 130304007577741) (lf 85764591550480) (lf 135253889826896) (lf 130304007577741)) (node (lf 1035945575462789314) (lf 1008900880973791272) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 1130512368053829652) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650343447) (lf 116553870237712) (lf 936830091722489876) (lf 30238650343447)) (node (lf 3691421747) (lf 1008906378532012048) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 8265060173910305767468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 1044926383417786406) (lf 7315529777) (lf 7315529777))) (node (node (lf 85837127537679366701088780) (lf 89620801191966) (lf 11811553312) (lf 85837127537679366701088780)) (node (lf 9076653869361651925142) (lf 8265042148516679974936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 918834387863830582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1040449) (lf 1130534362313244752) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1130538761970434152) (lf 1597573)) (node (lf 999903581552459918) (lf 89620801896478) (lf 1062977062656868384) (lf 999903581552459918)) (node (lf 12416639157) (lf 711654511487467548) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 1008911878103760960) (lf 778315) (lf 778315))) (node (node (lf 110511187370119) (lf 3211577) (lf 107761266884616) (lf 110511187370119)) (node (lf 57727649128487) (lf 105561572532288) (lf 114361021104176) (lf 57727649128487)) (node (lf 1581121) (lf 7084333437505344225310) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130512367516958732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82208726765350394861289480) (lf 3408241) (lf 6789077437138304417806) (lf 82208726765350394861289480)) (node (lf 91277957943850287122137102) (lf 954849988058529808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 110514274869385) (lf 100064014286888) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1071941933532561430) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782210711) (lf 810731500307120152) (lf 738672804677025814) (lf 118209782210711)) (node (lf 134702322573477) (lf 123153624596496) (lf 134702322573477) (lf 134702322573477)) (node (lf 663625) (lf 7896107279136445759534) (lf 663625) (lf 663625)) (node (lf 13724936101521842143284) (lf 1071953478740197424) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 8559928836122088685576) (lf 4630618117)) (node (lf 53328528777233) (lf 10939777064) (lf 101166076067876) (lf 53328528777233)) (node (lf 94905178124558540946620442) (lf 774704906270769180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 963886876812034132) (lf 2056395) (lf 2056395))) (node (node (lf 24740957921293) (lf 3211591) (lf 8781713103371979554824) (lf 24740957921293)) (node (lf 89464347826477860678582280) (lf 116556554731587) (lf 8781587028970692018232) (lf 89464347826477860678582280)) (node (lf 614467) (lf 819742001921966110) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 792718756098211854) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3539325) (lf 90169483231246) (lf 46731190509587)) (node (lf 8781505959783715618958) (lf 810742494416699408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 116556688949288) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 138004547862560) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31338296188949) (lf 107212585287704) (lf 101165136543766) (lf 31338296188949)) (node (lf 31339772698647) (lf 774702701744554008) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 7822284277342989189172) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1130512371275055172) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 738665108095631368) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 954858784151855150) (lf 8707908128071660404772) (lf 88255274378863047984037892)) (node (lf 9224227824150015983770) (lf 864776898818342940) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 738675560167014408) (lf 15101304989) (lf 15101304989))) (node (node (lf 918828892453707914) (lf 3490127) (lf 828739301008474124) (lf 918828892453707914)) (node (lf 90671650296583557193433100) (lf 711652306021711888) (lf 135253084520516) (lf 90671650296583557193433100)) (node (lf 125908377247941) (lf 918821193858514974) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1130534357884059662) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 10939072528) (lf 129751902421006) (lf 99516339626117)) (node (lf 35737416605713) (lf 95665967710224) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 7527091331768779194412) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976881) (lf 792724804284579878) (lf 7449976881) (lf 7449976881))) (node (node (lf 101165338640520) (lf 918820090991370268) (lf 11006148640) (lf 101165338640520)) (node (lf 135802505339063) (lf 8264952076524132401176) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 963869284760207412) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007731) (lf 1130533262130511942) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 6494001586253917896712) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 900819985864613942) (lf 114360350015526) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 1008892086894460956) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130534357481406472) (lf 15101321375) (lf 15101321375))) (node (node (lf 783713206178758790) (lf 3539291) (lf 8707691942095406694412) (lf 783713206178758790)) (node (lf 8707709976289488486564) (lf 819740897712504848) (lf 130857722298476) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 819750793317302312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 16845537300) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371475) (lf 123151745310736) (lf 1098959680723746836) (lf 47830836371475)) (node (lf 12282388627) (lf 1008911876090232848) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 963864886579478572) (lf 5436399631) (lf 5436399631)) (node (lf 663601) (lf 1130534359494672422) (lf 663601) (lf 663601))) (node (node (lf 103914386137229) (lf 819741998096760862) (lf 12348489760) (lf 103914386137229)) (node (lf 1515577) (lf 918817895323631640) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 963870384137617462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389402689) (lf 1130538760359821392) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1130538762373087342) (lf 1597575)) (node (lf 35736342749213) (lf 107213926793256) (lf 6789149506826970382372) (lf 35736342749213)) (node (lf 106115288703129) (lf 864776894657396764) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 954873080621727816) (lf 1827037) (lf 1827037))) (node (node (lf 109960357789828) (lf 3473723) (lf 8560181037701221892104) (lf 109960357789828)) (node (lf 31339370061861) (lf 954873077803057219) (lf 130853695766576) (lf 31339370061861)) (node (lf 4362477601) (lf 7895990176750040891422) (lf 4362477601) (lf 4362477601)) (node (lf 1876163) (lf 1044920335097200652) (lf 1876163) (lf 1876163))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 738668406630514702) (lf 82209907429036952849072136)) (node (lf 105015240155303) (lf 94560953106448) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 1008911876090232872) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 137999849668640) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026205551489900690) (lf 864774695835664408) (lf 1044917583901622294) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 6346382606463792283672) (lf 101716973625493) (lf 101716973625493)) (node (lf 663569) (lf 954858786970566702) (lf 663569) (lf 663569)) (node (lf 16443547829) (lf 1130512370469748792) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 6493920521460625080328) (lf 9463472261)) (node (lf 53330676293657) (lf 918841537910636588) (lf 9076626836764408348708) (lf 53330676293657)) (node (lf 1548443) (lf 783712105391308828) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 116556689277012) (lf 6510321749) (lf 6510321749))) (node (node (lf 80999653353768227677749252) (lf 3424585) (lf 78074720927756) (lf 80999653353768227677749252)) (node (lf 3154468875) (lf 117656066375747) (lf 134152767569976) (lf 3154468875)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 882790748645785614) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 3441023) (lf 8781397854696597929998) (lf 46732801187861)) (node (lf 35737416622125) (lf 954857684640038928) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 123153758814248) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 1130494776941264932) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330320810210796666888) (lf 89620666974236) (lf 8707745990788493377558) (lf 10330320810210796666888)) (node (lf 65424633258007) (lf 900803493189976088) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309215443) (lf 7527172400960118521908) (lf 16309215443) (lf 16309215443)) (node (lf 16577896681) (lf 16845930564) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 936823494652723208) (lf 2617368583)) (node (lf 125906229502117) (lf 95668451393582) (lf 6789194543922755797030) (lf 125906229502117)) (node (lf 4094074925) (lf 8265042150715703230492) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 792718755695558664) (lf 1826911) (lf 1826911))) (node (node (lf 25840603766799) (lf 3424597) (lf 1071933684510359564) (lf 25840603766799)) (node (lf 90673421238059478307602444) (lf 810731499300257808) (lf 127556637229126) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 963857190132301854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1130485979774369812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822122132367603810436) (lf 95668450738192) (lf 8781695092272004923406) (lf 7822122132367603810436)) (node (lf 3288670225) (lf 918833285130780688) (lf 3288670225) (lf 3288670225)) (node (lf 114912724033677) (lf 8265006130714777223212) (lf 114912724033677) (lf 114912724033677)) (node (lf 909393) (lf 882796796832153638) (lf 909393) (lf 909393))) (node (node (lf 253979) (lf 963856087936163868) (lf 792724797103849504) (lf 253979)) (node (lf 100617327796375) (lf 8264961083723387158552) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 7896071254737473241142) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566573) (lf 1107994370387132486) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 40133852209159) (lf 3440943) (lf 91268592222216) (lf 40133852209159)) (node (lf 127005875364007) (lf 100066497904694) (lf 130853024677926) (lf 127005875364007)) (node (lf 4228309039) (lf 810734797835272222) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600452128) (lf 698140415009931276) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 18143082831881) (lf 3440993) (lf 127552744914956) (lf 18143082831881)) (node (lf 8707709976289488437388) (lf 954848888546885648) (lf 135255903092846) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 1008901980485435432) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 738675561106538518) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 8456003600) (lf 91269397528596) (lf 100615582834835)) (node (lf 31339638579237) (lf 954873077803057168) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449862215) (lf 94566456721452) (lf 7449862215) (lf 7449862215)) (node (lf 16577896691) (lf 1130504673351368752) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873420) (lf 900806791725080606) (lf 936856480001851424) (lf 990895282651873420)) (node (lf 35737953558569) (lf 963853891597418520) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068487) (lf 100064014860342) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 16846258284) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 8707493781512778776584) (lf 1335443)) (node (lf 53328528793625) (lf 100059182333987) (lf 8560036937906308562980) (lf 53328528793625)) (node (lf 864792845495992472) (lf 85770228793372) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 1008916276150272072) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3408193) (lf 8781587002582412951560) (lf 1006739467)) (node (lf 57728185999397) (lf 954875282128011340) (lf 8781713125362212110384) (lf 57728185999397)) (node (lf 869299194305118384) (lf 7084360459103108497438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 698139315632504846) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3187075) (lf 936826793187606542) (lf 10134659219)) (node (lf 131404458762415) (lf 105557411561488) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044949476249747652) (lf 954873077803057192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792233005) (lf 107762541953056) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 918817891968114712) (lf 90170020102166) (lf 1253401)) (node (lf 134702859460773) (lf 702645113075236888) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223433) (lf 1008901982499110958) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 16845832248) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 8781316786604770230280) (lf 10000375941)) (node (lf 319523) (lf 107213927465004) (lf 108862657576996) (lf 319523)) (node (lf 1564827) (lf 7527082315773431414812) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 123153759043680) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835723) (lf 3440973) (lf 81373255860236) (lf 112711552835723)) (node (lf 15772000427) (lf 123158389555296) (lf 8781713129760258621496) (lf 15772000427)) (node (lf 55531042086981) (lf 864777998329970718) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 936833944174329870) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626131) (lf 89620398407696) (lf 101164599672846) (lf 99516339626131)) (node (lf 26941189333009) (lf 819750793317302288) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928551661581) (lf 783720901618548780) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 882795697320525860) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84122774184073) (lf 783715955829489692) (lf 129752439291926) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 774702707113295896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 900818889976905780) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779624) (lf 1071964473856475204) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 1071931485487104008) (lf 9597689991)) (node (lf 1026915284114751620) (lf 900818886352986164) (lf 8781442903887011250214) (lf 1026915284114751620)) (node (lf 8389107757) (lf 7896125283639350624284) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1130512367248523272) (lf 6510338079) (lf 6510338079))) (node (node (lf 81604190059559036492267526) (lf 3408215) (lf 8781388846397831544844) (lf 81604190059559036492267526)) (node (lf 103915728511141) (lf 1008889885857349648) (lf 135253218738246) (lf 103915728511141)) (node (lf 5839069255) (lf 783720896249823272) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 792718756500865044) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957885309060) (lf 105557613084688) (lf 82473304375316) (lf 7822230220957885309060)) (node (lf 11879694508) (lf 98964502642704) (lf 11879694508) (lf 11879694508)) (node (lf 130305886822541) (lf 7896107278036934131756) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 936839992360697894) (lf 7315726417) (lf 7315726417))) (node (node (lf 1269899) (lf 107212853706780) (lf 1044926379994693664) (lf 1269899)) (node (lf 135802505322663) (lf 8265006119719660945432) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653250196) (lf 7896107283534492270646) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1040509) (lf 1044949473161969744) (lf 1040509) (lf 1040509)))) (node (node (node (lf 40134926016521) (lf 3375413) (lf 7674638242969750470664) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 918839882200670272) (lf 8781695105466144456742) (lf 1035927981061849222)) (node (lf 8523341871) (lf 86869874638878) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 738675560435449868) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44533509398543) (lf 3309923) (lf 8707908114877520871436) (lf 44533509398543)) (node (lf 61026184060943) (lf 86864103194640) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874309) (lf 900818886352863272) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1130511268676403222) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 734172511369134104) (lf 8707691946493453205524) (lf 118208171548823)) (node (lf 64324987297813) (lf 109959619084304) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588385046542) (lf 810743598760230958) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577880243) (lf 1130512369932877872) (lf 16577880243) (lf 16577880243))) (node (node (lf 86440483642843358226989070) (lf 918841536971112478) (lf 13959299104) (lf 86440483642843358226989070)) (node (lf 35737953542169) (lf 711654505716105244) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951382) (lf 8265060184905422045248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3318163) (lf 16510050422) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1138821) (lf 3547567) (lf 1099005862830047336) (lf 1138821)) (node (lf 855771350710796430) (lf 89620801880094) (lf 15972810784) (lf 855771350710796430)) (node (lf 11511056563710483300376) (lf 7822131141761518780444) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 963875881695756352) (lf 761931) (lf 761931))) (node (node (lf 79791760605869319544422404) (lf 3473719) (lf 8560117987306438590472) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 105561438314560) (lf 8707691961886615994416) (lf 57727112241189)) (node (lf 12819292335) (lf 774706005782396958) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1130504670935449612) (lf 827459) (lf 827459))) (node (node (lf 44533509398541) (lf 3244397) (lf 8781316789903305113614) (lf 44533509398541)) (node (lf 91277957943850287122169894) (lf 864777994168942608) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12101532530700077023240) (lf 864791188308672552) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108541542600) (lf 16845553686) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782145171) (lf 107212584583192) (lf 129752305074196) (lf 118209782145171)) (node (lf 101716973740197) (lf 116556688949264) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 8265006131814288850990) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798452) (lf 1044931880975925296) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 6124958618387998687240) (lf 2483101701)) (node (lf 35736342732825) (lf 117660831105064) (lf 8707655926492527198244) (lf 35736342732825)) (node (lf 516147) (lf 7527046286976412385308) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1008918475039309900) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 135249057988616) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 112163273293900) (lf 114361557975096) (lf 57728185999369)) (node (lf 106115490054320) (lf 7379517371482252951582) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990851) (lf 738675560569667598) (lf 1990851) (lf 1990851))) (node (node (lf 14161436819) (lf 3441021) (lf 1107963581577822222) (lf 14161436819)) (node (lf 8781505959783715651750) (lf 8321826832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249731208) (lf 112158508154920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307833233580) (lf 2056224) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 31338296188951) (lf 107212585271320) (lf 8560081966206000955414) (lf 31338296188951)) (node (lf 9002839869819446395028) (lf 8264852997332330070040) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034097868) (lf 819754096684089396) (lf 15034097868) (lf 15034097868)) (node (lf 16577880279) (lf 1130534360702631992) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 7305586267904576503816) (lf 13221798021)) (node (lf 1351717) (lf 900815587818102830) (lf 130852890460196) (lf 1351717)) (node (lf 1400987) (lf 7527136358968959959068) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 698134917183275016) (lf 8389369885) (lf 8389369885))) (node (node (lf 774704907278172292) (lf 3408207) (lf 738667307118886924) (lf 774704907278172292)) (node (lf 59926672416805) (lf 8456732739) (lf 129755526299716) (lf 59926672416805)) (node (lf 117111747322053) (lf 7822338308443889827870) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 1071934784021946382) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190661) (lf 89620801110032) (lf 114358739402766) (lf 99516071190661)) (node (lf 35737416605737) (lf 963865983540641808) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939109294114897932) (lf 810742499248603180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976937) (lf 1071946881670430756) (lf 7449976937) (lf 7449976937))) (node (node (lf 84122707067016) (lf 864776894858919964) (lf 792723697592205344) (lf 84122707067016)) (node (lf 135802102669491) (lf 6715425574329711493144) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 954862085371232308) (lf 134704470319301) (lf 134704470319301)) (node (lf 16376463544) (lf 16845946950) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 90169080578056) (lf 11208351879)) (node (lf 25841275035655) (lf 98966986276916) (lf 7305793449980110340134) (lf 25841275035655)) (node (lf 12685058221) (lf 963856090486456348) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 1130531058946473992) (lf 778271) (lf 778271))) (node (node (lf 95667109314694) (lf 3391835) (lf 96766418878476) (lf 95667109314694)) (node (lf 103915460010125) (lf 774704900767711248) (lf 129757942218856) (lf 103915460010125)) (node (lf 963880284776317062) (lf 94566321848360) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 936833944576983060) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836387863) (lf 117658683621392) (lf 9932374036) (lf 47830836387863)) (node (lf 12282405043) (lf 100063880069136) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 918828890305691692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860241) (lf 1130531060959739942) (lf 860241) (lf 860241))) (node (node (lf 85837127663781805736280084) (lf 107212987236382) (lf 1044931877552914464) (lf 85837127663781805736280084)) (node (lf 9076626847213796245654) (lf 900803496679899160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 918834387998048310) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523620417) (lf 1098992668690514000) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1130534364192292972) (lf 1138823)) (node (lf 8191210140077751713934) (lf 86869874860062) (lf 1071984262045827104) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 774704900767809564) (lf 106115288719513) (lf 106115288719513)) (node (lf 778267) (lf 105561572999232) (lf 778267) (lf 778267))) (node (node (lf 110511187370117) (lf 3277113) (lf 8707745983091911983112) (lf 110511187370117)) (node (lf 31338833174537) (lf 107215269642304) (lf 8560226095687728234544) (lf 31338833174537)) (node (lf 35737953509409) (lf 7379481342685233922078) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892581) (lf 936833944040112140) (lf 1892581) (lf 1892581))) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 82472901722126) (lf 82209907356971112272592904)) (node (lf 97318524510375) (lf 1008893184392282128) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035271) (lf 900825483422728232) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 1130534358420930582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145159) (lf 819744752580083736) (lf 792716001010778134) (lf 118209782145159)) (node (lf 134702322573461) (lf 123153758814224) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 900815591307804718) (lf 5436416017) (lf 5436416017)) (node (lf 16443662549) (lf 1130534360165761072) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 8707502788712033533960) (lf 2483200005)) (node (lf 53330676293661) (lf 13087260712) (lf 8560118002699601379364) (lf 53330676293661)) (node (lf 1564861) (lf 6641611578635998052380) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 963886876946251860) (lf 1663131) (lf 1663131))) (node (node (lf 42333143965709) (lf 3293511) (lf 9003074032256896827400) (lf 42333143965709)) (node (lf 89464347826477860678565896) (lf 116561319788628) (lf 127555697705016) (lf 89464347826477860678565896)) (node (lf 680003) (lf 819742002056183838) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1130500273023090702) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3359103) (lf 8560027918612425900046) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 864785690750451728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 117656066375720) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307430383788) (lf 130852286480416) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 31337759285257) (lf 734173611149213724) (lf 8781478923887937257494) (lf 31337759285257)) (node (lf 65424767508519) (lf 810731499300388888) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 8265006135112823734324) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 936856485035114564) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 747672307484590088) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 954870335063883822) (lf 8781695104366632828964) (lf 88255274414891845003001860)) (node (lf 1548349) (lf 7527172387765978988572) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1130493675550572552) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980775231620) (lf 3539279) (lf 9395503116) (lf 7527046286980775231620)) (node (lf 90673421238059478307651620) (lf 83565568262160) (lf 8707908145663846449220) (lf 90673421238059478307651620)) (node (lf 117111747289221) (lf 954849990743326750) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1098963530759962638) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136348821) (lf 13086556176) (lf 130851414065166) (lf 117110136348821)) (node (lf 3288702993) (lf 819754091852234768) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 819749698503360556) (lf 112713566560397) (lf 112713566560397)) (node (lf 909417) (lf 1130500274633703462) (lf 909417) (lf 909417))) (node (node (lf 101165338624136) (lf 918841536836894748) (lf 1044925280483049504) (lf 101165338624136)) (node (lf 101717107859607) (lf 810731504132325400) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1008905280899776564) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 1071965573368102982) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13356032135) (lf 3506477) (lf 6789149491433807593480) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 954863182198366262) (lf 8560226090190170095654) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 85770363699228) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111))) (node (node (lf 9346855575561) (lf 3318163) (lf 107761535320076) (lf 9346855575561)) (node (lf 8707655931444491223180) (lf 864776894657298448) (lf 134156257230956) (lf 8707655931444491223180)) (node (lf 1646665) (lf 864786790262095912) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1044920335634071572) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 10939760656) (lf 90169885884436) (lf 47832447049751)) (node (lf 16308953267) (lf 105561438289936) (lf 16308953267) (lf 16308953267)) (node (lf 7449747471) (lf 963864886713696300) (lf 7449747471) (lf 7449747471)) (node (lf 13577299093589848621104) (lf 1107976778201088038) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 846763051944411276) (lf 864780749256523806) (lf 1044936275599491104) (lf 846763051944411276)) (node (lf 35737953558581) (lf 954846692208443416) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 963870384271835190) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 794689) (lf 15570526312) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1204363) (lf 3260685) (lf 630578716770140168) (lf 1204363)) (node (lf 53328528793629) (lf 95660598951971) (lf 7231871364596804927524) (lf 53328528793629)) (node (lf 12953526453) (lf 918820090991149084) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 963880279742267464) (lf 1810643) (lf 1810643))) (node (node (lf 900803497552822404) (lf 3522875) (lf 114358336749576) (lf 900803497552822404)) (node (lf 26940786647049) (lf 109964250021960) (lf 134152230699056) (lf 26940786647049)) (node (lf 96716463925156082222497824) (lf 783713204902936606) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876131) (lf 1130531059214909452) (lf 1876131) (lf 1876131))) (node (node (lf 82209907429036952849055752) (lf 3309943) (lf 747675606019473422) (lf 82209907429036952849055752)) (node (lf 97318524477583) (lf 95660598951952) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 105561438289960) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501005) (lf 96767425511456) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026202252887867526) (lf 900809545872900120) (lf 1062931982679539734) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 7084252369413516525592) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 963865986091106350) (lf 5436448841) (lf 5436448841)) (node (lf 16443416757) (lf 936849887965347896) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 6789068426640514777096) (lf 10000343173)) (node (lf 53330676293649) (lf 954857689941966892) (lf 7305793448880598712356) (lf 53330676293649)) (node (lf 2056381) (lf 783712105525526556) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1008923972597448790) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 8707502790911056789516) (lf 81000834017446539126980612)) (node (lf 7181033515) (lf 117656200593475) (lf 135252279214136) (lf 7181033515)) (node (lf 1728707) (lf 7896071241543333707806) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1130511268139532302) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657363) (lf 3473791) (lf 96766553096206) (lf 86321931657363)) (node (lf 26941189365777) (lf 94566321848336) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162629) (lf 8456732712) (lf 59928820162629) (lf 59928820162629)) (node (lf 909359) (lf 792723704772952100) (lf 909359) (lf 909359))) (node (node (lf 10330428900450345598996) (lf 107212853018652) (lf 108861718052886) (lf 10330428900450345598996)) (node (lf 65424633159703) (lf 918817891967893528) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 7822320306140008218676) (lf 14430134419) (lf 14430134419)) (node (lf 16577896633) (lf 1044942876092203076) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 9127067656) (lf 2617434119)) (node (lf 125906229436549) (lf 107214061682734) (lf 96768163708966) (lf 125906229436549)) (node (lf 4094074909) (lf 900805695703154716) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1130500272620437512) (lf 6510338135) (lf 6510338135))) (node (node (lf 2080514063) (lf 3473749) (lf 6789140486433576091660) (lf 2080514063)) (node (lf 97318390292645) (lf 864774695634010128) (lf 129755660517446) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 1008893186271871006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 738675560972320788) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309074) (lf 107214061027344) (lf 8781713106670514438158) (lf 7822230220957885309074)) (node (lf 4362477585) (lf 954862082686615568) (lf 4362477585) (lf 4362477585)) (node (lf 130306960662733) (lf 864785694777147436) (lf 130306960662733) (lf 130306960662733)) (node (lf 909361) (lf 1130511269750145062) (lf 909361) (lf 909361))) (node (node (lf 1286299) (lf 1008895937198424092) (lf 828753594659684384) (lf 1286299)) (node (lf 135801968418983) (lf 819738703387082776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 8265006136212335362102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852565098911132447113276) (lf 1130538759688732742) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 40133852209157) (lf 3457327) (lf 8560036922513145774088) (lf 40133852209157)) (node (lf 819750800901554310) (lf 100064014393398) (lf 134151559610406) (lf 819750800901554310)) (node (lf 4228309023) (lf 819741997224230942) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1130485979237498892) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26939175854089) (lf 3473761) (lf 129751768203276) (lf 26939175854089)) (node (lf 1433647) (lf 1008892084880637968) (lf 135256305746036) (lf 1433647)) (node (lf 57729796874311) (lf 95665967710248) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 747682760361295894) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 10939777040) (lf 9002758786880050085908) (lf 118207768879251)) (node (lf 31339638579221) (lf 963880277192015888) (lf 31339638579221) (lf 31339638579221)) (node (lf 6375923727) (lf 6715425586424339398702) (lf 6375923727) (lf 6375923727)) (node (lf 16443662547) (lf 882802294390292528) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414155484147122316) (lf 900827138461597726) (lf 13153894432) (lf 8117414155484147122316)) (node (lf 35737953558553) (lf 1008889887736987672) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 8265042170506912530496) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 15973179502) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 8781280757807751200776) (lf 7158066364012550996100)) (node (lf 35736342749201) (lf 100066497314856) (lf 8707610890496253411364) (lf 35736342749201)) (node (lf 516157) (lf 85770363011100) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 109959619510344) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3547567) (lf 127552476479496) (lf 9597722763)) (node (lf 57727112224777) (lf 954875276826345539) (lf 7305793459875714990136) (lf 57727112224777)) (node (lf 869299194305118384) (lf 7379508364282998194206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 698140415144149006) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3219847) (lf 9529720846) (lf 12013707411)) (node (lf 131403519221903) (lf 109955994943504) (lf 131403519221903) (lf 131403519221903)) (node (lf 936859236700815496) (lf 963880277192015912) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016824868412175078228012) (lf 138001863180320) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 18143619768341) (lf 918841536568459288) (lf 7305658333195195957270) (lf 18143619768341)) (node (lf 134702322458773) (lf 702645113209454616) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436416017) (lf 95665968349230) (lf 5436416017) (lf 5436416017)) (node (lf 69826975260727) (lf 1044936279022436408) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 9002677715489687502856) (lf 11074117765)) (node (lf 1351843) (lf 810743601377476654) (lf 8560181053094384680996) (lf 1351843)) (node (lf 2056383) (lf 7896017197248293535772) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 85221547401228) (lf 8389369941) (lf 8389369941))) (node (node (lf 95118293049477) (lf 3457357) (lf 8707529812508821061644) (lf 95118293049477)) (node (lf 11745452171) (lf 123156242088032) (lf 108864805060676) (lf 11745452171)) (node (lf 46734412128261) (lf 7822320294045380313118) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 10403037198) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283283) (lf 85764256006160) (lf 8781478919489890746382) (lf 117110136283283)) (node (lf 3288719401) (lf 864786790262095888) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114947140) (lf 7084360466799689891884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 891802896575283236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462613) (lf 878297595318222876) (lf 130851950936086) (lf 101715094462613)) (node (lf 93696104703966975552176150) (lf 774702707247513624) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262509879364) (lf 7822338320538517733428) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135256306679992) (lf 1130534361507938372) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 6125057697579801018376) (lf 10134560903)) (node (lf 1026919682161262724) (lf 918833290969448500) (lf 7674674288259443916838) (lf 1026919682161262724)) (node (lf 8389107741) (lf 918820094212669468) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 1130517864806744072) (lf 778327) (lf 778327))) (node (node (lf 96217938911371) (lf 3424599) (lf 9076536751577721241612) (lf 96217938911371)) (node (lf 97318390243469) (lf 83571205406736) (lf 127557308317776) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 864785690750451752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 828747553519894548) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 107215269134352) (lf 738671705165398036) (lf 1237015)) (node (lf 105564995961004) (lf 864791188308672528) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132676) (lf 900814491796176940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726385) (lf 1130517866820010022) (lf 7315726385) (lf 7315726385))) (node (node (lf 1286173) (lf 89620667678748) (lf 1062940778772611104) (lf 1286173)) (node (lf 135801968320663) (lf 864774699660869656) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 900819989354315830) (lf 1761367) (lf 1761367)) (node (lf 8523849825) (lf 1130531063778312272) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 96766150443016) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 918841539252813888) (lf 9003074048749571244070) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 7379472335485979164702) (lf 8523341855) (lf 8523341855)) (node (lf 15101313232) (lf 747682759690207244) (lf 15101313232) (lf 15101313232))) (node (node (lf 18143082815497) (lf 3178857) (lf 8781695091172493295628) (lf 18143082815497)) (node (lf 25841409253391) (lf 774706000279355408) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 918833285130780712) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 891797948437413910) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615582834823) (lf 702645109250031640) (lf 8781478922788425629716) (lf 100615582834823)) (node (lf 93089501971846011145191444) (lf 1008918473160097808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920481182422974478) (lf 810743598894448686) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16309182643) (lf 936845489918836784) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664234464075638292494) (lf 954849988058832926) (lf 1062963868517138464) (lf 86441664234464075638292494)) (node (lf 31339638497305) (lf 6346391615862070296604) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108003719927611542) (lf 918839885421969472) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 16846340214) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p34303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f4a1b485b85ee1d0240fc0dd10b6245440f543b801200140c85439800a064aa1bc6dd00ae09ba272c4b309c920ae484882a875301a427443a7875210c41d354358c9250ce335867891c701bc471543182fa19bc2fe542f8b46508aa16d42d0fda1f9c69b542d9a661f8469a542ba3da06660d79166832b06640088194a85308fc01f825897a70ffc1f883fb17a5509e8b391ed0346464aa12c11d02a5508e32486788e5f005c05d931e8e571cbc348872aa84324a4436c90f10d9507e0f8811d263d507636d8700a8370acc18545c98b9218c2a0cc70b0e790f3604f80c6878f0f341e3844ca82f121c1f05413823a064a956c59528254aae95492ad0e8e4aaaa0ac8bb124a231aa09c0d90e6e4522a08d2e325be1d1c970540f890a1282126c23b00560b2c126540d823a0562a05c09f01cd502604f80e2a80f027c065427f8dee09fa2a3c4830a8d4ef607382bb013e0bca5cdc4b10c92192c26c493b8fd22f7a340d3bd173519fe34086150cfd225e49d842d113e225a604c3bd174f24d4442c91b11092e6e6048b9b04262e9a604c219044a30220fac1d703e92e5e241873c82bb057411b8233045a2e5a5d1c66d0cf12e4e5d18231043e08ac5c94ba3a80e2e5c1098ba2a80f08641128c02a80b027c064540383ba075c06445b18b621e02a00c09f01c94ffe12182bb003d4ff65668acb042e2b729fdc3af04dd4fe6241849ca7ef004c3554911921224429fac36708994fce21a844705d54fc60228154a7df090437986aaa7db1d0c40453cb80ba4f2a9f5c085109f213c9f4c91f101523fe3a188fea7cf004400b80e4a7cb0ae419253e386b21cf29f0c92711ab246c46a53df8d561f443bd8630a7bb085457e44c38952130a455c91d11554f6e9ed93dd23ba0a048e753dd85320a348e253dba38e479c14391d4a7b318743178560a7af0ebc68453d5847609329e9c05f0125456e0d581a50362456a9e8cacd042a2b5a9e7c3250e7d4f367948eef0356067c732805f1e111dde3e88776911712a435984fd09851dde3bb8630805f0de435a802f049d21662018859123a222a9e5c2b90146038a9e4c11d02a90346105848b0e810336066800701a14f1e2cc8221022523ee24488faa78b193c2638560a787075423b816504014f060ea847b01b6080a105c1d90415151e15c83590655150e2a186070a8d17a62f4880110854efe3ee8cd8a77b08cc116822117254eee5fb87dd17f131262538e0d0fba382a253c7e50fd638f20aec15d173608ac5ee415d844a08c4624415782ae00240ae44a5847e00e4368839704bd026e253842f0949026604d800501311fde02284d28feb000c3fb87f4a7731c34297454d8142153406553b780da4eda9a1c359268520c648d8830a76f12cc2fb86f509d94ed636284d0a7671b1c38353b18d6a09329d7c24104f5173612085cca75b090437c827a8b9b0f3c13e45c78b8e173431853ab84821bb413d53a9815a33a29d3c36f08994e963278564a7471e5c3e153a186ce0f8a9cfc04502b122369c8888c911f24244474277848209da9cec4b1047e011c00f539b8b5e18c22adc6cb0ab61342489c50b27151ff63fe8912a7333b347648630a72f4e4448053958da6011c26a539391de229a9c8c91f109d4e3e1f78baea71b143c9c5c6eb270d215e08f844c8fff1ffc42b40a783ba029a18ac315061e11329c4c0a501c9139e25984e6a70f12cc274537d89664df29bac38d0da21de43cc483fa6ea20fa9c2c57d2707200c42253818e161cea9bfc8c512414df637c84e8a6f71bdc13e53798b4619e2982c64d26094dde23581f2a6eb24c447853738276052400f41f38ca207ca9b8c64f0ba94dbe37a936d896613b29b5c4b30df213b29afc1d726bd4da612086f904fd4d9e23284a2a6cb192c2d18560902b245440a535d83ae4d72462c9311189241e48a8906a6c7192c2b05361923e228a471c6f904f9236e49888da919720a447948039006232a434c92510d1237e47c88e29003200446f488991c623e4444535f8ca64d7623281f4a6b7229c4778854a60f194c98353599102246c41b53098d1a4c2445053579146247c480535583b2077407253538e161c9a9a8c8811236249a9a7c2b9064d4d3634d86a10e754d2e34786910e754d2641d892aa68f01e4828534596fa084c662534388c612729a0c41526154cfe1f5933d88820cba99dc0c103e94ce6121824508994cde15c82f0a66b216448e88a0a66710cc197533180ba025400380e4a65f019407248359006209c0894829924a20d2402c805105121fe492887ea65b12d425b8630a65716b42f440c38186094c17953298e320b4a993c367264b0ae4233844ca647074c32381e6a64311a40a192fc9613036c584531f83ea07c4234815891f707640bd820a90f71b3c26b4743923a21623a0c7410d321d0a075c737224903a6074800f01d5201e403887a8fe71fcc47d868ca63b05fc0e6531b926e21de4878876a633052c0e44871926221c298bc11d003d08360ec820ca62b16bc2eb4923924a248a989c05d01c94c4644d930f926220fa986c939108f23e4423492f926224ba985c46109394c2648e88faa60f075c062930588d607d241dc80510754c0e0e980ad03d24c0608992ff906a249441141f383ae05140f952fd83ae07ca97dc52b0abd4be638784470c61) (ReplayFast.packedGroup 6 0x5062896c61f0ba937768968ddd296a44bc289923ca99b0b0c1ae512fa25e533a898d34d0f6544bea6680632482536c897875129ae44c2a6ec3c5032d536e03192410ade4db43789246a9b3120c25054d78de24db2a6ac6490ba9534e3248630a9a31acc380413f827e04a2358c6b10e01528e01694a29bbb15b49204cc18d761312653cca7198205946ee4ca782d2059c65354cfa25e1d9c92054cda48215b43b3923ea99700ec36284d4a993122c10354c788ca4bf2a5ad4b5225953162f1924aa96b52c4a5a9240a987018404a54c184821bcc13e801f297f0db409453b1a76248bc90a828d244152f63108678a977018499d54b988260f9aa5bc66d041152d62b6923ca967174443d54b180c6139aa57c06325f152b63768706a95714b40534f419e7e3d04318533f890e4cfa9dcc5390985153e3608706814302842a793b880ab015417c86dd04d9493e3b58759249d22be45786b8a94714e444547758f8e1dd43e2547f80be0252a23c489288319b4106543d8c9a07c2a0fc61f0bad4ec69d89225051248729d8c2910546484a99dc319265b1bcc9d753298d66507298fc673189131561098c54a6071be427552f98dd613aa092d32d0249203e27d880e9263075ca0f492583ae4c7a48fc45b2605022e027808a8dc3016437049158522245248ec7d325f1246e22e9328923312c4a51490f806a0242484c05d012123f6025947e91f3013ca2348ef89625102476c05b123123ae255943c91d308ec9d84199836206620f3c1d303cd07f60ea81fc84070754101489f8ca64cea3ebc7c90fad094611d8250849f08ec12741e983a607a20f5c1d303d5078e0e981e283cb074c0f244c189521302102c1d5040908060ea820083ff07540ff4271847a09c2135c23d04d5137e25584de84db08f413647db8f961f6a424c89f109120f644f883c912b23e444a48cd91f22332460c8f911811fee47787fa903323bc40c48bf921e22fa45bc90f116d209e4878826916b246c45a488192362202432c91b10c9224e49288928ff324943fc48bb924a22ea472c93111c9220e4988882909724244254813923e204a3f8c91d0fe11a3647e868c8c2723b430948e791d2184a472c8e50c25225647586129127239c309442d912a10b23fcc8930859000e3fc80028fe31fc400147fb8ff6000aa54c6a10e4d518e0eb9462a94f1bc427254518c9a2e8a35cc05b28a10ea625983a88b631f442d8424d8d7209329dcc4b527714f0633393c0805f0a7401747f789621fda9a1c4832685156e258855aa76b12c49da45cd80d61732a52c6ed27654c160eb93048253076c09447818fa21e0213cc24104f114be25a852e83df075c0f741f183ae07c20fbc1d703ed098611f826084bf08fc12f425b847e096a12ec23f04b9134e25884d289b312c426c470f8fa61c3a275c4b309d50dc612283708b7312dc2dc4259847e0962104c1d90411083e0ec820e840f076410344d589621352268c4b109a14dee035937aa8ef1bd4a3b544f80d6513aa2fc06728bd4da60379368a72b12c49ca54a38aaa1352a50c5af0bf1527e0b9801e91ff1dd43d942f580be0242137c6dd047a23fc137427b80c2090418b827a85df0bbc21982f4a93b14349c3549b80c64db2a4cc063012913b625984eca92f054ca4ac017018d524e3789386a9231c2c39243938d960e4aa47c361264a0d8a993c487264d5236379873aa917018446954898a5a15921e1c3c30899521e030809091ff23fc380545b8122001c073537b84820f7c9bd43d184820f4437b82788e5f194c39748d38482516a3bbc92511a504963bb8631024a16e2a42c06f26d5173e09086308b93173c2e444c589521312a41c23d04dd5206077808484ff01ac12083df04fd238e12088e28c0308f430048e3879e238aa3fc6dd288d51f6358941ca8b71bdca2d547b9146021a1eec5f507b951e637584ef270d51de259806d0bee13aaa3ac64f0bad51ce37584e98966018c27454718dce1c1a202c48f08091e2e35d85bd0f15022e14783af10b2022a40dc91d103522464988891085951be189844ca88f08f41459446a8db1b04044486189661bac28984e88f4b090447147a38f461e94430546b8f5e0f9a2eec1bd012d17662ec86170bb951a601b8090a8cf00dc04a54658f5e17fa26bc4b109ad518e32881f0a8c3189c31085f8914f1104192439389620104453438987260e24226408b847a022a984c709261105c608c8170a8bf0c5c9d5545d8d3a1a7c00f544b85ee039a48cc4ab076e50f4a2888afa89622ba48bc4b30d82010428588a78aba13521eec5f10c610f5e1eb83dd0899226628587068f4b226448c46e18dc212aca1e85e3115e1e94477891684fb090413e47fd8ffa229a276c7af09d94fee451808281171b8c9fd40898e161ca2000c0890002022aa2dc3d104f9516625480290989515e4148840a7d30b0422648a3a7d2228aa2ac1ed02b5514e11e86e3076e09baa28c23d0dca09baa27c6ed0b99511e17c826c922b1b741d6891511fe511aa26c2e305b21132a25c8ef10bd5126310855ea88f1abc380460185f609b22ffc5ff0c3e1802a22c06f26f9510e2d785fca8831dd436786aa90f712c443d543f876e2452a1ec6e10bc6137a407d41d00a2241404383e991de203a1f3c3e708720fa2a1bc035280d00be11d802e922b)) (q (ReplayFast.packedGroup 6 0x1e84986562b88c21054250562980ce09dab12c14303dd5716ae28e1d9c3e1fa470e56238d9a097289fc3f1227d565e23d87370cce14a406d9596ab270c2cac98580ab3b116cace8785107a24b4b0555cf81b644eaae6c46109414c360b787db261a0812210d6132b9e08642108b1e96c358741854421ab8e584cae7821916620d2cb0995cf0432573423295b92c462d8423281f52c4a4bf409580a907f20594b04842116822d4cb13c48310eb105c250442188ee0acc132842110e9589638c8b7a90eb036c182442190e621d443488852c1a10841dc5623843a08643268b78ac4301ac13b560988aa0d941f8824906fe582416a55cdab9a584ab0fc6cd04b545f6099917cab9b573410c821115e158764238878ac371194adc561988c2467ab0bd60b269207aab0ac6492b3d584e66296118fba330ab07c41b29b15836159833905a5582e38e86430fad5826440886aac0f04ac2e045458a521512a0bc273282d571eae38cc32b8e1f746625605839200d4a3f56038d96135a44ac895125558064058082abff189c2b255fdabf237e2afdc5290a7d57e63ee8dfaabef052c2eb55f38c9a57caafac7170a7d57ce98292fd007a02e409b801eabe3221442155ef8c9a4bf2af6c067065557ae2d98128abd30a1492c48d9907a2362ae1c6672b85579e17595e18d9a097aae3d5c72bc24d14ae98c58abcb118caf1c41b0941578670e822116f9571eae395c498ab3154110821715e1315662a8b78ab8b1f8cae255df82860e92ad2c46306b25692aeec5af0bf5576e13283baab8f574cae082132b8d57662948580a97b52f42b255d782960e92ac5c6932b15575620d809aaba74c1cae8c5a50cfd573eae58be8ab9b2e641098ad8ab971f745f3488790ee221aae4c64d2b8f1f7462b55c58fba386aae1c0db040957063ee8b7aab7f4e0c2c051318dde44c2adec48108221272addc66d11f510b61b28265085a21dc18348978f961e841b28896ab73120420884a0ab6f1bd427245e181b6199c3e587390b02231c46788031126212449b82050bc21f6aadac0a9048e0baaad9c66702de13749c28204ab2f565c2c055b1825e079a9a8d351070556be22082ecab5b16bc2e955ab893a10ec176460d8c1a1512ad4c14f25f9569e20b809a912f225c3ed55a58906128aad1c5ad0bc9568632694c6ab3f19ac33d559d88aa18f4059959b826a07aaaccc6490cf5565e9c18204ab2b1bb413c5593900e233a417c82f0365564645f883891bf237c49c558f8dea13a2417c829105d563617582bd0e49562e3508724a6171204204930aab13010c12c55878822026a876d01d21b60a6c87655858d8e096a9aec64d26b9560e32681f4a78f01b4273519f8902103c25050718162035419b8203278e411e4138844a087467c823805b00b2410a823d19f20e2015c823519f809a013c028919eaa3f1afca8f5581837a504aabfcad301b62b32abec03904b952be28994ae911b1af41bd888caaf71b0c36292d0aaf3012c07b8080909f06bca8e884f00014c5e0329316aaef1b941365575aa3e04049f55573823e0dc2ab8c02702024facaaa556f861621dc216556d807a032aab5c6e726961c1aab4c069292533062de8cc0aacf200c473532d80ce4cb2ab2c6dd0e01520e23284a08603027413580dd02d61fd217fc6b5004e1b74025880b10124e443a188e9049e23f42b4948306ca115417f83011122219c1695563807e0972ab0c6d104b522663628898aa9b1b4caa6555f87d20212a9fc0432a7d5576337820c8ef31de41b85455807a5152a85c6d3008e542aaadc0430da20e7c12f555991ba1792aabc04109a5555635a951eaaa71b4c02384d88db31b643805551862e0d72a40c02300965202aa7c39704bd553602384d6aa97142448c55498d665512aa3c6c50a2a2462a59c045296524660208918aa8b1314261863d0b5a550e2a29541917e239a300c6df0c0154fe363953d872a097aa9dc6df11f11af61bd86bcaa7301b49c555378a6254d635f84c2aa531baca94552d8dbe008c077952c8d7b1af412753b98d7e4ee2a99c52b0e1d54c61b383e4911b2234201552f97721f745dd550f89de543aa96c303010a54ae9f6826caa53143c1d455278dd61c1aa86c06b2a1954962878706aa470b5c226552188d207baa8fc02b058a4f52a8ec03106f2093aa8dc6d104bd54661b3848707c9545e30a85fcaa2b1a3c9c3484b8d1e097240bc467266d1a1e0ba93fe84731b1c12e40b583f60274162802b00a608ec08c81e1016a204440b881910361fc4425885501ba1a1c11c833b27a9544e30f8678aa230de4017888d080d543e35f93d526b61312a86c6ed0d8e542e13e93af04be4c9c12e55098da6097aa83c43b05e1000e40a8002aa0b07ec58555038076145c04a55018da60972a7fc2df04b953f602f81c1012153ee01c8258a9f3017c0de8090a9ef018c289809490c3018c43054f58076146404a4d0b87da0f9c1d68d0aa9e7050c234865325f953c618f80e68ad31b74149826c8ac7158c30c8568a8971b9402d8743289609b2996c32126595316a62919ca9df24049b0858b111553b62988724a9d721b421654e986ce0e82a73c6f7275d0b0616086aaa9cb11841d154e38f2e1e5426c54e18ba21362a6fc6990e49536e23284612849533e24284a2a96b1e5c2e9512f8dce) (q (ReplayFast.packedGroup 6 0x3d140218eef2cca2bca265c4ff2772547a001d6710e165a3c44c8e9503ba076c25988f90482007c2028f83088e10d4365939d05d63d1411d82c50e5201147778e652d323a5401081d70a62132c26795691d822cd4573895300960274b37812d0005226647c84052ce25af4360870b0df218bc30e88990ac21c92b65c2412d395b167d984ff1fb15af67c184050eda1d5c7f156b9876a3c72b58c7b90bf923e647c8e60ad3b1b04221862b0e161aac3dd87b90f0123e67c188f905163d82489c08527da180247cce9311f251e448956958eb23eba489cf83080a5a6447c96710d8218bc30e89130ac252440118f61009e021440487430c023fda9dcd35b277154967ae8f551e6614e41628d5a9227244c47c4e6b8dd6226247cc4052d1e3e0c22381db086a077474a8e651fba3d94080828b11f23edc9ce82eb1e8a0b1458a48f9809e0a2c08080230a7213fc042880b10124d843a184c30d0623e4136969d1d811016b4784051f065ac43ab900299e70a847cf4ceb82e23c22202d6b11f065ae47c184052d2a111cb58843d065607740ed84351cd60bac9ce96c10c5e189430e862b19d61b5c37686eb2cc25b2414596bd19ee1ccc9cc4cebad8a3e0c2029695088e5ac421e832b03ba076c21a8e6b05d64e74b60823f2ce21b040eb861d0c5654949d796612d96007c12980430baa5b24145804f182233ac0428cf3101204d43a18ef12a763a72b65d66114320a2cb64cf6b1eb25b1e2bc8ea8ad8b07740ed8435088e39ac175939d2ce21b0427795272d51101621a84471cd60bacb58843d080a13bca529697864e597a202d52903ba076c21a84471cd60bac9ce96c12d623e0c21e8f252cbe0c9c376827d07565b1420280511f891016315861d0ba63ecc3769697101a223c40593611ff65afca9f96891f3606741508404ad8b1bb413e81db0c4a10f4221862b03b21eec3da955b07ca17e40e78192ad83008c0148e88ad2f042404280830542069478285cd1f3539ae7c18e6b2d2e5ac4223843d2d825b0e9aa832aad835ac47c1965f2d822cac1a58b16ad834eacb3056bf99823baab5ec04b11f2217c1f4938d2d520212735d6b11cd61d5c7c156bb881a0e92b5cc7571cd55ade01380231cf9547e14b951ead635a3cb588feead6b1bc439d56b38e165ab2b58c6e72d5f4e04b3856ad8dce1ceab55ce612d533ecc27a8fc4ad4f1d4c7de56a58ea63fdab51c04b1d7d5a863a98fcead3f3a24b48c6cb2d215a7617b965ead371dac3a98fe2ad33042c0808e8ead2f04240808e78ad2b03dc0808e6eaaab0a64aaa5693808a5092b48c55301115a3e3b48f82ad1b5a3437986ef1edd5a3680986f71ed55a2e02884dead13076c0eb804302a95a1e1438f3691c70f3c0cd88e30bf15a163659680ad071acc35a8f77008e3cdab40c55309a959fe2b08728a8bb076c0ee945cacfb3ab42bc8f8cacf715e47565675acea3deab3cc51b0e0d59de7bd856b1efd59d67bf856d1d5959c6b388f82ace7041c29c8b32984b2cc461280af1ab502d60cf80b4ace31d8c7f9566f813a03cc05b566d9f8a13e47ec566b83ba0764b34c32101d9599e3c883a4accb07847944171879e50ea026c04d034205c2b31c0ed27315986b3082fd05f23daab30c62f0c4a18743158ea905f64e62b2fc1dd03b203b2b2ecf5505f23ad2b2cc1db03ba59629e7c447087a4f3ab2dd3ed0109596612e823f0d2a007ab2bd65705320a3479956579e8a0a047b2565582ce07fab1bc2372c6d594e1cb825aaca302cc0f4564f8cde1ebc0c685fcac9b18ecad8564b845e08d4565418b830a062c00f5649869201e408b5647891219bc0c6820aac8b18ec116963aac8712240bd8206ac8319bc0be8208ac7f15f440188e0ac7b19bc0be820a831312240c4820685ab189c31085fc85a30b5421182d0ac77116c05681e8ac7358dc5778217160d58de116822118054f8631f87850fae4f84b1956358c9a19eab19c5ad0b8558be0a183a68d431b24393832d8d421e62130c6d104c10ca6196843b0651518e0a29462ac4b11a4b1243b5876a58bcafe56318b5a2392b17c7e52c26087c5be562d8fd6387aae4c1450ba9571e326959eab8306040e653458c9a4c826dcc739061536363f28e1e9abb22fc4224d3b8336073262ac6f704f110863c28382876b1084b0995c7076a3154232841b2bc6026c629c48306b92c2632585a4876b571cb0984211a760ed49a28c5908ca4d745be95e30cfe574424185590e8203a46c880d50e6e387c38c9156876b584c21083b50fba2c245bd821318ad2c262408d1e876b0ed43ee8dde876b1cccae39613084234ec1da8b090fba035c5bd4b099612084cae04b09a61a19a423f8b09126621043ed82050f36057c5bb8d8d18a6352e2418d1f88ca578a5bbc66b1a952c26584866b2b9219ea584c87f261a363462984650c9a4bf409581431b720d9422a848309420fb468f824906fd0ed6b09866908fe1f2cae384211a76075419c82b31aba2c24986830b16ee21cc43c88770426211c49b8c53040a1f6c232864d25fa0ed40a187f908aa36e2584d61301aa2c226aec2b30672357406a95c09abb19ac334847f061621e443b8847126e08143ed815f0f36352e33d86170bf934ee5988213184a11943268d61233e578c6a584831a76035439a930d2b3e3572986c66908fe) (ReplayFast.packedGroup 6 0x19cc7bf4ae795ce2bda676cec1051a3aa2111cae715c6088c57b4ae7845e08545874a939e2e3ca41468f12952307640eb8b0715de2cfc5b6821701b63a8a53fca7f1e9a0a947b24a7f85160a4c7c34a4f9b2237ec19d8f4d143309946f049fd81b631c24f3c2a11ea1273e00980150dce5a724dfc3e105120eb467649bb8de250624a5c70b0de610f422186c12d964fbc3d483e4820b252c00181051d0603fc0788e5500ba3ab2082c109020a03e4723805d1cdd252e0018f171cf203cc0808ea300ba392a4a2c1d703b225144a5821512bd26deb1c8b6c930f3ecc7f784f31f8904b634a8697003d02d67a385791d4d02ae365803b0a2e5a02001d68f000602ac6da80b4815702ac74a8f83088e10d411f800b04820bac7a29657058a04b205ac0ab1d2a000c7c19671088e076c21a81d703ba273c9aa8ec1130e3ca44db89bf05d63d1405a82c51dde26ec01b801e937f111c0ed81d7087a0774366803904be517400f833f06a626fc4e48325261609f205ac0f32cae3d143798295016a3e7c2e68f08936f4d5476080f303b610d421e81dd03c23bbc01b801f01220d4c0e1849d12bd261e0558e9500064d547609671088e076c21e81dd03b23ca44db81e11dde00dca2e801f2832279c19281fb042209f47848987030656024dbc0ab1d2a000c7c1844703b610d40eb81dd136e007c01c82eb1e8a0b1460749cf81563a540018f832ce2273c9aa8447087a0cac05590032cbe4eb476085791f91273e8018fb7088e076c21e861d0c5607747b2832705f6273cb2b82890d9a00e412f8f9f003e12941ca90070bb63bbc2de8a4e939f076c0eb81dd1822286400f80371e52078477740ab8156000c7c19671088e10d421e86c10a361c1c37386ed28ba0c9c01c965f05d659844e78cf719ba1ccc74c82c51e8d273e223843d064e0d2c69e87331e8e0a047b544c18b7604c4b448ee6815702ac26086f32d5d1ca63a98e9889832a447c184c11fc61d4c7ee44c1800602ac1208db52ce2076c0ee8ae70d9a00e412f945d003e09f4259930b139e130429c8728898312cc26049cf896618bc30e856103ae07644e789fd14fe08545494ae79f06000c0558a911ab618bc30e82411b6a1584223843505d62b9cb3996951f7913062608faa9ab70b0c8978e891ab544be01c96589dc73a541628f449d132b9c162924e9ab73a3c16292409497292c7444ceb8dda153a548c447087a02ac3768a9095273c8c524cf210ad63cba4dec13327c1267e01b81c881574d5405549518c5e189430e862b1d160b147a040ab886a111c4cf82eb0156000c7c19671087a0c9454989bd2cc244bc50982c51462555442a939312a2528cb2e4951820e25446da4a319d820be47b24a139e660be475349bd9f062a4c21e8447064a284c21a899f05d6000c0eb8ceb0d3e28c44de82c501663cfc524949d27b133ae0558f831526041c21e8447064a284c21a899f05d6000c6da8d5b09de33ac59582c51e7a13f47a24ceb8c5e189430e862b162e4e2c6754db583b60774258803b003d356e0558f831526041c2238a13086a267c17580030c5e075c312861d0c56158459a96571ab6144c675cceb1eb1356eb2b862f0c4a1874315938b2a4a33ae1408f40952710f42238325133e02ac7c18e7f1cde39f414080fd05f22c5a509c0ab26aa284c22393550c5e2a4c21a899f05d602ac0018f830c3a33ac2b08a1516620b14b394ceb887a111c192810703b6077401d945d003e1a944aa873f2cc12cc62b68ea695e32dcc57880b316612cd65728b2101662c52579c447087a5a5a573c76b1d292a4e21a8447133e0bacb38862f0c3a12c434a86a32cfd292e1628f3c933f02ac0018f832ce218bc22381db087a18740ee823f273a00e42b0945d003e267c9aa83251426292ca0c96609497292c29c8a158ada3ad2509c56d1cdd267e2598003086a075c21e81d91d163eac29c89cf13fa3c840f08211042a3b8c4cf8a7f03861272202c23f0072007a055ce8f1f0602ac0828f22825b076c0ee8a13142a007a055d3551eba3a3c0018f83088e076c21a843d03ba0c9475e82f912ae255400f803905d649041628b2a8007111c21e81dd03b2101400188991f8204b47f180ab064e03b42bc8ebc81573e0c202968f000602ac376812d088e10f4548d6c3275d04b6b38870b1f065a3c202800301561b9c39f8447087a04b44a9d355064904b6b388f832d1e101400180ab088e10d44a9812d05d5254e38586c10e4d04b60ee81db02591ca63948e8a91f30a2472c48998eda3e0a394c56b1d31132e31784470c4a10f430e862b03ba07641939662825b4e7409644c18ad63ef2096c51f294902ae31781db03ae18740ee81d91d2a39947ee8fc900465a6427c84ab00a2162426582c51e8a08fc9ce85610a423edc6278a91152602ac00f80431dde04b4405808501060a2c150819d03423d946758f9e825b4d843fa812d0981132e74a8e651fba3f24b4c858900a213e4011862f03b6075c30e81dd09963d1411f939d0ac214847db8c4f1ab62a4c00f804304a63bbc6da812f026a020c45184c08997162402884f900460a5c042880b102659bc9aa8ec080071014b478f8311323f7400187592005000e7c184052d1e226473296991fba3a540ee81db096623e4120801f004218bc0eb861d000615847db85390996)))) (q (q (ReplayFast.packedGroup 6 0x3c8c7928a05136627cc312861d0446272428d8678940b09ec21a843d094127ce0ee81d9062e038a4e4c9c9053a3b047e485792005272631786250c3a18ac05ac0b51e8126ce030824103b6075c0ee81d9172626cc047801e825b09ec7cd40fb9e4a09ec223843d03b22724096805d00c20c9407d8efb1ee63ac47a880f903f60be458040fb825a09ec221843d139201841f0805d000a3c9421a849d13e628140ec81fb1662041407d80f914063dfa598cb0707ea2c12502cea905123ab24b5c6cd05d20972096c003006a04b4a2e8ed91e4a10f413d8435093a076c0ee8a05003e09044b58b4495272b9c92785791fc52816792843d04f610d424e8945928a26ce0eb81d91365272679281db03ba017c00180351db227245a282411b6a007c2598cab140614724e4c05f000600d4096945d1e4a10f413d8435093a25ae38381db03ae189430e81dd03b2146c33c8223152625ac00f89c9140927ce77b828905063be47918ef493af3d141418f64880b101414e82911e65101679d82871ea109ee312862b03b209ec0e08b31080a09044698db50bfa275c4f99303130e0ed479249f38482076c0eb81dd03b2023ca2e801f04fa103c7928945136727244f9822b13652726109821f13912a4e0eb81d92c6e088a501c5592805275e376841304f9101613d81c10c4a18ac54984052d6252ba202cb31152612cc2028f2892d7075c0ec896b13ae084c5014f138f6e17f2655c1d9012a0ed401d898695272cc49aa8b3104f60704223843d152644bc809808f28ba2424655841b06c21cec1974cab9212517430e86250cf218ac2fd8447087a110c192873f0f720fac260841b19563c4c98f8f5ca0271b04223843d202544be3608447087a146c809d6650e0e000c373841b065e0d82549cb3104f62a4c0478f292c463b640014f29acae3d0a549c27b15260704312862b0bf62cc40ed81dd03b20ed44c380ab273a595c6ee4b3184f607040ec808d00ba0184031901315262cc41da4a9395263ca47918f10966309ec0e0808d00ba01840319013000a070c30e862b2946261c5989603094a175a809c6250c5617ec21e8443139e1ee41f584c12d9232ae7e286250c5e187431581d91ab6404c7979399076e178c0fd8caa9ab715e475f44c19d3e356c77f427b898209ec897805d00c2018c02f8ef71df23a7c77f828d27a144be13d890f00053b66174912e84f713040ed81d91e4609ec77a805f032606441e98ed92ce64ff438596b50c4a18ac2fc56738c4a18ac04c85110bf14ff67a38f450ea2490213dc27b09820174030806300be3a7c77b8eff050e4f4678489cf1ab715e4786427b89823b6413d93d11ab60f3cb2b4d5b8c4a18ac78482871ab63bda9e8c1db0c4a18ac0ec81911e120a1c77b88d30f4a180a13dc1db03b2064c78482871dee52ec786936b1dfe09ec13b831727a109eea5d8f0d1dfe4ff413d93d0a7fb3bfc78681dd03b209d407193d18af23a7a76cc1db03b21ee476c81931e093c8e01c96229db318943158ed9168e17e276cc6250c56144c2fc4ced972633b25a3c6c12a4d130626080370c4a187433d8f25168e2922676d3d115952d1e0cf8eea949307640eb868127f913062608090825b076c0ee812c9213076c0ee86a30d4a007a260c62519da2424b3f806300c213040af8447087a187431581d91662273c19785fb0cf20d747b082e514923a3c75e8fe31e4603c45a34a4980c62924223843d00c20cbc03181d703b21a0476c856d15cd3b660ec8eb91f9e2d1e1818b4696632cc476c96750ada59cc7ac56759d820a1c7544b318c4a18bc30e862b24822cc47a056579fde0a1c7b04f299e260a1c7944ed99eba0a1c7ee4ced898259fc048815f0c4a18ac02e806100c62d144e787b90c06377467682811eba493c7544ced9efe493c7564b45acae3e1cb438f4c898359fc223843d03b21b34252825f2c4609741ca82e9020a000c02e8061064a13045a28ced2afe2a4c76c819f1db92d1eabf8b0102ce2d1a676cced1d594f36377873e968b187431585190bae580a260c2e900060174031843d088e01841928105072a12940eb861d0c56176cb3a93cd139e59845748b4515a64ee426053cdacea000c02e843d088e0184192810503b233b4abf8ed995264f340cf828d1db159d6001805d00c659d2b3fc0990122146c0308f612cfe588c7f7828d1f0559fe7a182871fdd59ce7e482871e7d588e1709622aaf305c4a7e554f8da2553a2bbc2f72af115ce0288029010a202c40485770ae64d8445595452d1555e63a1826c96ab008ca40809d02d705ac404426b85160be40d483ad2af24fb41354b2d965a02cc5aa5671865e0d72b32c0350129598e0ed81dd048201bc00f53eb8d7e00cc9f593d4acbf0c7c074565d8c5e075c30e81dd019a031c020855e81db0c5c076440583b607742025659aa9e097c344c3950bad05ae11e881b0e8609b413580dd0d1205ac3f849b78cd2080a076c1dd03b2019c076422383ae076411181d703b226dab1ccb0f04222bdaab4cf7f1fc618047ae55559f1a0a2c7b555259f0e13ec7bd54a38156018c4c3549d8a023eca9dcd24f15cd4eb603793aca49f15bc803c56d1f9d356e46985fc95cf18bc312861d0c563af49cc856b1d712a460eb81d915223c5c6ad8ae69d130a2c723cea91ed615bc7ae4d5b9e2e) (ReplayFast.packedGroup 6 0x1fd43418c7102da137a2b9c4ab020a000c02480712d6e0214404881b11564fcc36d84df0ae63a9c73e8ef5013a03740b6816f143a1fc22b9c105000601240388085101222ac36d84df0956206c405823b0ae63ab47418ef9013a1fd40b680dc8ae71ad403886db1fe60744ab8876b1c7e39bc2b9969f1d1d25467e48f7b12a223a479f44eda7e654944a58fc90a0614047e08fab2d225a8205ad3f3075e01c40ec84ed102602d44a589511d7227f466e494b89f63fba05ac071020a0ebc276862f0c4a18743158b17016a041400180492d6e0214405939110261cdc19c88e92005204eb3e8f7a89db0ebc27696b727e6000c024810500e23fcc3859691102654947c38f77010a1acc405936109861cfc298868f0111204e0828071162e4fcc082894a89db041403881d915fa2c5c06d8ead1d821dac75e43af820a000c0388447087a01bc0348325075e4fcc40984ed162e252e19c8b149027000c03783af087a01a42238325009200140388ff31376275c4098f651e663d3473f894b1ea9275e28496849027000c02488131f1a400c7a38e991f7a252e280957090275adc9f980030092041436f885f07d202144a5830319ba204c52585011dc5204e7c385011eed1b7e36f860104da0c0c75643af887a000c034844700de0c940368049020a01c47f988131376279c1d78f8d1eee3d347568f871d061404a9643af80e2275c1d78ec90ea63b021d7c3af10121d0c52488fd2a76400a524cf65140b1d4c7b549e78a1205c24ebcff309de05c44e7d49d1fdd252e76085011d69204e001810509da204c7f785031fb1204e034806d00de012403888131d2a3c247608f6514622d52409c071009201bc03680690ed605ae75e8f031d1e3d741d78023013a0be40b543af800252041d744ed9f0e1d9c7bf41718aa64e52041cf5d05f23af2038cff302e201c45028a7f12961b84001806f00e228144a586cd0dc2000c002825d058613b412f839514fe019c0358049020a020c1528eef1d2a3c247608025034202747e486cd0af215b48018fdd0e161c942988553016e5aa44099600810701c45028a7f12961b8400180670d9a001412e82c309da097c1ca806b00920414a928f7b1d5a3b747418ef9013a15e401281a11f1a020c38589b39016204ca7680b69297252c7c3829f1e6d252e15282971e8913b627682a7054a3dca276ccf31f0d01c603886e9270203ec730894b09da3e341508fa489db03ec27686e11cc2252c00188e300de273c03385791365273e7bd82a11f2526ce75882a11d59252e3dc8071929613b43708003000a1b0412f80fb1cc201c47c882a105163ea47b789cf0dda10344b5494b81f613b43708e61000601ac036806511c6273caaa894b0af23dec1458f5892973ab41458ea88983103420c819480e303ec27686e11cc2000c0388ef905420a2c77d8ef7139e01bc03384c080e301c4221843d0dda0fac27686c10dc2000c002825f01f6398437688e3072e54fc3739555088e10f419386eb0c3a18ac38184170bae580cb5487d9149d01c627686e100060014360825f01f63984312862b0bfa252c4e7854f081a105c4b595550fb201c40348f6105160edc7bd85e31bdd01c6223843d064e398408280030c4a1874038850f0cee3a24548496b888e10f4033832b04f1252e36084ed0dc2000c002825f002a03ec730823f088e10f4221862b07ca238c033827906561c2c35587910f01238e47189e71e99238e145828f1ee51b8601f896a89db28147a182971f050f46223843d07a257b446941719fe6238c502817109da3d841428f4289db13b4398817105c2588c0028447087a4d54b3844edad663fda0b8c1711fee1bb499d8319002a01ac4a5827882e333ac07681712c4600fc4e489b327b2143c4eb41718dda03b450281710f721b8403784ed0f491b8631786250c3a18ac655417199d603b431786250c3a18ac0b88ea7168a3a9c287856f248105c631286ed19d603b4502862b03b20a6c37084b300de1e94287936d2cc617f40c181711d6215bc7cb46e1940a0a6c07686e1289e2cc2370cfc5140a03b467584ef05362cc43dd8a490af23b4474f8ecf0fb21dc43704cab96620a6c7538b458af23d02598ceb10af23e4a524c0ed07561bb413c83191fee0eac3d289d79ab63f124e4c0472c45238e7f980fb11c639847f782931ec1238e7f989d70d9a0b844e496532c46011c0218021007e03ec47180ed1cc23c1475f804b1fde3ecc7498eeb1ff6527407781a127f65afa4ebc0fb13ae3982502c0fb1cc1275e4eb8fee93e70b942ac80cc91c7076c312862b03b201ac9bd88e293af0a7c7a149c981f639847f782a71f35088e1118e651ca20a4472c49b385c21caa202c9b31c9a39441418e5884f7101413d8e648f171ff43c543af9cf2069473a422384460eba4d9c9b305360a3c79949b39ea20a1479d4405880a3d941428f44880b0a4c14f8f32875f3e7c1498f5084f739441438e4c84470a9c1478f6481f707647928223076a03ec675824100c236d49be8986825b060c0e440fb9ec210f407d8f23025a09ec20289d70d82088ca38854f0dd2110c1f18f25086a0a0c7a38f4b075e128424987d91bb5088e09680fb1e46088c7b082831e85088e0968f250c4a187411184b30a22598c33c8037011e29240d68eea844703eca5d8061025a)) (q (ReplayFast.packedGroup 6 0x74609a8133159502d631580050dd600347f98625016905b60028003007a3baa05ad44f2d960f442fe936a810f1bac287854e80ab0014a3c80019fe6015400084ef0726273a000cfef00aa3fcc0eb81dd010e05b400080210052009c39480b5019e15d41749240800305b404380550002074417f85690966598c0208fb285ff0154043800109660bfcb3180412d4e3dda17fc055010e05b400081d100e23fcc17f85751fc61d4c7bf42ff9eee3d5417f804f1eee3ad407b83af010915d6365954a875f3ddcb3083ae83a33fcc3948005280500060b6808700aa01c47f9800103a20014024806914063dfc2ba8f5c83a30004043856903a115d675e80f72cb623f22b4cff3088e10f44a989ba83a3000403881d11f0514865018ff283a30bfcb3081d100960ebc07b8084875f20243a1856914910bfe06981d18ea60742000c08700020bfc03793551d5a03d478b42ff875e01bc07b82fe875f01bcb3583ae89db03dc75e43af9d7e03dc7c1400180aa021c2599663007e00f4037816d00e23fcc0008edd1dae3b9c3a985591de259ac74e804b27d60b0c395400180e2021c259966300aa00fc0b68ff30002202c9b093910a4233041d780711fe63d0c7fd88e90d920b0c04443afad4a3e0a17fd35503a21d4c756400180de0214000804b03565a8cb3581d10ea63c5a0e8c62f0c4a18743159355273105b63b5816d00aa01042c2807303b23c5c29383b482db01540e882ff09da021c259966300e20ebc0b644ed9fe6075c0ee810b018e15d49ad857682db05b404243af9fe6202c9b0876b0aed05b6027816c85ff500c02a41d180aa3fcc3b584ec816b1b8479e408780aa01cc7f981d9016a0bfc04380210052009c1d785850db615740e846db83ae077406782e91e7a14941c943af90263fca043c0711fe6075c0ee80870ed6032450180c70a420b0c17488a9075e4902290c5310ae61ca20e8c5212d71021e7f98071000a00f40e887cd0a62021c9b085730ed61ca20e8c03f007a010400280a900e218bc312861d0c560b0c0439361272223a47a08f3d03a2042478840878f9e076c0ec880b115a021404380f70212067479086db09be177c9aa81931d3a068474f47cf83ba0764028804f00963d64b348eb88f9b075c06641d18d6612a403881d100a21b6c04288091156137c47587cd0f9e390411d87f285ff01c47f981d703ba3dec02882ff09da021440583e926c24e4448285750aee033cb41941c8aef14c42ac855d1efe222c7bb457580e23fcc16182e911d23cda276c1d703ba15da17fc0511fe6075c0ee857700e23fcc0eb81dd05fe032450180c70a6215747bf82c305d23ddc4458f3711520ebe3ff88e885ff1b6c72180a900e207440eb8041007e5a0c7bb8f3705fe033416188e9109a2154455939309be130c294865f0b16552217fcff30ab216547bf40b580aa3fcc05a82ff1ef63e3402884ed00420eba276cf8d140659da1d7c6db1c8602a40388ff303a2075c020803f1eee3cdc2b58f7f0ab2033416188e9109a2154455939309be15d42b8954885ff3fcc31786250c3a18ac07b810b0ea64e647f182ff140502d602a80b509da5a8405480711fe607440eb81dd00a21b6c042880b10124d849c888ab09be1d4c72288ed11d63ef41d7855d11d20b0c06748eb8cbe1acc3b588eb098523b6722865f01520744020803f1f7a3d1c35995350ed623ae29495449027500c394c5590aba3eba276cff3004200a40138753075f075c0ee8fbd09da3d1a05ac0b5075e204a2bbc0210aed0ebe0339354816b111c21e8327016a3dec7c68579075e3ab22bbc029004e3ddc79b84ed8aba132e17480ce875f076407442ff800a4d5205ac0b5009e0154054807103a21d4c72283af000a008401f80851e8e0bfc26543af9fe6280cb4d40b5940a3d3202ac00300aa019c27680b514923d3205ac0710006015403384ed1fe60ebc05a857711d6008c3948e8291d7000c024810500e2021440487430ad21cdc7fb4577800601240828f871d2a3d948018023122513b61d78ff30aee02d6276894b016a3f222bbc0551fe61c2c001806500ce0ebc024810500e215dc4758e8b1eb23bfc011808510121d0c2b4943f05ee4f347ea48eb80e204140018049075e015403380651fe61c2c2bb88eb0ed23a0a475c07100460214404874311563c147f9870b11d623b42b482f7279a3ff2476c7691e9915de7e48e951eca3c2401186e511da021480588090aee4f320b6c76b1e9901561d780551f921da47bd40b58a063f04277850102e23eaa02ac0b5075e000c024810500e205b427d80551d26008c042880907d222ac48289b31d5a25443a98ec892a301ac74f8ead0e621dac4a849b3800601ac2b6857912a21da477c495180923fcc366801311d625444d98ff71f661c2c4ebc5530e4926ce131968d00e23fcc7d78fe31fd61c2c477947d1fcd2546038932880ab01540118e9280ab3afc27d800300920414038808510121d0c21e8447064a3e0c03880550e825b222b9c6b3098505b67608e950006041405a8ff3000a252c2bc900300921b340b682c304b905b67f9870b013a008c03889b3010902d61d78003009204140388ff3088e10f40ec93f32d6e13b4042880b10124e444558951095602d417b832504e60cac03585731f0e3d1474a8ec11e1208ecaba82c5013a) (q (ReplayFast.packedGroup 6 0x15a623595f28a4317a410045138406411c08a44ed8cc6059c10044cb869e247a213c5290c7a184a201c6150c3e1e5cafb43c182f612241f043bf890a578a1d7c4672b5e0e8a1c9c64703d109be2cd811284db044c4108823261e22ec306820284d702bc0f4416b8782109c1df41058cbe16b4b1f85e681fb047c3bc40cf808a538205ac0610dee542a041c211043a2bda038c005270d01561d6826e800707ec63940018002398427680711fe6076c0eb81dd00aa13bc04180031406500c06384cb0a621574161826d019e090400f9355016a253a067c08300060764a008083000613b47f984cb00aa13bca01855d04da07740eb80c7058614c45018071088e076c21e8325016a033c509895512ae007a067c07100aa13bc7f984ed0106000c50184cb280614c42ae81dd03ae031c161826d080605b428983af1f6d02d6067816d0169020e02a84ef09da01c47f986250c56018c030808d00ba017c2fd8083020a05aca0184cb0aba100c6ee4083887a111c19281d9162e2b3c57e8b2502ce09ac77c40559f0601c407e8003020a10f4030844700ba0c9458b805500c63fcc5188083163d09ae77b82f91d3d020e4c380ab010613dc7e2405581fa000c0388ff32d6609ac031805484d7000c02e843d00c2111c192966104d503f62768ff30c4a18ac50184cb07261484a2e806300c2017402f85fb1bba100c4c386e701f9100e0ee81d7018e0b0ca01853100e205b4201452189da148404a416d8d7e05b2290c4ed28063fcc0ee81d7018e1c84501806300c201749e780fc89db001401a80028997075c0ee82e9018d100e2bb8faa875f1dac7d7416d806605b2136cf371eee00cc136408381063dfa190cdb306031f746d8426b820a2c5a07ec0fd0c5e189430e862b1fc63f3c2b6939881fb111c21e832704d5033e7d780fd1d6902d692080fd1d4d021e01986bf27a901567bd8f8d00ba59ea000cff300aa021c06780012d5202d4b36426b83b203a49dc8ae70af23f020b5ca030209033e04384ef1f0601540008ff3088e189421e862b09661bacb3180cf000601b40348325075e59840b584e51c8e17f47fb843d088e0c9408284430f720f8459e826b0ade3c0c1d68f9684d73a7c1d68eb082d712cc02a96631ec200047c1808700aa033c001806d00d23fcc19086eb09de3afc02486250c5605ac3dc85fd09c905ae782826b1f35033e04384ef1fe60e4c00080cf2a525b12067cff309660154b318001088e10f419283af1f061d5c7fb40879f0601547f9800100e2111c0ed843d03ba033c19080870966598c2879529064a26ecb308a45003e01240368a03087a111c19296611486291c0828085101620243a1881b0eae18bc312861d0c563a647b5939906023c32043cff3000201540678321010e3e0c038852100060414024808510121d0c0b580671eb21804b598fce82d71894043861d0c5e18ac7f9800100aa033c05a8fab0a423a2c7c18321020a01c40018049010a202c9c8951f1e822034447880910361d0c25486c1088e10f475c96b3013a3f3c19586df05fa3d6406e86ed04be01ac4b58a1706e63bfc1d5840d0fea3e4c0b08402819f3e0c04380cf0eda3f02067c4cb26aa12cc02a9663019e013c0258ea8819f10f425980552cc6111c1928f8303ba076c265801f047e24240b580011fe6245c37580710e7e033a265c16b00023fcc48b84b300aa598c7c18071088e10f40248069064a0ebc37080ce875f1baca0c40cf89da033c3ac8faf2ad200a4b2d40cf83ae07747a38fbd004e4fac04282c31016033c9b0953682d701c402a8f83010e000c0828899009200547e0966300da01a40b54087810e008c7498087004e3d0c7f9800100aa021c190802909b601cc0eb81dd03b20ba4067855d0ad23c72190c0270052075c0ee80b52d823cf42ac84ca810f01547f983af14060c841d784db1f0601c40438a9303b2019ca0045698a3e0ed2043c447087a076419380e909b62b9c9dc80871eb90c861d78f831fe6000436080710e161b9c39287270ab20b0c17485691fe615742ac86e70e160144038873f05ee15d419084ed27d615de50a8fae89db042c27645759fe615742ac853100a201c42ba810b1eba1ca4abb93352a6915d6028808527d620247aa87432aed15a602892410216021440487430ada1cfc75382f7064255dc79943d1802a4fda1d7cff300025acc0388f83075e356c7fb43af80a2041404288090e86000c0338ff70c023d82136c0711fe6075c0ee80c9018e14c416182e91e6e1afc0b6c4c326b64f5205ac5152d0901567c180050002111c21e80550dda02d40b6832b275d05b6002800303b2500205ac00100aa1bb49c08ff280ab02d402a8ff300025acc0028f591ed62bccb6340b580aa00140018041000201c47f98263009e5aa4b598af32cc202d440487430c0209b43728fce816b008404280f71d7d021e027826301ee021440487430c02401cab44055800a000c0008ff300aa021c37580411f660104b62804f007e00840388ff3016a202c40493610e8618047ec810b02da130c7a18ff70a624fac161946c82db00fc0388ff30d061afc1368f4705ee506205ac0b5010901560008005271a015405ac10b1fb101560008005000600fc02a8f61008201c40b680b51f663d0c7cd86bf109d0bfe35f951c83a3074456a813115d5) (ReplayFast.packedGroup 6 0x3a622e6c5cd19d6081a343c6250bf503b620b934301d9129e1b383e081db129c0768687082e2f743438c71081a3d525eecd871a2a0cf465c80d508ce3c646558f1722320d9c205844d17ba4f2c9a34c71894e3dd46c3868701da3e442068c711bad3e462538f751a293e0e49687d69eeb105c3434ed7841601941064ea588ce053405f81ee9d470244487803703dd396e5a28e5b0546399a5a2ce571eea0a9c7c44acf80be0642541cf751e9e0a3c72b4687894e03b45a28467093a361c5418d15067a3c648f18f17159e0d9c226868707ca1bdc9d780670312446406a8cb88d0f478c567836700d64ebc37691e7053a0a9c8e3905104a61a1c7514acf84c609e456786ed054e479a5a2c467093a361c233849d1506345419e8c711e32478c78b91d51bae0a3c1b383e120a2017c75181751dad03b67c88f83094e105c2068d151b0e098c13b962900d6081c65c80d51d4a03b41c38b449f073e442068fb71f22129c20b8d871bae099420c8bdd00f2413c7c18cb91f5e035488b4f839efe53f402f800700123e0c0cb4fbd80f2099482749cf8ca2273a7dbcf91094e105c68a4f739ee63afc1d891269f5f01747d780909f67017404a8faf800e038a17ad43b05e93eae3a487d69f531f746ce4f9f8fba37ca7cdcf9b05360a3c8e24f9ba09e0a0c8264f979f2e0a4414790589f2f4774153904e9f2748149038747240520be22f882f26453e461b0846709413e361c5844c9f0f220c4194f838cde2bca7bfc2071ef70174a2d4f778fba34d27b9d021221a0a9c8884ea388ce017c75180909edf11f439c86651e864c6c3ed4f65853a471279ec0d920613a8e1298f3c81db03b47514f6180be065a7aec4a71c16105c2538e0b08ce3d7424084a09ebb129c705809b1eba335c6f88477094e382c19883591b363bd471e8edd81aa2cc439a8edd10893b5e233844d1dae051c9ff4f5d894e382c233940e9eb3018413e4f5584ee58a403582068e034a54948874725250eee00780c8860f13bc380430589164c920b5c3bb08560c1418380d30fb205ac10743bb87720eec0af87d9041e034c1864f438e723d0a524c65114913d4633493c29e9b31549b4827700d617fa7a5c0d502293d162c781149e8703641864f2986ce3b9c99387d11e513cde0958f369e83220c438820d0416034c0af830508560ee279fc0d70cce144a79ec03707413bd677a8df096c31cd45b04f378152078a799c4391d613ca61b39327090e1f4c4d94f2582fa0722791c79702960e9a737ce6f10713c862d3871b23fd3c762ca8f11949e035c41a4f0d91762912136c59b0c7a09b2784d45704d53c1605793009e0716540894eff81ae42ca5a2cb452b2a445a77cc43b05e53bde229826a9deb34cc1328d9a9de3185c2fd4e479c8e045a777c89b261e293a313c6170c4e159a73fc2451cfd3bae3199320857b1f4c15e844c9dcf119c12a879507450ece0ea930f10e20ecc4484b318cd22cc20bcc179293d3b8e02e8094859f1c6415982ce9dbb21dc1864e4d818a393276cc07303893b5e233844d0742094c9ff4835906a2112768c58f09ba15f2767c1cf28fe0722764c47b04053b060ed836926493a560708e94943b035423d8a1c9d7f446cb1491d69d7b09948eb4eb990da20e275ad409000a501a3c5c7710f153ac6106809f15e53ab603593ae82d7057c0b54ea98cce4f0a523c6430e3a291a753c01b01c93a7e03c905a9d3b03941974e998b2a045274ac0df003d3a3e34b8695088210cc15f83a50746010c745c139003d3a261b587808f171e2c44c4e8387460e94021825c9acb1c646b24e7f86d2007a73ed3c108f62d8273ac33705661174321871d0162255c43788c114890ece18283b303f939be45f8a449cb322ec4114e4d8ca607da723c0a903ed391609e801e9c871874317965d0ac9390688b9115050e448271fd2fd2ada07d2160d339058211326dac4731ab7035c2894cf3807e08e2675c06704f933060fa92fd007a501a655cd871a2a0cf488c8d151b0e375cb148c7184ca0cf48ea4b5584ca445a5a2d11522420a7c14390231522445a598c0d504052c962269339057a1aaa579c20b041a01940734ae7a622125a1c3c467070e548a56ac017032d2b3e8288a9123a92a4e293949b0a392a460308276949f035c333820294970e1c2264a49829e07da523c0b1148b162c2a249578e3a255a521c0b1022528c615e9532943b198c1014a1781aa28560b281fc94270af43874a05807e53fa40dc4691035280e0b78663040127f6313855e939f119c0a780c503ed26f60a585d89377191cb1d49b38d5625ac13a83e2930f0bbc17982b906c125ae3d487ad0d55255e05882d292ab11a497e495380f234d24a8c0b12c91252e23b95b2922f11ec838472f800e1cba36dc7970db515de328857681070864041491388b226f2484c2292c9923f611b964a91db198cb2a48eb88d2577a474c4572b6122b609194dc9157116c394439388be0e4a02dc05b2aed227e360957a913300c4660488b80be5602427c45d2c15206e32895a890271214a20480d83ae227a1c7c46503e503f61c780fc819f1b3c067480b808e54023e7c51929951f3603793028edb1214b1e47298c8a594236fc66d0cf51b6e1b3814f2d751a0e31f813108be079a2f4c6412c7509ae322826a8aef053c2bac7970bad))))) (q (q (q (ReplayFast.packedGroup 6 0xf04155921287830f0418b964288eb31ac5fb812f07fe11d2166c0ed0fba373c67287dd06ba3ddc3e580ed18d635c47058d9b03a6115c159873508fa0b3421690e5082237c2aa5c0c103e155260209406a6a34d44a9655458f4e16d42fc53df8dea4f7aa9dc1332c654c0e1598337260554de23b847f1be5533e23294ceaa6b1ce4803552d88b21f5aa92c12b0705548e1f98382aa3f1ebc3e04d658e2e3592784cf09149d2b9e1f78ae6aa3b1d3c8f3550b8d9a1c92a80c0190026038aa7fc0170022039a439d45711d11fe61f983bc8c1f118cadc430b8616564c439860f0ff14d669ac88e8a9db00f40a954eb82be05a4105866f1c7153863bf85b706e153761b783e2a69f121c9a754d98a22024aa65c47927721e840b48c0891ff1f1447f87c6a79f122c34f86a50e764f3aa51c69f0d4a1ceaa4fc01700120322a4ec0170191526e22b839303c604bc5fb549787e60dfa137c34504dd2d861a28b60a77319849dc54958e6a4c32a40c821022d401e294858b0b01172e2e581569e3b00d406444298d1e1cf2166c0ad03a60b32169cf1d0996044c21486071042208c46288690b021d2416948ed81ae23b21bac64514890b361ba82cc96c311ec5b05003815a3c7275cc47f1e39182637586aa859b02b422d81d32c76078c30482cc86ef122480342cd86f20ddca7582cc9b0700f4a4a945486eb11541ba4729ac1a3ae43944897a006360c23c8d9c912311dc441930f077207f4131886d81a60c920dbc1b7106d11d68669163007a525a215c4750e6a198444b4375906620e4448886d08560dd4166491b8566246a7bbcf771a653c4623f8a4e905f1b1c12f45b186de1e3c2d842ab88fe03b46e78d7104920d5415582d10ec23c42155c47f0cd20d540768dcf08ae219c435886f261e24bc432883b100a08040f1815f02563b6408b87670eaa0aac131882ea8ff219441249bb8e3226ea417c3e728d61e6c71b86610fb50c3603c812f105d0c261868429061151f63c987c6a7a3115c320813503cd43966e793d11ae23f8c12490e528524882501c4771405516e5fb812f28b6078a3bdc77b28f31ba43d94fcf82460dc24ddc0ad1f9e26eaa36c0472a11516e41b888106fd368e0b78663077a57c41004bd59102210a5e6cbcd1b460ffc5ea4bcd87f20fc45e6543f80ba039a76ec0af1db95086495883b11d1506600480110121505e3ee8dd09f071e4c3554cf59b3638f423e8cf49dbb191c22f8f83072533d667a8d9b1dea38f476e8cd6a81314442fd4cf5868a0d5467a4f918032002c064478d9f2247ba3c4c74921a91a163c686850f11500e0028154a28f451c87980ef212d4ff6007800501954fee01a94c2936f11fc4db40e18916038298dc4692635038675180e100be081a777ceef092d4c6e0a1931b2c4903b66248417189203b423094d8a7ef0fe48c853f3890658aa4a9d3bb0fba254a9f5c10d208e07f29f4c83110854f6638c845ca7ab16bc9b8c4c726e14f466b883491a65095e0a68257074d4f3e1218241064d4f36af883b8a7970174a0053bf8d9a1c9a9dcc7a10fb51e461b387950f2226ca9cdc7d327d14e662d7864f098e174a9c9c0d70b2a20d49b553918d321c9a9bed35b00d60c929b5c477149d33961aa834f19c94d6e195832526ab1bcc13e53478c9e4e6a994d059209e0a1c8265323800a039a98fc007012103b60768c48a25f44bc5fb4f7f9efe017c48740ed882e03b2722c843036f20c40db472f903611a40eb865329e620343978e4512a94c6e988956307414c461d086d107494c0e23e80d90e7219942c585292b25117622e82d328421f5a927c7af0f7d255e71e89571c5139f61598e7c9487162c52145218cc614825b0c0d516c1489632187170fad484e9df8cd696c32d8459851ff81524d7a8efc843106206ca8ecc8eb087258aa897c0791a65285e5988a171be5449e159895684db03541365111819a434a0b5c47d10e2220c0b5507187ee125a830c3f900f206ca809c7cb0f9238f2076c0ed189136e623e8db8a01720dc41881b492af1174427942112ad401e337818d041d400e23a847d1be539f639b8e7c9ff7162c48f4ff7853a49627c1c83d1f0503b60768feb86ba026a7d4cfa91b353f9e23d847d19b13f8e6b880ad18d53f7663680ad1ae53f66837905f053a41da7eac6290c3617527e7c83910da0b427cbcf9720a6475c14991ee9f934bfc08b4f9f8c823e7a7e0c90f077700d41dd4f559eaa4894af490809eab3d54149829f24253ede23b85129f3f04c40f34f91850e475a7bac2df07413dce02e806106493d760bf94169eab4184143906c9e3304c4b194f178d3a1a8c39d4ebf8de61cf274cc2651d7d3a2605781e484f3188405c80a681db03b413c84831891375e22f826a9b0f0a84152828b24c509e613c8c4898ab117c9914279882e09e25aac5b50f4e1e447444279813603b424284811eba3ddc7cf8b5504c609e462a962904ee2a44376806b1ee64efc06a8fa896ab3d740768481090a3e7c7bb8d872cbe2d526c3cf5d01da12147bb8d8716ab4efc7d480d516a9361e7ae80ed09023ddc21c846701a61f746ce82651d7e47841fc874f0eaa1d249dd91dd23b2477c1708f9b0742017428d8147012914862d6852099d71bb43e24cab88ee293c422882717b931c62ca851281db03b46244bdd81ae) (ReplayFast.packedGroup 6 0x1c64416841b013612842188d35078209246f982d106ca58241f8886b10de04ac09a8881118238cc1c08a450f0638a43e087c70ef651d2442c66501b254d2436c4790f424ee45d395da90c7115c4314867948a505480348638c82566a416c41b1fd51d9e1ae94ce855f0abc62443b38d921e62186c6530282552a157c10d055e56943b387dd1b360d141d9841b06190ecead28d9b0e6a0fb424284111be23bd41d9882d08362fda1d9cdf106ca0eca416c47d299638dc337820b041a057c06983b9110e0c223b3c10d055e5694231809b09420cc4236848509021f7466b8df11b363bd4109866901aa1cd4635930d06124c1c71b887910ee389c42389370b363d3410287db02be1e6c1d885ff0f8a44cca94925e877b050c7ba9624859f1e5caeb42af859e106c157810d01361f7466b821318d6119462942af859e106c3b382cf090a58ac3b684a10136113c23283310fba35c46e78fe31be238dc23c83650cc21e84699824907e21ccc3ed8933126a21a443f8865110a0b441bf83bd0256057c3ad8ed9055d10ae159842a8ecf0b3c207919f013610c41e0835c859f043416787dd061b2fdc10c8cd6859f04341678465281e0c343ee83b3882e373a186c10d059e1194a67835d01c2503c1f6848508221f7455e8abb17ee44bc6f883650e661654a658e370cde082c1068185063e3a5484e880d0b4d0b3e3ee8bf7044a31aa154c18100ba0732136c4851a3d098e3958d650b2a05ae2d3909a821b03b40b58dd11a6a0d544168cd9021a3834228847307f63bba0fec46b1c990436167830d08ca05ac4168cd91a6a0d540768dd11c7a1164086838f260e56948cf8e331c5236746f995370f0a1c5c136836507e24894054892703de2204a92410d81da05ac6e88d3517f20ffc03c8e3d059e0c34232882d19b20d541d98247021a367415c8359090656f46f9836502ca22444108863055e0aa43b3826310da0452086c0ed1ba234d41ff807908ca33647f380d5021a219c05495bd08220b840fe8e4d03ee38a4328871722fa38ca0fecdd11a6a0ffc095955b008607f412f81670d8e493c71c43b381da374469a8bf907fe01e42328cd906aa0ecc15c8359090656f41758df3015203141b281651c5222442cd948087672fe466c8d351b3a3f9c43384110765219e0768dd107fe37cc50b836502ca09949e643b39b3a035469a8bf900f203b46e88e3d08b211941aa83b31c52166c08a85131046198c4918e39244a1e0ca8f43b39ba234d45fc83ff1c9a04ac0fe815f02ce38e4a3593ad28c907f60d993e903f9043606a80ed1ba20ffc03c8355021a4fac410882502be059c0b2887110ca38e46f9841128d6098c156874f06110b3e18682cf0906347c076816b1ba234d46b98bf908ea05ac6b9830d015202c49af8e28859f05ac0768dd11a6a35cc71e9013049211541868465105a33641aa8d9d06ba0acc7f382cf01aa56f443383b31be50c360b58c6d105a336469a80ed1ba238f44a98d73061a106c2318d3501da3744ad2919f1b3a37cc4ddc0d507e23a62186c16b01da374469a8c6d1c7a254c6b98463105a33645fc83ff061a0594adc8df292a70d5412489ba905b31245e6816b08c63704a0793072b4a38a471e87170c86166c6ce83ed090a34d41aa841b08222fe44a98df3112e099471880a903ea07bc30a812b04163d044164e31822e3c344114dc182d612145e6846309420fb46368e3d01da37442428d35083610445fc8df329d60c325e6cc491b82533c1ae8465281e03b40b58dd11a6a35cc1248e3d0e32106c4a980e1179a587c82d4dc181da05ac6e88d351ae609241aa8c6d137638f223ac24906aa01e41ff847499eb4c1c6e0416b81da05ac1664c71815e3f24135416b82d63122158c28721310aae23c93b882d70aac231816b2b7a0ac4a6787dd1a66484c67a8df106aa120c1f88d1f277644bc7a88805108a04ac09988271c9a38c471386510b36391a0b5c2ab08c61f741ac816b0836503cadc8cf496630354289416b85560d6419882b10fba34cc6cd93bb225e1cd41ff8b311be233d477a8365090a532c9838e371c4e19bc2cd820d02d6034c4108114966311f415584630822503c909866901aa31c2216c47d16610ac67bb83550556118c3ee8c6b20c256f46f883f11d7a1f746f883f106aa118c07693bb225e04bc4029213090a0ac415c8595085a02a499b82eb0d9a097c01c8043206910b67e4949a856304bc3ee8df108f20fc41b2845703a61f2c6cd8ef50e6a10b4a6582b11c6e19bc0b5883310c6078cada82a8a0c31f746358f7706aa0aac23183591b3656e439a8cf51be23bd4242836507e2128420d93bb025e532c71b866f041605ac416c15f105a4182872d383200d3af620d91e299cb0fc475e42ab8fca0aaa629cc5309412f3623280e120990aae07682ab059b505c6e742ab855631243ee8ce5059a120cb0d8bcd1ae1201623c866902ca20125e6cd1f0fba03b46998bf7225e09245e68475015202c49af8e26900b477c10047618f5e064a23ac47505a221ac4378865100a0abc3b3964888eb1d6c3b082af28fe5922166c46506ba533cade8cf4855703b43ee8dcf0fba0aac7bb80ed18d635c47058fe31be209241b283f1059a106c866942923910b3622b945a85570b343ee8f7701da31ac7058fe3082256e404d843108ea)) (q (ReplayFast.packedGroup 6 0x1a4c3dc87b50dd22ee45908d050c96493c92c80990fba348c90991df09ea2eb438c92d72b3e13925d6cb1500f62eb2968c0112805496632595d506ba4764917959f0cf6120c69a86211a3e159c8098d832cca073a927cb210c96118c8f384a0a467118cad551e78902479a69ad5b90f6534166828bb896432c84682c7dd0fd234d2590cb21249e34143ee8d289a0b4764917923309761f7468287170f0a4b42590cb21249f1f746914bb788c23f742504b21a3b22c845db92338fba34b25dbc4bb24252c865db8099164201ec8ef5213a5961f5496351dfa1421f548524bb98f6a1b1436387050f7234848ef8d27242648cc5dc8d2123b234ac25d9235a54247dc0d88099211948ce8ec8d2b09764a84965923906f6340c917cfdd2c55487632495aca3b319248ec4ce78e36339a8efd1df242734cc8ffc7e31a6d477e34986e90c96477cadc91e7ab3e1eca8efc6c50e0a1ed4690879b23be479c69551ef8c96512433b51e788c2340c2328c1d08c6339c3258b27015a218c41988db0cf6567c32a8d2f09ba568a8efc64b23b3174c30f867aa32b192498a4805800e00140478804a2fb3154a2b8200a25f23a4a2b84eca2530d9c20595d6a13b1fbc577509b8dd61392843c0db2b7d420622b81e69d1311fc1024e4d8c8a3a22328c6512b912e9e23b8ba692131194a0746db88d21b6a223c6490dbd10d622b89088003111c0008711086a0bc22f0c47f0bc1342e0af8d0a97ff2ffc72650778f5e17e2834d08d09fa427a830c18328c93c8e20c8f229eff1b147bf465b8cb6197432b8cd489b31b3c26c503f80d6504a81ac12b03893b2606a8ec8a04701b42755013801e001406344218df21aaa079c42101e6408c08090b29fd74dec2fc4f77853e0a149374f759eea42347bb909e9d7b3af484f828d20e93f9e19b8d589fc70d041a68d3c9fbb10e421783a29eab005c00480ca824304840aa42ed847e0bb26c3cf5514963e2472b82931e9d2d166c38b449fb311849fc4a4988d22922041c671010504fe2d9813e9f0741448f3829323a9396e28092c09b0f396c15082a51f412fde6c38bf69eff010426b4f759eea4b1427a92d485db090c1764f7789e6424a7bac4fb0a024afa7a0d28320fe0a6c9114ef58d9a1cb2777d39509a21fdc36783a69db31b0c36383a29d7b0a2c15292709d331b1426b46358c7218d47014e8b989a38040578b70959b554c1d140838d02020c3388681159a08a457140838106085c5654e4da446495c142907e9b0f361c726828d054641ba726cd8720ee0a248434bff97fe41d4140906697ff0a5c145921a86d302bc5ff413f86d204fa723c6cd2af91e363c691c89c730e9c1d2846704b92c962338b249c6718e431d863518c938c690191db052247b26f9c03d1d15373e96992df09f6425a6e0c6cb09a103ce07b80f3202d368e0318d9d807202526cdc83f0401359605880ad180934e601c8ee294970e445254cdd99ba359469c8287053e3f626b2ccdd054e0a447ec4d39a0c60a4c90a4cdd99ba34e4141829b1fb134e69318285210d3376917921d051e41a2636cc6d19ba0a1c14f907499bb419c149921a98db490c84f828524e123f633888fd02ba2bbc1148ad697ef2fdc92a9259054e41b25fbcbf721020a4483d4bf785260a3c9424bd582fa17ea199c33517ee2f541998cde97ef34e46778349167d0cd65fb83349603019402e81ca86770cec636834106a231ca19dcb01160e0cec57e4c6d991a0cf463c4c6ba1ce0b2c911433386660cdc58e4b2b88020fdc58d4335866a2cac1a38b1697ef0d341a0835119b92b560078ad4866b0cd419d8b1497ab0cf41998b2e979b0044002815a974f198c0b78204942f1e3c7c14957a4661f6491a472981661c6c39448c18e36582244bd1c92b0a47ba402d373039d0dfe1b28211025e0dfc44b828510090dfe1b28457042204bc7a88bd506fd225e23f821102ca4f347a848918e6e44ea196c6c9065a1c92443d4292b1207ba3dfc6c10d921efa43ec65103e921be3a7912481c7540407186aa90d701940c948658e9e4652416d1550eb6455a3bec74f0e92454a3bdc0bf028207ba3b3c785026a40fa22ec05d263e0392210d0cb20a203bc88c43bd800e4c8a1c0c007000a0392157d4191ec10ab601c809081c70f4400d80e284db035c89442638efa0dc20b5c4771b45043662482af1c7a0e0413195a51b3a0d14086826d19b20354ad28d9d1a6a11948cf8df3112e1d9c9838e290e2e190c20d8d1f2baa10e41de8dd104ca11641b2952d07e22484493887111062194440830907720e0c3a7815f02563b64156410d855e38f4086838104c64c1c714859b2b4a36741a2846517f2086466c94cf281e34d403c8d3507da12149838e290e2e36742328411082e37cc44b8dd104ca11641b2816b03ea07bc30a865102563d04719887d084105ae1728f7f02d5098e1c082af1c7a35cc1a7871904c60e3c719863f0ece11741598d4b1b391d9e20d876688bb38f44ab91ff08b91d9e1c78e330f061e148ec8dd084c70abc71e8d730e320d3c1c08465021a2fe410c8cd9281e1d9c0708d3500f2098c9af865301524bf40958411082e37ccb048dd08ecf1d9c1c0c2af021a31b4109822519b22fe424295e5055e0434636822517f2084c66c84852c5637443b68e3d0c8e117c6b98fdd069e) (q (ReplayFast.packedGroup 6 0x52ec97946bd8d8e1b0444b83af004e363437487b50f721ab434887050d8a093c2ce884d0e8621444838853111e24442d5868b06f600cc04c836106c6067417b82b9111a101c02d83ab1eb2493c1ddc7ef1a060eec699468ba8b652ec1b0921b0d0b0bdc02d45ab8b561a2c35e868516411af63b192828d171d8c94b468586f61d8c3ea86850f0e12ec345871f05860b2c8739403013258bc68145aba48a4ac4977929306f61244203819d0131167637487b50f721a4436386c10d8a0ebc127859d0b56491495892ef00661af22d5c5ab16431d8c91145ab8066021c16392830d7a4a5a2cec6e90f6a1ee434886c70d821b1444b83af049e0d8c1618087245a491492487d5245e345a013c6c50d821a443748027049f4b1c3a4873b2591009e37487b90d221c143608d8d16420ebc36387b5049e491485092ef004e13d496b9477237a06a444683ab075a1e94939424f8dd21ee434886c11b1a2c841d788970d8e1ab43da859d23be4294833837b00661d8c12785ab20fd167637487b90d221c143608d8d16420ebc44b86c70d5a1ed427a80290b3a48f496d8bb90ec60dec35e928b0b572144429890712221a143c384bb0d16479c38f459d805251dc39d945b0e9246fc97981a9111a0eac1d687a524e9129e3f58d18875f1b0436387b90f6a0ebc2539213175a477a253c4a7075e363444b86c10d8e1ed437485ab1eb21ebc2ce94af17734b5c3ea92da8b574c7c922828324e516763f587dd09ba3822253c7b50f721b045dc83af9b1a225c36286c10e0a1ee4253859d075e4b8ca3b908100fe07345ef43af8b3a0ebc19886c10d8e1ee437486911c360a6c9a5945a8b3b0ebc19884a71b1a225c36286c10d8e37e42d58f4123de382c2ce8e109e831c142d48897075e0d8c1b092590572129c6fc8d8d0d221ba41dd8db107e237643d78e071c1e1cec26e873325b116ae25383af1bf2363444b86c50d8e1c143da8dff1e820d841b185ab057247641dd8e031b6212ec91c837b25953d066c68597094e0ebc6fc83310d821b1c7084df99b1a225c3dc8df916de167c9534df9912e37e46ff8d8d0e0a1ee492c92a30b52192c26e959f1c0d37e66c687050f7214c42d28597254d0ebe25388970f720ebc6fc9282875f129c44b83af1bf30d545b743af894e225c36086c70e0a1ee43da92231e824a4c94b828306f6495c6d88061075e59946ab82cb21cd129e6fc84a70fca35d2253c7050f721f943f792b521ae574c5c88c6f045647b21ddc70501321b0436387b90f6a0e9c233962f028e06f41798095094e0eea86bc3fb07ea374c86b8df4a1034d2c8405337a392475c1429052a5c74a8c95084f521094ad60868b8ca4b31c14a39523380660942917c493239937e63dc889706a637e4161849306c647928f3c2c306c537e616183632505363644b870523ce37e43828d8d23cf225c38287eb2bf1435e1b38ee6933f192cacf44a78f721ed43638fdd0e0a1a4c374864b2b3e267c25387b297734ad495848978dd21ee434886c1112e2c8695887490e764aca4ddcb8d0fc62e4244bc6e90d221b1c36088970e76516a44bc8970dd21ed43dc86910e0a1b1c3608b2117720a0c4dd8bb716b6267c1bd9276933f4dec4cf81cc93770a6c14a922e912f1bf437487b50f721a4c34887050d8e1b043628b211772225c1aa807d0b3e26ec8f390d7245f026470d50d786aa19fc86b8e1aa3cf4214953809921af479c92c85a4a10342243a4908a9c234904970928d05061d2493694bb25c526ee3dc87050d8e1b043628bb90dfa1ba43da869116421a4c44b810d13760d547089081245e374c9589283245a1d2412492b327c635d2840c59f245e374c1f88df50f5e120471d8d1f0cae31bc116863b0cea23cc41493d1210238d409585d89c37419c8508f4105061d2483a90a306321cf2708c07d01322fec119905693771f8c086489796f60d5444b923327f2357c6dd8249244e488438d83ff1c222f9c92c8e1b0fc6387a44bcb7b176e36ec44b809917ce01e41ff9053076a08944848c56912f2edc6dd8b7b112e357c2318359266e503cadc8d8f198626ec6ef4897976e36ec5bd82c304920d742418d1f18ae02b444b9403218e435c11683b507e20434add8dde912f2edc6dd824905864fac0e6871b26f6384492c8e1b045a3e6c44b545ba48a1d24923531fa63e0a0c9275449a81e026c231835ca3cf02648f395d0a82f19acaee5403a02659929fcc4611fba127a9f5c1cd26f641e69f5906b21120a0c83c53eba7d60a6c147921ea7d748c41429264a7d31fa49dcc7dd171d479e231864b23ce578a9afc7e902194cdea0783b4a647193c2e94d0580c24eba5dccb210d821b1c38287b90f6a34145dc809924274ad4991931e9a0b2c8436086c70f721ed46829337248a4ac45d68283052a477c939921325254cde59086c10d8e1ee43da92b5263e0a5414d828323be493c90987d5252d484e374806129ce1b1436086c70e0a1a4c3dc87b527f60d642b192590b51341659087b50d821b1c3dc8d05256a4c7c141924f24264c8e14d91dea63f1f5492452b58faa4ad2927c7d524ed484e38287b926f6267e4cf94c29a0b2c8436086c70e0a1ee43da924525622eb4141829523be49cc94994bb25da1d542d292e097732eb404c91de975b491414d92b096431b1436086c70e0a) (ReplayFast.packedGroup 6 0xc68d84db0fa61f4411f851d0d8e022a541c51d137d289e249840694431b44aad83971faa1e6250cce69054a3e2a4a7d42d129d26fe6908d1d0f0a33f24b4d41902b1253e68c8d150fbe345a340c3e3051e4f5a12cc2590d023fc2407c7d306323afa340c7690eb63e142bad0d71fe9127e73490d71cad1276021953c87a30a9c01481b1101d0ec63998ab884b30ec412c83d1093e1b1c3e987d1047e1c0c355800d105e3e1431184db0c521e6c2fc86810bc63c1c4a78575082e12747ce494f85160a847b1944f1f391a06513835512d1127621b843f093a1a0224fc3d10762096436387d30fa208fc38186ab086e10fc7ff87b9093e3e747c28681854215d64a7835714410f462b090d70762096436387d30fa208fc38186ab07a2003412e882f05be15d4399868111fa26fc3ee8aa2937f006c38b8a2b00f2269c20c89bf1d363a1c99d828f1d0126fe29e80ef1f7e53c475b48fd92e61c5c4b146818fa649222bacaa715921c5c7fa43b184b215d434086c728e2000c224843f294a0c9c34483b100e61cd45be835500f22a0c7a78be908262862344cd230e6a33c22bac2590d8e51c4001823f1e6215d47c786818ac216922bac7d30fa2042458f896105161aac3768f6c876336443ee8d8e84b3398c01c851b105e34e404c809500be188c26d86c728e2000c224843f0c520eeca52832f0832169430185610761022e38186aa800709642ba8e110dd21bb4a36837309de553400182f92a7e3ffc7318f271f3a3d8c0d8808a8aeb000c92c90808ac318b430d90d7049e159a2afc62d0c361584370855e85f3186c314857484b309640019259214a3f2a12cd2590006398c27d8fc681071a04041963915b905760ae88fd15ba2db41138af68007496401c82f9105e51b40018e7d1f95000e17c946d007220bc21f8d9d00ba188c02f820f00c209643448fb900063bf2344c4f31fe1096692c82f928da00e4417825f0d9a096421f8d9d00ba188c02f820f0c5a186c16f85670d1213cc8008ec31e163a5c29e92751e551a2673e8fb88b574a5c9ca433b8ad63b3217cc4ef06760262001c43f08920c947ab8eb71ef23c7c17c828d00050cee21f8d9d00ba188c02f820f00c2005492c87d308921f44222823f06763aec7ad8f010b563f2c36389bf0d560c947be86e905f20fac7eb83b7167a035c64545ab9b3a017c92c8f0100c23d6c02e8ebb0c4610fc2228689041e0fb414883ad07c22c6c06b8c76867736740ce837300be018419d86891ec63c1c1d682910b551a2692c84ef0c3618a473e8f9d2a9a1294344433b86763fc44dfcd9d00c201742778449086e10fc3639471065e578c1b0433b9b3a10fc02e862300be018492c84490c520c94958833b0dd21b9c301841907630ec47c785791d5d0ec621f844507d60ec478785791d410ec61d88eab1d6626fc76943b19a163d4c7b88f6d0bc60ec417e8d809a1715e47d39015137f0a242f18d0a867710fc22483250c46083c7618f891ece3c2c17c89bf082a3cac0fd833a937f3c2c7b3843f088a26fc7d052b1887e11246ce805d00c20c9400a87d30fa208fc35586c704aa3e249a083329b3b13bc6ce42e9a49e0ba440552978c5a186c4e4837b0ac9496692c929725623844378874f1ff14ac686c8fbf0e8e1d4c7dd90d71ef14a5e92c850109de368c731527581e2541292ccff1249f08fc3638608a4931cec80752398ed63df2210c7d30fa212cc2104e1b8ed61d447c749d78fa61dac3af8e5f13ae39a24f3d3572ac90ba67088f890de240144f38e9705d2386a4f3ce110de240147c48449086e02a417889e70eb23f7a917c749200918263e987d109661822909d47b28b147be0d78eec8d5f1abc4074e73863e1d02012c023004a39ca7dac4b91f6a1d1c7fa51e78e6636428efc53d0985435e3e990d6a1b31f4cb5a4fb59f8e3ed47fc86f11c21435e17093bea14b3fc427d8e62a103398c7e384f51f6937e66fc8f789e831eac2fc4e7d9f8e13cc7da4e1b8e9a4002708c7d30fa208fc25886d30d551ac625987d30fa208fc35886ab0dae1bc4a688df98ea63efa6c6c753201d1ac636686d10d621b743af8f688d631d7c35890109a671d4c7e84cf3aa9a168caa94bb9858e43625d6c0611b392c86367919492230554b15815a920f1c6c38c8b80912f1acc279941c90b311940f74853a6520a7c14991c4836f04c40db8f9e90a308ac135471f81b639f2360c20b07690eee6c683ba8d7b19b4242820a8d1705949e183f31c89177602f80370bb917d62fa95b68b57216435c459d80b60eee3748706875f14ac2b2437b85be202a189c04f05160212127c2df19e5016e013925900b61ed43dc87050d8e1b0444b83af004e4b5c951923d25b61d243b187d506f64b64945859d10a602641b08363111e067418983bb080d016e37487b50f721ab434887050d8e1b043628897075e009c1278d8d0b3a213442888530e86241c44789110b561a2c01986bd25624bbc04c8361033a0bdc446805b07563d6493946bd8dd21ed43dc86ad0e0a1b1c36086c5112e36341d780270d22093c2ce884d0e8621444838853111e24442d586bd0e924acc1b094bb05ee016c93046bd8dd21ed43dc86ad0e0a1b1c36086c5112e36341d780270d22093c2ce884d0e8621444838853111e24442d583610d7a0bdc02d874924ee)))) (q (q (ReplayFast.packedGroup 6 0x368c08042ad809e0964708946d249e1b9c15685192a9a02640a582f8867715b419d408384b216140278e110b56020c28c924f0dce0ab672e856b1cd9020e2c286230c3619e4210804f28da0dec2c292972aa629242d58e11008e000c21b8623087e11141e88525059e4e8c3d687ab055a521c157805d041e020c78d8ef31e56245478a444ba74651b2210c04f0b0a4a5caa9946d0da612c43e9862d0896188c30d823f27be108212cc04f1c221d7412c87650e963e243738f8e84b301cc2c2804f1c2216ac3a584bf0a4a1bc412c44bf8dce3fe225ec49d28e910869d183d1809e1b4c023861b0c525962189c49d0bad0bee0398449089610fc5a282a51b0d09663ae874b2009041e2b5900480ab15ac7c7404f80aa041c92782591efa013c2c2855f0eca0f447e64259820e0154927804f0b0a157c3e986b91f9a1d2c2ba4107809e01540838fcb06261d747e6410784b2041c17d83130fa65ad48074313809e16142af83d085f71d44027410784b212cc02785850abe1f4c22487d1087e08fc8008fb90dc21b3435c8e9708421aac7c485391ece1bc40839005064e0bec5a142599fe21d74027408b8eba399a027c05501160c4c0278259097a3f2a12cc6c7249e397428d947102023f42027c3130116013c02a80030fa61f4430d8629047e12fc7d68fcb09521adc36385612a7e096477285db1fa622642de88a10ae61aac3ea8aae8ae71b5c37386e90dda3f447eb8f5b0e121dc411e87f28ac301542b9870300aa3e54363804f0fa61f4411f86ab0bba15847be874d0e763f422b0c6c700aa3eb42b08a05144a14f474645dd847e1f443e986c70d5601547d682a1051e3df47ad856128be281475d8e8d0a7a03bc4b1457380064ecc7ca843f088a1ba43768fd70d023d6a25fc08b009e493c18990d9245d0c4e045875b009d09663e88a20820300e439880030892188c21f8bad1dc602547ad8ebb065e017c1818b41041e035c647404f80aa09647d68fcd0dc2435c7468f7d005a013c7e58d330202397472382c30dc23a34016804f1f961acc86b8f7d00060f442988573114a4d8440a89012cde3aec9968f5b051a5592080c6e11d1a00b40278fcb21ae3df400187d302021d4c7e883d1291a14c47ad857311460c4a027d0d71efa1b8474686cd00061f4c3e8823f097e3974080804f1eb61bb43558f1712f61ccc7e8404f82021f4c145804f062620243a186010aeb5ab47e844bf9efa146ca3887571fa1096600187d30fa208fc259924f04b23ee480086e10d9a435c74b84210d563e240168f670dae1bc480282fb093e12f625e8e66893f0a2c080804f2a560c4a12cc7d32d6a15d411f8259093e108436694450a22286224fc4bf1e9e0a4c25e849e897f0a341528e53097b14446d142599bf2000c11f8259097a363436684210d6112f635980030db23e3a12cc00312024d8412c8f8b0dc23a1401685730a620f4212cc7531ff1022e3e9855f120a01547e1924f1fbe022c12c8f9900aa3f0c9278fdf097e3ec435980030fa61bc4360875f0e7a3e0416f83191d223d7c4f384bc84b301547e1924f1fbe09647af806f0e8e3f9499d8a8284b301547e185dd1fd23ec4389924f1fbe1d1c12c4713a49e3f7c36e823d0d6612a425980030fa618b43e8844b0c46186c11f93df093a1aac7f68ee90de21dc444c93091fc9177602a8fc3249e3f7c25987d30fa208fc36886ab0de2022a25fc0551f86493c7ef855f0bba12fa360c2a3054e0a447c08e5f29763d7a2eec7d31de912fe3ad8fe084b34d2c7f2408b8e8e3f9202ac5dd0fa61b04b5686c104b2157c1e880552002022c3b28f88811739cc38940558d82022c40782590abe0f4402a84db0eba3da41498e69097e2c7a045c2590abe0f443608055089210dc379808b01520bc43cf8039269609723cfc75d14311bce3e98449087e1cec3a086f30649022e02a825909b64cb43cf803f112e3d3c152808b1ca5225e01f805504b2136c149828d0116395a3cfce85051a3a02389c56d1d851b062b58ff88d731f4c36682e10e5912fe01c808b80ba147404a405584b201542af87d30116542c7dd408b84b201547d8808b0eba3ee2045c6c704b201547d887d30fa208fc3a58fbf0dce3c5c355405584b2157c00187d30fa208fc44b80550d8e177429b808b1a35015644b8055025609642af861b0c521ae436885db0d821d747f485bd097d1b067ef90090a6e16f469246b9912e1adc02a803104b2157c25580030fa61f4411f86c11fbe14dc6938a25144634a426187130d5622843a586d70e8640143f993ef0dde3d9c806879f0d711b0644b875d112e1adc12c800315ba281474886c109792b7644b825915071d7c7c04905aa163f8244bc2590abe0f447fa46c1a6c2240444b40558c3618a4776955b0ba60152045ca250115015602a85dd84b23f6a25fcd2b0e2e349225ec02d23bd0f463e9950a80ab3bb412c855f0fa62b7429b80550d8e1c947fa40598ad6403a02ac5390a6e000c54180591a3a12f425f805507a23a5c7248051112e2414a77955e87a31b847d190011cd20f4479640558006188c21f85dd0d8201543708f2c80ab3a1c74b80551ced016612c84db0a39015602c80550ad62bdc740932d1d352c7e2b68ec495ef15b47384a83aab6096426d8003093a0e543668a8320212b7612c855f144a) (ReplayFast.packedGroup 6 0xe922abc5e3238112fe3378bd4874b0d9c20483a4897b0d9c20484b789020f8225ac48510e912ce20b95cc89633e6c99b44a5845a19d224fc6250cf5112e06d914e887f10fc80f80f5217110fe07f80f1206110a606b912488431b7c1da43d18a52162c2f0433b81e203d480e415da05e03fc85b401b8ec6432a00ad0ad01fe03d4433400d8cfe1a8c34e873b0676057434a84b3001a005454d8ac90a36168c3f58725154e25ec5478717145e0d5400d921123f647a482d87370af201e452b9123135a5694a2f841b04ba41e200dc67f02ba2a6c4bd833b145e0d542d18aa70c861c5c28d85850dfa003400d83d10e6e295cad280cb147a02c487b43d1a15a1dbc07f8f0d1219005633f86a30d3a1cec19d815d0d2a005425887dd0fca1ccc54b8a890a36168c3928aa312e628ac1aa920707a242b484890830a7a1c6c80f8a3b06b2502c79e8a5287a319fc0ae8a9712e60cec51583550b462a8c28d87330cca161437e807901ea269c80395d50836233c46281cd1092242c0af876f1d121c6c5058a3b06b251221d8c66b0bf10cee0ae833b07a20ec453d43d186760f444af87eb12e50f4619d84b30962148c28e85a30d461a54392858500e61a7400a801b0852193433d873b0c46195433680e508421f741e844298d461a54392800d003603242148a890fba2a3a214c7eb1546277411580af21a61d6c868442781ae453a210ca8f12f6108450883571b6910864bd8a8f096a12dc4a2821f0c6219b450843b18fca2a6a19dc4210d2a1a9c19d866d090a19ec250864908c2112219dc33b002a003400d84270c9a10fc06480e50762282c55189dd015e035c10990b28763112c19d84270c9a19fc1d8843f001a006c06487dd13c610a4553444b884e193421f87dd13c6084c50844498f321f1a213c427087f25ec3ee8972884f006c33d801508420cec0728f170cd61a8c34a872507a2109c34e86a70f8e1f143c18d3508ca1f745538a1113c6084c76e44278d3a1a9c21f84631a6a1f121e8cac914161ccc06b882c867719fc0ae864b07a2168c33d84270cda0cea21fc7170e3228d2210c42102ba2a6c3ee8a96884f057440989f7076a109a214c0af0e2e434a213c0d722423c5c4374421883612cc00a800d0962024429143d18b462582083c10725150f2633585fa87871214aae43b18d461a542ab8724872f10547ec437b89064f9219dc0151d4d0c4e336963485f7122cb1e42f98c2a4bf2174c5e321850576006801509de02540ae4259858a43da0b8c171157a1f7456141718fc61fa4564415d82ba13bc2d4817082bb12c4259908102ba05c4174825905f213bc17d95d10d461a74259855921e21cec07f92d90e6625ea17dc6a30d3a12cc96b873b0e924b6217cc4b10d461a54006801b09ea0be4325864d019243bc07f872511fa4b1a17cc4f509621a8c34e84b5096e18c4335873b259213741d842e9896612c4156d1f723f213d482b42598966424c0b884ef09ba1a8c34e85a50c96567c55c873b0e66428a0b8c4b3096205c4846909309e2425a0b8c4b3096205c427c84ff257d05c625984b1258213d4969415d896612c4b55414b8916082a094c12b18a9042e23084a2821320f42134107a532178c8d2409787920f0a045c133025e3062041cd01182604c45d7408181de020202cc0590106415c07b911e8107042407c902a80b344dc83f80f523c9015614c804f053a4a02027d2a9052a4a3a012c70b08521c92001c0551fb6013ca3680030f2e013ca368003072e3e74aad954d2aa6145c28a85090aaa154c7318ff11f8e3fd401291ef054e1aba001c04f101651b4369861b0c52000c24e85d719e6554c0fe8419082e05747934003809e000c02c954c8007013c00180598a2a1f1a001c7c7009e51b421b8445074a052c405817108921b4c48c82f1013238440018f9d088a10fc37486ed07c6398c25f80591a122ed434483f706b2343a02cc6ed051e3d8a02ac08b009e015470886ef0dea020c02c89c91c35016602c8fcc80ab015404b808b0dfa112c0274055812e015402786d30c3618a4252831282031434a5840978b0a013caa9929701161dac7c2408b80aa013c04585191fe1022e02a82f90b0a013c708946d008e55342d5808b0202041c0a5809700ba1bcc19d4107886e11143cb83a48117013caa6939500aa1b4c3148085894a12f202ac08500aa013c708808b05d204067e58f7d0dce1d647e8408b810a015491c804f1c221bc470d408580aa020c02789c91f9a493c7da900080ab020c2c2804f1c22136c02a85ab13920164373852480ab1f4c02784b10fa21b4c02a93ef1c221bb470d810680ab013c70886d300aa395c4eb87591cce1b9c7364055810601543b587591ff2013c70886d700061b9c8008f670dc23a5c011810080ab022c0288083009e3844a3680031f163d3c3708e85004601547c48e1b05f6021440487430d0a1d0202ac6e700a9040642d849e8117020c08581031f161b84742408384b20ab4045804f10161c44224843701060bc408081290de50406027880b0e22112421b808305e2040419d8129809e51b402384b1088a18a411f812882030be40808fd085f3013c2868da28203020c388804f1016112421b82f1009e0404286946d008e12c42228629047e15bc75d812980ba027ca008091273a05e46f981288203)) (q (ReplayFast.packedGroup 6 0xcee19d841b0c0327043f589c2867719444f489e7067619fc34b800b00261aa4324898f0f32073c30087c68677004c00c86df01ca528c19d88a30fba281c06b873313af084c89248a3802600640728241047e283406b8213222a445c141911a8ca319fc4f38013003a193436f867b2b3e187c3118a190ca2228c20d89d71a75228e451821f1381194634f86970016004c354865101292866326867b0c3e567c33f89e90d3e1a5c00986a9142e2864328d5030a3619443cc87c70f7a104c3d94a1993d2090411f905723b60a148e64a178d3e1a5c120800b002608fc04a870710a5284632594bc90a7214c99491dd050a473a4f4c9e9145127be239821f149d0cee4ec87dd13bd057619d815c93d31f7451649e792de1f744bb498f80160074324864d02b51d8632485af1e264c5225bc2410026007412284810ec212da07dc0fb131d259e06b8f0282d71e840b5494192de259c4a08647225e11fc4bb44b78482091425b49c58f421fe24e1c7e51589270654287dd151526e609881331381157e33181670abd10160ea866708090dfe1ff837e935f04cc8b34993a98a48f24c0c63d07a1256e0c1946a880b14a4aa140fb92b6284407d8a5b1382262c1138405003a002c0a9801314ce458c0988a61284e26040cb40fb9422256c4e0898b080a0074005815301f6090c009824513261134242819113d2059410891909327262c3118ee10262298478d82292b32298a4adc405136a256c4c989b9138a1284009801d090a06444d78165232126e64ad89b89327256c4c989c513731f944ef499392b626d42508485135e08644a0495b936a101400e800b1422054c07d8243048a04bc770844d132608941088227128e12144ad4993936a04bc00e800b1422054c2029162930358544f74405803a284407d8013080a06444c084852672264c4e1898b035a3c9a4c9c01d0016054c776498193020fcc1f789929303262c1fb8a5a880b00740058a1102a603ec1208243048a10144f3844d1302262c4e083f714b612144f48165042245624c0c01d0016054c1f983ef12fa264c2428981137224f4109915893730fcc1f78993090a260424183ad127a084c4dc49e79db60eb476a4405880a068c4da4405880a270e1f989b593521f744d144059422262c0d6919281f7075c50889e7003a004c0ec81910016075c0a989b501f6263c4e18a5907fe04bc76f40fb83b203ec4c589e907f2059477d40fb848208fc20280fb003a002c0eb81530486004c1f88f3b1dbe09244c4890f05e526d600e800b03ae054c4c289b51436287c09783f31dbd279e21e81d913cd2846005801d048a08fc1d183a10f2e0552505c5a30cfd279e1208013003a09144f349b9aa02090411f91d7238a445c8b0837913d2035451f49899466262409789b893af075c4eb49f7848208fc86390c9050643324f7c7e70fc22aea4f3c3e10ec31d841f142c58596474416291e885970b2c16491c693c7297c3c28a9c93bb10bc1f049d78902119499c49bd89364ce24d9c97d015a26223fcc3650ff126b62c495d8934f02c40578c2c920f241c5998717166d25ee0078005019125ceacc879892d71f2431f889292c7122ca2049618cbe163c2c1c4dd0b05257e08e92fc801b122c00643d183aa0f424a2c4650c9a560c48692fc923f16dc0c285fc921b1af444c8812914b58cc45284ec920b10640e448fd8bae5a4c2e9400d8cda5104006820a8abf086c23982019c8a08020f3c55f03cd236684393c08a43059c29048a591aa210a253c4a70fba1f9468b44a7894e34da451ca070fd627ba450c08f011a007a44cc09f007a0032385c699081a0d9c34d868f102d020603484e680971c2c37886aa8047012c0118080912f19aca5042e7a83e5662130c65d1b3619d201fc03f05ce0e74130400d801a4c5a402c00d100921be0068b2490cf003473f485b801a285a0bcc00d02f11e4600687908e5f0034397483f801a3a52160c00d058120b60068f288ad300342b44817801a26ca40ac00d12d5062e006818a901f00349b94809801a53023f9c00d27fd1aae00686aa803f003400f479fa70e1a64297476b8076134a3acd4e707ca09da3a1c7430e321c5c6a047439b861c6c6a347298dda3d62389c281052e394a384c0031e9e3ce41428e568de71cdc3998d988db31cdc8f346c18262079235cc45f0166585a35bc0471016205ca8440278dd2009c383453d84920b4229dc53b2322414c0d091628a77456c81b819f2089020e04580828a730024a1c45378a7214ec879853721dd14ee29d853d258114e697090f70a724b1a152cf83054a416414591dc854b0a94146904e8d63102ca8c46af8bc647e2353c61b0c4619f208ac35500f2045234ac4810d291a8e20493a08d3b116c7cf4695881254c2344c47f09d91a1603c83490a251a0623f8d5a8cf3481c316d1f90af2447a2e1d3b10b860a5414c828124c5170e2e182831fed180628d80948bc343548e982cb242105c6629809a801b00340b845dd8912082a248c49123e1176e90a92210516418a2e1d255050e4a122d5c45b0e5115d641a820286f70d641bd456f835e457202ac63b045215ba027c055009d15ce31d822d123d15be33a88cb086915b641f86748ad711ec59845618f2e26f21a3c249068e48822afc8d90b8515162c48544896b118425a43a588c2) (q (ReplayFast.packedGroup 6 0x1a9600589448d3f002c40246098016182234bc00b10b505e600581788ca3002c3c8460180161cba2edc00b107d15a60058744896f002c40b433b801620520c5c00b03150a26005880e848b002c2b44243801623ba120c00b0d55007e005801e80af015ca2940138c2a082a005c0130c02266c005809b0c0108fe144829520bd038e3269432803b0acc6dc401988a21942009c013157e1f7455d40138fd2004a005c601003a002c55d80138fc62b12005c243003a279c34f800b0d52006400989d9044a084c4d18a070eda121440995bb156629c40718359063e28e406380ad158a1ecc3d087332205038eaf2835c8027007451489e70d4a1a7c34b82410d521194562801314a21cf439a823f0902121453880e3140e099406a9134847f29445628a29133624f2009c01d08ca1934514869f0d2e09040058013047e00641ac8e3f14160254383899b19b9090e00e8019048a1194326824306b228a471f8a0b142d090e56286a50d3e294439e87350bb6090a122c01d13b2279c00580191452285c1228a39018e0d7405684831cf239ec4de89f6848b00744f386a50d3e004c00c846306b2250452885a30e7e039c956401d8c020074230833a803b279c352869f0d2e09043548245047e1f743f4810d133612842408485090629d4506871d01c6035400e83a1145a0994899911707f212dc0a189a89337105c00e493d8d4a1a7c120823f0e7a1cd449e93391f4a3dac1418f46927b24f47d382831ed9212e0d490568fe31f9c5c843db8f4a3faa1eac3db07aa113208cc23f003e0afc3f9884b275d014e08c80530fe10be617c820a932f1accab2498f8da61272286c03b0a1a52621b7c7a906de0f924c5c6210c3e4f1479b93709313016ca3e46138c8614a430949858e2e1012014c0292425065e0048005032d20260ba8808809f013c92041ed83da360a3c8c40d0f2115ce2c985728d83190436046b98c8a1ae2182c1d906091c7e19c871e816b000c05a472d8cba1cb24bec0032a19256e209895a92ef00dca7c491f8cde247a351c4810d4525be35f923290a3114c42849598cd23a224a6c7211461251e0018f34927b000c7a449178006393a451c0031e71205e2438816885711542154791890e1e42416c65f1da10e1e00183868ecf11f47a14745881a20b2396c221122d1c960018a4a859f106416745b38b6617522b0cf23101615822edc6010bb61214241871d0e5a281ca80872512dd1cb63ee8a0d2a0225dc392c0d522491c7652887dd14a9176e30086a50d3e2e5a140c5db05020a5c837465188e62b9c5014573866e03642b9462d88ae09aa2f0cf051ded153624383ea896f283410989de893f036c39b85892291090e12182451e5e3cc422642cb8c3a127a163c2871ca50b1616290d30596431c16390ca886f057c2f3433b803a1f743f48abe85db1ce406d930c855b19741108ec88117176c83d828524a9007619d86010d2e1aa4156879905da002c00e81590116262c4d0898513461e14120823f086e192ca63897d0ece04d48b8828522ed10de4d186a50d2e090411f872513361c5c93f9253050a42ba176c00b00260242045c33b0c02022c156800b003a056400580130032024417681d90cda1214579867b279e186c99c849b0333066484281ad207106660cc81ab22f50bb60cf8013003a0bb42088190833f067c0d281ab22b9067e81c819f20910bb6009801d096e06448ad853b034e4122156c08b0676002c00995990caa19b41568a0b136a024435286970e4a528c4f38219140e28344fc87330c861c5c00a42ad86765664336808b0016004c049869f0d2e090411f870718da25344c2821913c903ee0d881a52359022e00e833b0016180407d846502a60bb435286970d52022c33689732b3219ec325872d0a9a0ab44c5897d134204d438e42ad8ca229844e8812f0e39022e300833b0116104425b408b85da002c00c860101f61194063801d0676054c009823f0322022c24d9427131624f44d990c721760de4866408b803a004c19d81910c020bb4005801901f6119406380910116228c07280f28117180404d801d0676002c0a98241047e19acacf96150c2e17f43dc93db14362614045916681f70bb4300833b0482002c1218013003a091411f80192b720ab40a980c7086e185c30a861b0c3a113424284830322540431685fd01f612643dc93db0bc2253207dd42701f518b63008243086e1874122861b089a121424195010d521a5c30a897305da002c00c82ad018e56e419d869f0026228c3d987c10932178604880f2886f0bb40058019055a031c00e833b02a61a9434b87270d3e004c11f959f0cf619b4072936d294618b48b585e113110ab6300867f2b720bb419d869f0016004c00e80190c9a4d7421b959f1c7e15543368197141603949b694a3012618b41569199194e265a176c60105da1934acf84370cda004c34f936d0d4a56943a295010cf10bb630084632b721a7c12186a9048a08fc33f89410c96282cacf867b0f66188c312844d128e0bb42ac82ea928f1a7c34b84990e0e1f124a0c6a50d2e090c11f8f910e4a0bca451c33b12b224f44a089468e3b45a48b6878513c61c7451b45b98e6645aa2a6ca650676268c4d78aaa886f1934acf81d70676002c00e86a92b3219f40ac89250b724bf421b846b0a9a18c2328c9b922cd) (ReplayFast.packedGroup 6 0x7e423f84ed0a0a0ed44cc8a0327a229b4b0c8a5c8a0b10dc23f89bd0cc21f2c444864103a620fc42084ed116e234445881df11de177425484af095614144d489650b8201cc0af816f0f3604ac46e841b038910de4de86610f9623bc2f28541128215fc4e585dd095a26c421b881311c2034c4a18803105915062a0864b0bca26f433088ef0bba22242bf84a9095e1a94a63812b117a27d44a488e70b82260c4fc88d6917b17742a0864b298e04ac2f289bd111212a425781d5116e23442e045418bca26f433088ef0bba22242a088bd139a193435288e713f626bc4ce48bd8bca26f433085dd111212a4257892903aa24d445c88bd11b6235421b864d2c0e531a21bc5dd095e12ac4d884370d7924d647784a9095a57d2494c9bd0cc21f2c47789a28a83177425484ad1542276c9ae86a5015228242a081d5116e22e22f2c9bd0cc223bc25584ad0bca238440189a48bcb222431f89bd0cc2177425784ab0bca1e844ed961b14e5239e2ee8889095212bc25594c708ca04ac8cf85c111a2236c45b85e503aa1e844f648dd8bba22244bf8991026a1a544c648b38f921e6c4b245dd8a7e270c25784ab095a2a042ee8995151a1f2c33088b313e219b4add8a6b0f42179446e88e70b0a514433e89c70c662742473c9c3151a14fc54085dd132a22cc4f895bb14d612bc25586610f42179440089350556238440184ad0afa1ce40698963148122ce4e185dd132a24a40ea853f15022a3433087cb111215fc53c84a9095e12ac256893d112626a445b88b311cd24f644489c30c7e2a1a494c9c30afe163453c48e782be05bc468850514d617040398413206923960af80d3020922de25784ad0f96198447245dd938615fc53c85dd11c222dc4ae899b13bd177629f89c315022a3433084af095624f42f389f102be05a433685dc9113239c4e188891519239e4448929128a278433f858503a6192425784ab095a566436f8655158e283c3e4864711ce200c2be80d712f1259625784ab13c525164448ab0925322244948ab1071e19340ef857f0cf619fc48689ab153219542c2893d11c222dc4ef897892532224464c53f156d222650b8929111219b4352959913a522264de892912e212bc25588c913fe26c440d8465071e27acadc898313da05a423c89c51112179a464c57f119219fc2c289450c9a11941c78d1f2b72259454a4945925225124d2c7330af5232633f8585137a24a44b884ab095a1ccc2bd87dd134a26cc46449bd8a7e1f7455a49718a7e198433489d50d4a28024b2c48313b124a6494867f12ca1f74504496588fe16144b88213137924a633687cb0a7e19fcacc86df0b0a2aa432589650cc224a454f45dd8bba29aa50bc9c30fba2a1a4dac47f09db084427649a98f9619844e0499b938615fc2c78a789253191449449459352276a494c4a9095e12b40e980af1335165e29582408a7f19acb1a89c3136a2a34335899f136a251455289e1158e074c2bf8a990b2e12a425784ad0f921c5c22f853f117222fcb0a88e512522ac43339225141e1e1425a8a68936b19ac4a289b503a61f744ed49b58e6619943e584ab095a20fc46389b4938312bc25589c0941b19aca2142898512007c26785d4940f192c36f49f9916e277a4fbc4e509ce1a3c00284d493d3135490e49e78dea0ea2006c46b260a02e497e80bf0019279626984d1000a54524dec0d71379278e41f955893bf12a4255807b0a09270e3f289c293b312b45378a4d01b6252cacf8aa893a3074c449457f8afe1f942bf89c38fd62b1a2bfc57f12f215fc4b8c7dd12e1270641f88dd0bcd243650786a513c115fe33f890d0b0a168c25484ab095a15fc5438a8d138229f22bfc4af095612b42bf89fb15422a9435287c90cca1ccc4e6857b03a6191cab3457f895212ac25689c3102615fc0698645015e150445c88c3118a20f42be865f0cca2adc563876d1bae08944d549c3895212ac2568a09141e270632187170e66199429f94150af515fe352857f0e6627822bfc4a9095612b4352881313b6034c32187170afe505429f49bd895612b43339385040526e62cd8540933755042a0490d921a266a4d7c66303aa12bc256896b135d266e33f899b095612b42c289710cce035c2be88cf109226dc56349b591de15ea4cdc99b043225c24d9c801127926be46e893c93531f744f0499b9336243633f8a0b0b0a199c48687c903aa268e25484af095a190c47288b92be92686325937893372694563899b0cfe168c55086450c7a276c556838f0fca2a1a4cdc7cb0cce075425784ab095a239c401867f0b0a15f406b8970928b18cc33d494183aa12bc25688e7100612ac256857b0afa035c3998978927b12bc25581670bcd24363ee8aa491df161433f48a180f20ffc0dd48999a2e2dbc19e8d88841f176c107487d81da2e3242dc0af1d9203541a288348b9f15242e7939e8ff323a47c387f8907f12b42578892902f312c3ee8c4c82ab00f4a4e8154902b154c6e0480f857e029a402c805210a0a14916480585060a3c8334791803e054c0ac80b910f91e2e021882e8e8b11ac0fa473f85720cba39ec43926791cbe397873d173204d45f1473d825e04cc628472f98762f2c0988db68e3b1ba402d967886fb0df43c5400b80162262385c00b1141012e005804a801b002c00646ab80162432354c00b0e15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118cb0781eb0a82024c2d58e3b08c6365c39a85dd18ce0efc669821301aa10b4422919f10ee34bc6f6826506110efe23183be8bbb07ac2a08093084e16ac71d8d970e6a118c352930719a6388c06a8669135a233c403919f1a5e1d9c1328dec8b5707ac45e41e988ae07a2213c1eb0bba38da0f5c8db111220fc33e85ab084e22dc0f5483b8d2652a23c9c05f033507ae325848308be191c0ef80930cfe106caea95e30cf6168cb1584310866187c31088e50f06558441d80a920261564a0181cd039e04ac08e81ed03d6066c3c9878f107a12dc49686992a661f5c383831919ba1c64671483b8f06117c32380930a8225144a485d50ace04ac38887d7125620ec62a81eb042625024a4c4cf0ba23b3a4a2c6a10ace21eca5989298076073a472c7c10f8e1c7401348b7911220fc24195e5012517964bd9400884f236c444883f0cfa077c049854108364d0c06685e50e56109c8698213116d236e04988890b5620fc33e86bd02e6204c06f866d08be191c0ef85410cfe106c36f84b52b324d0c32585e50b4a1c2c0e7812b03d620f4496845f11b6239241fc67d107e24a24a0c0ad190524a62a0874101d224a437989d7116d20fe2d58a07107d24161328f6e907f22242d5867f0b0a19f42a089050fba191c6cc8e2519aa1c5c41f4905920a024a46dc7dd1282489233ec8890cfa120c0498d1f11b519f604988890cfa106c46d8465260e05c233ec5ab012622242a0867d11b615041c793452c6a195449488e50de61f744a08dcd08b2401c9bf92248cfb19b4352848518663174af195992c56118c6318c3f0cfa30a24a1c2131e1122263f588888c1b166c30649419b9a1e14717477b88d61dea1cbc359072d1a363fa868c927b106c9a146118c2255ba49ad46d0acd24a606b80d919292436a2b9644920b106ca2442dd85ae0b74226467d8f0a449a2f2c5e5016202bc61445e59ac602b462e45aba6be15022cfc1430391109e38b87191ac5024e2a0842701260d5c1a783451c0e35b4ad28d968127109c45e85410bca109c5f9890d012616ac33e8cd31c7611fc3348a0b1c2e01ec2cf8d5a8cfb2fcc486864b0cda1a944098c6701a6165433e95a50b4635b470b84cb120a181c3028821118a16043998e3a921b08c44868e068127109c34a84271c0e024c6698d970a8238ec2168845104e03542d58bf30bca03a43a08905255a168c70b40938bca16ac2138bf30d4a024a2d5c4270b5622f670386958fca38ea2d5c4271c462fcc2f285410d2a334c2d58c671c7602bc486858b01ae22f403c8d2e8b5715042f2842717e624342d589291b2e0cf469746958a8217942138bf3121a16ac19884850946118c6b683491a5d16ae2138e230a8216ac66986951b2e38ec4948c67015e162c06b88349253109c7118bf30bca15049ae95a527fa243c6b6872b0e363a7c69746959c7610b44228803110916ae2138e230bca1504352881318ce034c32285ab2b4a3fec6b645ab884e388c2f286a518ce365c34a85ab1ad91a562f286bd1026121421384630d2a1282486c2250432319c3528cd2884f1fac21347fb815e2322082c7d1274d0036326800c80a70414029468d820a1a323fac1050ff510a608287f4884f109c214483f815e084c30644298fba2fd2213c4291112179441f88db084e150449488b7044a1f7406b8595121a118c1ac95bd1a6237bc03c8355195524a632582250cda204c06995a50cfa1614486c6470fba132c6b74427907e236c21385e4920b01ec7a244278a82089404980e90e821bcc21388b68127192c2a0866d10261af425a80652b3219f407387410de6055c2d1800722d6024c397807b20b920fe46d88e5107e1502473c717148923963ee8e2491c3055c80b90bb00f2020a46ec63f0f0a54b246dc7dd18d1235e23b816511a304c48be48c9a6020e4a41fc2250c8e375c05787171cdd10a641f88890bca4d7405484650a8210a424188b709460cc4adc82190fba4e4c6f744298a8222dc10c80e90e821bcc21448bd936e411c0874835906a26da45bc7dd19a922ce1aa8d129163147437a8a9291131f74704460d81aa044c4108823261e22ec3068ec8907f0c4c2f2482d8c8e23a22f2c5bf0bc91a566cb8bf30a8210446f682af2c523ef469745e5821a15022eec7e31c7516fe3f187e91c7515062a08b888aff1a5481f86a28a831f745c5453f8916258c105850582e6176a276c6670e6e036c9e09383135912b61ac84171fb10e963cb83a489571eac3d382408953118cade443782fe02ea060d43b0bfd02ee05d80c1003d07ce0f9842f2c79103e0be81431209081e24585db040d041621b8105081d10de3f184368027121400994c6886f041456387e91581103e086896c820b12a4207843711de1774444857f095612b454c89e1121a11944bc80d71296041453b8167233e26aa254c4371191103e21b853f156e10dc254866309da103c0b389aa881f177421b84a90cc613b40b78a770902057c444864103a6103c8cf8431158e22cc1f244ed911219040e989c10f922b1a257cb090cf512a621b8a0f11de177444484ab095a204c47286bc886f177444484a9095e1f2c4de8661086e074c32088b711a213b44d489650b8216fc0af87a1025604d43c186bd13da0e944f544ed937a19843e58889086e19040e9883f108222dc41985dd0afe) (ReplayFast.packedGroup 6 0x4d0c15c848306b2000423182ea92bb05a44e242e78c920b9a041c19d0105223614e888c894b18ec252495b853a54424a7c211225d196632c8674857b1ebc15e49458e2e35d2470cfe71b1522265a680db16250dfe1bf8b2681bf037c15447b18f62537238ac26522690bae39282ea8dab06a48dc46878c2e18542fd467d8576029a2d4c03b006e1752270c05f00c6577213fc27f0bf50b5ea1d897b05ad12ae2aa82ee81bf24d4ad280de8207035c06c8c9881bf24d408180df01350df683f9283051e495a146d28325220a4492b40df926a118c08195bd01be19c47a688e10e82169c2d4894d094610e414687b90f7619f43b3428d846a480c8ed828d23c90b5ea4e81908207040c49a86710e820b5c47085a70b5225341be84c70e2a1c0c27087c50df6148c2ff841b2af10b5e08180e9126a1d0423180df0ce225144a6823511c216a416b84ab2b723d34258851b12b63902255c2e105be189c36387670a1e1454255954528c218542b346278f8a25943e342d78ce224d447085a9046a1d044a2894d0206118c06f8411082e126420d8237129e146c28b851105ea506444485ff04c61e9c3db84ab0e421b5400182d705be11343138686929f01e482b48e1820603a406f88e0928b040c4b648e18b262572402c80512d20a6c147921a900b2014930482f8f56016c383478d8f1a20bc1488f64905f473c14191dc8cdf00ec26c43c3a4820f0c14e828324dd0f0e954828724bd0df69cc894d0d2d08d63f491fe820724d42428463020612820c2d5390bf1040e49a894f090a0f0c20b876d046a037c081866f0416061433883bd02a64f542d3859323f9040e49a866f090a082c1e18103077a53f2081c935082e1db411a81570822253c277866f090a082c1e181d908c6037c5798eb1077a0aec4a2899b0f761ee4417920b0bf2142ca94823711c20df4081905686fb47d48b2924106fa48024cdc41702ae10447a682371336214c04191669337553c3ef85f70f79253e49a876d01be19c404c85a90b2641544a78236933350ac82b49958c2a18842b349918d1e537a4c6c69313071a6c383497faa4e17fa4bcd1672412215e2de91f68eeb076c42b456dab1a0bba156c65d0ada0ab2224c775089108d6983823492e31fa46fa4235926a08d420b8909095a25b606f86710b26169c074895c92d3201483a4235a60e08d24b2c6d109551b3623186cc846b24d406f86710b26169cad2895d01d253fc337876d0469257688e895b8fd21f8c06c8d9e929f01ecae2494ba306425c0d091b88d9b0ae41ac934305d6127417886cd05d52526139818f28d5251631494e108990af62558263057925061b2812f2a4524d63f787e30fd2383a496c5af296924ae30b86150f563d043de84e109c64e2a48fc0d701b23232061c4670185241630b89fc91b70d0c58b48c1a8764f2245ec6f50dd2149245bc5af0bf201b4a2148b38b5e593a31cc6390c76312a38ac7ab0e2922667028db327a23132444c69b0d1e1eac3cc87bc8d631ac405e801e83a3074457a8adb025e2d5a42cd54d2c060bca117c859045e2c6242cc3fb07ea2d3a41fc46b25f91fc61b8869b04f91fb6830944512b51c8e30b95168e431c8c39082408d631ac400f47e7abc224d23efc82f28da148a19ec351067a362a3c0c0031f191d9e38187050481083e245820e8b6b16d42fe4745a8da546c2e947158b5e1a5c25584cd26451ac63f994aa8cfb16d43c0467381720fba2eec1830d610fbe0c083ee85a302e4168440f80c653621f7c177003d037e15480df044208a63f187e919b507ce00f870b2b81062e3f48cba81bf07643379647045211ac98381f309160ae4106820b01be062c05f8ea503de1d14021861b05e61134ac5957283e707cc154c7e30fd22e420f9c1f30eda08cc11bc7e30fd22fea11ac4851dae11ac0738eb1000e1e4442c41f383e608dc33e82350fce2b8211bc1f3046e08cc49d41f383e619f43f687f0845f0fbc58d41f3845208bc3cd96412c8e58a420781f30ce208dc33982a90f6e253c2ee8e0f1b16376c7028db304ca1e1493b45dd8fbe36246ec889912090aa63bd964102fa19bc79281cd0552177409b801f013e1d144a786170bf653dc28892df254e0a44936422f8ef659040be85ff123e50c40348617003e027c3a24229845208bc11b822d0fc63132117c229213a08a4117867d8fc62dc22eec1cd039200dc77142298eda177433e82290d2b1f8c570467d8fc62bea2eec22d04661f8c5cf45db802200140ac45ab806e25a22a6c2750a99141606b857488ab035c3338f110e664392168c0bf003d092e38a824b05a110b639b941a884f1034a8c43bf87fe06e217cc737135909e640985050d7907ae37b87b2812707ac19880932baa081e0f5854106ae22ca0b9c48b057211ac3bd8173040e176c0bc8279041905ce0b9813705f107ae21381eb077e35b40498541085a319c05684551c0e38ec2d58cd304263ae22d5c5ab1b2e02b4add8ded0cda120c36f95992c56192c7168d2f1b96388c09a88c08b57116c0e982b30b56334c1098b608b571cd423e82b30f96121440995bb01a637b4ab783652c56372a22ac1eb0d2910b60f58427077e35b40498541268a372c2d586a508ca38ec669842d2c1e365a216c47f03aa1f2c22a82b30e6a0354ab78365233e37b21dfc0930b56)) (q (ReplayFast.packedGroup 6 0x24d2155c2ab1bb127463f58c40939b119c4e642bb857652aa3d4c035079916c63d485b0939b10643cb82cf22521f1c3e0836b28f107160a1962512aa02fc05c861502f20824a1f81c48cb3164c32c49c5842220b2327c47b2b850a263278288935f0d941328a0302de4f322cbc45927c1158e2b193a5099a165a4cec009000a066a4a4c949133a0a74141927a933b4934148921e92934ae4918828724c90a9e153894905360a748544949a1120a7c95c42a7a4624934153906a928741a484b48f7808a1352149d0a125ce0a4c93948df80da064a439d10d0af246aa346c68d11be0aaa423c1972849201e4398f508ee701ac0e6468d8cc2211a2c1c43113b90db61b6813b2bd516062c081b1034e412a2c0d08b034a46ba24ac47f02de1e8460482aa8613104c0e642b78b5e23f20f3c64106ce53a41d1812b0f06079a15ac58d0b0509be06d8737174e5874a0d42698a5223da133c40b04dd046e19f87370b1214a438b86430f920754333847b135a564c46388cf08460ad415b88bb1246224c42488070a8a57ec9128205061200b435d87730236099c134868c89274e0c5d34491892612542484493a3d2124c943426f86ce4c6a0a3d58929f6073a09cc139028e007a084c26f277618dc084894317d904264a48109133a269c2ca87dd1026034c3528b9d0e6614a433280af0b02231cb0a84b510522fbc4318bce934f1f7456f499d8d4a2b84b0a959f096a2e7c5fd8bf10c662f440578717134d25264ce89c712922676ae3810892a3036406b8ba08af71ccc986410982122fac3ee8bed02130424049857b133a1f742238950933b024c084857b0fba1a944d7457b8af6111c4a4457ba6ba11942bd80a915c22fec32187172b722f6406b85451aba2e9a084c99d138a1f7425a86a5012619843e58adf17de2e745e785ad03a602bc0848862938b26744e289c78fba25424e2c99d0fba26be23295b901262b7c5d48bd713571ccc06b930c933b267435284b517f6190c38b8ae117e22e7c4d58bd0933b024c4ce8948935702bc4d3c7852a5a4d24431499da6ba15ec0548ae117f62fc42cd87c9080b190c38b840492a32b7c5d48213173925265708b9f04262eaa4a1c7dd17d510162d6840484a7094c00f48f78cbe58c247ac457128515ee3528baa88f311e4332857b05561f6c26d80930f3617e241ac35110690fd647a83f5271d23d65d883fb178d23ce32485d68a7b14f4501485b9092184a41ac3f5092d19d621982bf1c7d183630684e482d70d940b5462d8c5a1d5ca8e462da3d61da4907460d81021bc4a22832886870d0c5e0835715a50d0e1a1834515ad09be9dd863704de18b431b860d0e5609bc38b87dd106a193423286a51756567cadc8bf5032a19d45ec4835819a434c41a80b1015e2e5241acacb01662b42306c60d04de18b63ee8bec8c1b09bc32187170fba18b49ae86a5015256943068baa8c5b18b4ad28bab178a2b845cf8813068a166c05780d3119118b638b86432b4a183457080af173d18365e28ae1068a1832137cbfb17d62b7c137872b177a2674058862d08aa2ea2316c6a5222109be56f8bfb17d656945e1883517521a9440984b5173a034c5e780af04de4bfc3164835868a166c33480d510b620d45ce80a926b919d60b791968cb70b4498246378c6e2f843f58bfa8c6f1f743f28bde8b23317c38c8c268b0f05a40b38ca884c33d549fe819284af095c61e813318b5095e09781311b7d06e62c882608027004c4d1405596c602b46a64013926a06e44e28055135e16fc32b890907da18dc2c382a9046a19d403c88f51062004a02ac1b9138a16fc32b85870fc61fa44d58055096a374a0dcc9c50cb608a40dc8587043a18dc33a88f7104e08d41548951134906e60dc8599055106e6338896904ae08a44e285bf02ce087432d86370cea098447a847b08fe20c44d38359095a0aa4ac381b9046922ae23095b884af27142df865b0452059c10e867112d218dc2c3867504c223cc23f8829135622ac3f187e904ad24e60b481671949211e0b487a126551aa63c2953a84af18dc66d8c6f02ce161c12b453d908e24e41554257843a098402a847b08fe11dc12b8df4883f107c135453582d2059c58243bf857e27020ddc77502b106e603c81b90376004c1ff8da6837701e40dc8caf1b4e059c1df41b982d2271a009c1bb037204ac0af8012884f14d42e042eb869614f212bcdd31b3e1aa46ba41878f5e121c0eb8469081a0bac1b38b55084e25249cd8241030e19449888257003e0e8c15f839a93971fa45c049a38fc6268a4e3c07907f206e24e2c7e3134616444e2493b8fde24ea4e2c2370ce2037c39582a904663c844d249c38696092491349718fc625c24d2c6710fc626924e0c48727e926f657180b315fd26de57680b11841062e3f7818a93671c5c60549b18fc631ba354c4090d5126be11982a893571fa463749a98fc6269e3f48d9e934b4d7c6ba49a38fd238aa156c59305590da60588368933b1c5c38d8bbc93371c5c38d8c8484ff09fc2fc4999934e2bec0598b3892db1ccc39b8bc492831ccc64c488982062222156c2210559184e3e486128ec319ac3b04199833226623c0c45712810e6e1cd87808b3f10542cf401d86720072425c1a71095257623c895c92d324d4624496581be024a354c3591fb10bae24386a88003) (q (ReplayFast.packedGroup 6 0x166c4c24235845208d43ee8b12846b08a411a87dd169908d617c822908f60ce423295d508360cc48cf83c10fba08d21e0c465233e568409b935d071e198c98380b9077e57442d6870b039a057c1e080df13c10f0606f8b82877f1f745c3433984520cde3ee8b7085f3004c0868013277208a2156c4bb228108a611482ad0fca367a156c2290fca336c15682290593087c06a874101d203aa156c22905531f945c8423780260432114c23708ca08a415482f916950aa61148237055a0aa49838465233e03a43a08739059232140fb8cad1d8e10aa164c7390e8211f40f3930d16ce353c95683390b4621e46ef88cd05690ab611b846504520ab416482f9992e467c4d58d84859308a411b846505921cd48cf8cad10da31ea164c2ad045208dc1c7846501aa467c1648739261a26046f242c9a92a37a2156c229046e11945a58735233e2d9c4368b26855308dc114801308ca04340098b49161e467c1768b64846f08a411b826da60e0ccc1af825381d21d04399913b123e2c1c3a08b3f0e66573a11bc22919762dbc6c48dff01aa0d1411b937728c61cac1af8eb51aae1c6c89c42379bfe26047014233923e44ea114c229046611949838b911aea336c6cf847b066e467c1378df4846b2ce45898b4d04de2da2119c229260e2dc44708cbd1b1603541af822d81d21d0444842299c1e0e3c074865f19b6367c7158e3511121d040ea87370b5a18f429482f91d96559a110c17b297104e6233840b077e04e41b394e91eba094a10ec9dd1619085e57180d9180107de58880d9192d079e06b89de83171d344b340e181b62ba2009c0131269037e0ea86348027004c06f84b50451037e00980e1055208840c580df139a24ec25682ad1351038600982a90442062c4d280e10906158468f871f0fc617a4419930f03ce024c2ee865883cf004c15482210316269407085610e3e120c68f87e30bd220cc98780ad08b6105c23085ad085a280c2c2859912e2268c40d81e71d261b8472140e180260aa4110818b043a26a410b872d0fc653cc4d140138b4224d41648465055208b411b823300260dcc11a807903ee08a4a67930706ba03844438657134907de1168237046a0ffc16482a90466004c32e81f7134a25940fe80c502ce04ac366820108f626a20fbc2a90b260b24232822d046e08d415483490cba01e411981f7082225c406b8fb683ef0dcc11b80130ca60b0c0fb823504920ffc154807920c63a8c02e826c859308b411b87e3086a20dc418812f055208cc4508234845b0aa420d822d08ca347caea8909233e120c114897113520884a6689a512ca26bc11a422d88360aa41b987e3045a57542b984832b4a12844d282350862092416483c112e20fc40a391c885930b243f145738fc60aa420d89a90c76503c2318573134919669b5897085930aa420d863b2686269416482288c7708a432e863b055208b44d48ec9261e23c432c49eba6d627bc6ed49e38fe2113232bc249209910b632b842c83ef50a4ac481f693c30bb45b149df81b62d2a4eec0d91925184606b81672215132e06b81138226411c0ff445180be064a164c0d70995015602a82c88617036415983370c220c2a1fdc45107f60d4424b49dba85256240f849af87e211ec4d7417982f208224eccc231872092460a49d782ea52fa4c1c44913061e62486c467059d124e24982b490db0d944364217842e243209cc40b0271235e10888d692a3067c8b342b58cbe0ad246cc66711b123867f188e091db190478c42dd80060b72354c21911d9173e31f86a886e311cc4a8421d86e60872093c12706e10aee05e82ba8027067400945518aa2173a342c2190d0926de39b8c3690d71c2c98e801e859326dc622425984b231ac1648bb884b3491412c929280cf019c43549d58836073214bc299052e42624e5c0d71705270638c8e2a936315542ea49418e6e25024a8c47f08f6362a1b6c17506d90d1e1fd8346928b26645c1486d87e221b240dc3671eba4e6c3288e831d1e206a49dceeb1c6524364868a1c919725146b445dd8f5e17721b4c3691aca3202435c7a504fa1bb4292413986ce3d7409c83bf83ba0efa42dd62529e63d549fe819a80ab02bc02a418b86e6062c49a84612c4d1cee97d873a903f4f9c43544a5869e33a21a5c35306962cba216c42d0949206e1b389c100060e8a3f7c4f925a91fa685390490bc6424a3bfc6172bfd1d7e9cd86508ea707ac3e247018e021d7c3a6875325cd1d7e976875f25d119c696685e3236118e640f82708c6b216c327418b831608da2dfc6930d1e1eca2b7c9512afd062e0c584612b7219c44d4821d0bbe065411482a901aa059c3a080e90e6e444a0dcc56f2091062e10e89a90ce224ec0c5847b0fde062c0b385bf0c7206e22dfc18b103618d40dc421d8b7e08744d4877f01be0aa439689a4843b1dfc10e87e90442085c4e594f30fc51fa610e877f1352268c06f865d29e60aa476489a5108220a4b2287e38fd226c210ec21d0efd1c7e3f487e31c69087610e89a88d2b0cdca0d421d8e3e087411086948e3f037c154871f13491dfe33882288eb34da413f411b81b6046a25ec759097910b6465964486730ce421644cb8c7608b426543718efe0dc24e9c0af015a3502338c9d30b4319c415487e326be374a0c4c0670311132e2d084ca917b22f43d949d3896a) (ReplayFast.packedGroup 6 0x2bc6704229885e541a106c64d12a907d687081e122e507be3f58cce82e74f1c27394b1179a071a0b6c7eb0fca31ba0a2c6af2415050e00a8093026f571c11b410d9aea11546b340ed8aaa555a05dc94301764b7c27f92c48177140c72d4019802a024cae38013017624f400a8093260e1db408680e9003102ee00a80932b8e25a2014c77b08d64bf40f786730e4500663a085a700262d245bf849f161d005600a801927e600a205cc015003200a41cb82670bbe216c2cf4029802600649a2810d002600649a28b6d0fd6006420c934502860054137817329e6589424593210c2a0834a1b81ce803300546a5801900521fac028c7e51ba500a61908019802a352c076864d01721b7cb1a867f0c3e006498380bb0052014205dc64d028a26c4a31405180a21f746ec8b6f135632ea028cddb16e2356465e8e051c1e1c6406b81f511b900a63f287eb02d9006601480ed0c9a1b7c05c87e50fd600645c8402981da02e405d819d0c9a1b7cb1a86550cfe1614ae884ef0052276c1b187dd026d00a67008ddb16e2356465e834f01621c6c29480d7174e210442288691176209c401824b05d615142a181110afa18f40288028817703b432686df017202ec25387dd1bb232ec1b283f10e6612520fac921261e2e9a00cc357003105b65c88d75069a00620a0c66d0a7d00666fa8cdb0282006205dd377002a00347078cbd1c0a0ce45b840b981da193420996350cfe187c05c814502da4ddca3185d5039e4ff4a8140b981da58d431084130c9a005405c9307061a282c1b180bb1dc6073c0e6800b03ea1f1c2ce87c083eb52cc350856682832e4410f8cda817303b4209864d2ba202e439589db06c6050424884a7068e1f94465414186c61cac09b84a70fba35647008717138502ee20981f5028202ec21995828283104c24381f5064a0cac9a6934b2ad61e643e183df039207340a08094826f1cac6ab8d171386355c38d8dfe81730914982877b0172004443540bb861a02ec04a8137039d07d62438273114e3d720e2c44d2ae61fc49a6873c83131c64b0440ed92d2352c00a40d5a0ca3b8c8954015802a03b49a280d5167606243528465071e32246bd8d7f03aa198c2d68d7d2bc612046bb816f0f42035c4ac8235261906260769345002a03546bc87e51afd03560c487dd01a905fe0e28b0281ab03b406a95d5066258d432a84652bc612049ae80a9071e1a940c49345002a328c6e48da7111216b40b78ba701be21046e28869260e246c6a440d581da193436f81f5031203b49a2801502fe035411687e105da36820bfc22903ea062407680150fc24d1469f8e7504da36aa06ac413045207d40c480ed0c9a4d1400a846b048a4c14983877b26ee02e497e801102fe21ac3fb81cd1f660354116c7e11939035606a87e11b5a36ac1568da8845307d40c480ed268a00543f08b5083eb03b43269345002a36cc36f80ed002a4d145ae82c9194506260769345002a062435284652bc612046e98ca105da36920c4c0ed0c9a1b7c0fa80ed268a00541148ca1031236c2114c22906660d7c3f28252845307d40769345002a328c1648db283eb03b49a2801516b507161768b4e831303b498280a9068211c433180d5043e23bc2ba40ed80263ea40c480ed083624240e2935f27d107160098cd71be22e3471e80d5292903b60768229083253ccb1281c52642185416682b3045a07d43c18f3311d507d61a087e103e908b600994f3045a3832166c01329e62e347138d71260638f2114c01504510626b0d8013002a03b447d81890c2a1e6c9908daf08e20b32076c013002a08a413782b301da0be410f87e119b10be60098015045209bc15993210c6653cc65c8e0d07a237f2159c01316da1f845c7426f8026335c43e826f05650b360098b591ba2198406c87390fb624dc43b88030d2a221467a8d448567004c705426f843e2e32114c01305990886399929c802b0054189822883eb004c71491271ae5062647d86150826590c0bd848904420f940c48431281607d2114c013045204349f44229802a0c4c11b8228845b37f49818d54845326ec32686df002905b60a2943d082605b200ac2290fd600520b6c36d086e072200ac229002a05b43ee8c9882db005417c822d02d908d6420884312d620042b885ee845b08b4ad0812b071e08a43ee8d951a7a1c642cb422d84524d7498380a9071e19fc2c287dd0f9236542028d9282db005411487dd1b15005611a82f902da08b400a8465045211643e4867f2bc6467c2c2846d0e6e1f746438caf06ca0c2a00ad35d01724c1cad08137071e119411495d52c6a106cae882e50caa1d048cf870b0e6e0734b1087dd19a2333463e8caf0c7e1c5c00a8ce4845b05b411482058fba32f20b6c23505f208a406a822d08ca0e3c9ae95a1015204acaea841b06621d048cf80e9040a11ec3ee816d1ad609bc6f5416d8f0a18fc159866303aa354439b8ba7092605b4420420588ca467cad0813726ba02a41c7847b01aa198c98380b92ba21c2c0e6815f040a210445d8923078105b61b289230eee21fc22c85ad0f0a18fc4b588dd0b8a0e0c1c2853307e205b21e0c7dd0782388432188e6878311643c288dd244a1d24694913f1bcd0ace15993d8845b08d417c822907820d7c19980d504590f069bb87dd1c0a0ce631f85ad260a02a498387c91c02)))) (q (q (ReplayFast.packedGroup 6 0x433486990c7053a1972203d5c5073e106c9a195d50662192c36f959f025202e439d87dd1986357c22c8b7a873f5714aea87db0c961b7cacf835d0db204a423180932b72101c11342cfab8a19fc20d88e51156089cb158483096a0b3c094839f0db2101e29e9610873f1f7470b42cf88c258ac21c82cf1156120cae2867f083619acacf86170c961d64777839f0afa17f43e2818127190e7e1b9819d0f6a0e7c8f6872f2406101c447890323b6265c8fb439f8f1a3e5c1cf80391d9d02e6ae280b90cfd0ce621a883b0f6502e634283392c361f6c329959f071e0ed4094822701261e8490595b701721194406930726ba56842ac91310fc61b642419483082e05649f38339071e0ed433c47e3876a14f49088c7f0e32330a342c3392c361f6c329959f071e0ed4094822701261e8490585bf017206549ae95990c3e19fc2ac891922624c8c3c787b50f6e07aca4184830db2478490891f3241e24548cc43398e5e1f6c3f1872f067237ec3328b6b02862f6c2ca83131962035c23f86851a1d1f8e9838d528fb75744ae2472f8fca58b22e7c3bd1dc5080609595a10e5d04a63ed8e1902522fa43f085cf0e763874326838f298e586c662812b044e329c331847704020fe469145cf9c3e1f840948be91c321fac6fd85cf1b7a105c25a8cc502ce1f8c69147ef8262402c7cf47e39156089c0ca93f68b9f38744168833106e4c3c46a85cf1c2a111c66286a916f91f861da812917d21f846fd838f0e7608945be47e184622df2094c1290fb758b46fd41299c3238743ed83b5198a19fcaea841b0b0a02e439d8b7d1c3e0cc40948d9109064d0c691962b1ac2254c6de47db9c3a19fc58486de8fa31e84113477b95d602c461e475f93a62cb21b4c369137a2c2a3a9c19f002509161228b1c84f32bf45918b1904f22c723a8c3f91b411d2e310867a8caf195c612473b98ae1f7462c42279bbe1f746f0421b8436089c571472d89aa2c84269471f83be1cbc62a8dba8d9b024404c80630a3912f63e48529112a213a213c367090212f2114d5e704511096322877710523e7c09885ad084a109c44946c1a6b21e02357c9e3065d1a5629489b88bf31a5400945ef9b9e17bc2fc90928b3f1d5c8e145878b3e161c6f146a58c9244b4acc46a18e36164234ac15703310b0612582c08517251c451828b122d197632e8ce71a4d197638c871719c10a6614c865d244e0a8c926465d853a0a5494d4299a50e4ae414c923088570b0c21589448caf0b0c32b8af1015a313a19bc65d13d10aa619b87eb055119ce59f822715d1197690e8045232919663ad874f2159195e0588af0866f0cdc5b7463f8462089440b463ba36e4a8c0d49092816302bc05883cc8c6b4aac31a92bd0eba4aea31ad2ab0c6a1d4495c46358e964aaa2fcc4f7213d0ac69208f77056241ca2f7c5030fdd17a639b8d9e827f4acc0d391be823f033c08f813f1599177630b951285d71e3417581ad0591175642984a68b8b49ac93c85e32341169e1fa8bd3179116862178ef88b3f161c0b28cc88b3b1f0401387c6833f067c4a890570342464a084c2110211166663d87dd18f9165e3f287eb19b5164e335857d8bf215ce30b959e8ae30a1425345618e661cdc6c9455f8e661cdc6c545458e4650ca2a1c79705cd14fe23788348a6716bc2db8158893f1e5c8ca4491ab32055a094c2130cc628742b5884100e620a409481ce879b30b43ee8c2a84f30ff4099855e83db3d643b9827c821b0d6424195e31a3e19fc0a3827906320c5c40983cd021a192c505959f0cf6124424f81ed0dee33aa24fc83b086a153c3a944918c3e10cc2188f5d04ea07b4350855906da52ac14441ed886654cc34b89830d9e1b0c4ca87c503da4dec0e4410d862e0c64066872b093e14cc2058491080a1f7408645338a66150c29f874f2579150e8a980f121f914fe14e874f24a114ce8e891f1053a483224fc0cd0e560d1c3da849f02ba43b489180ef20b5127e20584912416124e3ec9206879b19fc3e087c726f61c740e6427986b2051c33f83cd0dbe09e432585a5011e20121e6c359028e120caf18433086219fc68f84930c96282cacf867b11ca187c24f832f07020f3477184350a9e337224fd34d269655ac3cc87c519ba44c42d48f5d01290f361c083cd1d9e52cc4ca449386b21cac249834720f2124425844938e561e344a48491880a084c6158717184d1226241846106ce1d7c1d1447d846e0e5a187c30f07a911ee2cd8c7088e30054ae3809288b302b475c443782ba416c86980ef224510d63479390837306e48d6442da7021cea215c999015a3182205c8cb0e362702202c99b19021c6466543d198fa086459443c187e60d943c29350871f0e3c3528397a7d226ea1c7c6a5046d0e162c091f2835f06bc0d8916887070d94097949686d726442a7434d86d61064b3343478a3616921a0c5190076135a084c66302ce2342009c01302110ce60098df6864b004c5fc432180262f92186c01316f10c2e9ae80a911de043a17ccc4b015e37fa175d18522ea0a1c8b742c9859248b2166c45f08b22baa164d2af050e4982159cb13181a08ac65e42ad813e3c72137cb6f0432084c5ef8143189509b633589a084cf084436042538fba32ea125c7d10fa60902122cb2b07f22d7a11ac265067e496a116c22d181e02c460b422d815a) (ReplayFast.packedGroup 6 0x2bd41e684bd15f1122605987dd166d110e3ee8b8082bb4d0c39584832c56520c2ba810d0886163c0ae4443a416124c2dc410b9416066c2419483056a172c9e48a0b03364d0c2419483056a172c0ab872b02161f04335955b000a0e04a1d84430ca2122499d862b0c3a18bc48e45cba86a143c44b44438e061c1412594dd27420f8c3b381570b96110c39e870d29a50ad629c82b48c1740a48128283204d0bb606b80d918e5066e3818ead0f82556c4bb86fd023a057c33f809b0b0a143c198874106ba118cadc84a1090a03a42c9809303360bb42d0860b0e22193e292876f12164c3c4028b170c9e2bf2176c03d05da00544bd460bab0612c433c8607887e25041098c1f0e6a3042258c4b1087e18164a082130bdf1ccc4db45ed87f25754aad84832686347caf1962b019a1cac4888093086210ccacc86970c421c3cb2f831907c614f42ba810d096241e42c7c40504261a822bac72b0cba08b40ae90d28a7b241c83c92f116521e8458d43f982825122176c2b50cda0e3c25a8447134217e215ac11d032a586c2bf8152836f1ccc594417f81260e3c0ce83ab032a4d7405495a1025611940db817f0906569425184a106620fb415a821905da0d943ee94cb164e2cdc3a4960885db1f745ad42b58f42059429e920b0f7221920bfc19d02fd06de0ce84172906120c0bfc093071e0eac0ca82b501ae06240bf83f905da2c5a0bfc1b7075606241c787410e6604fc3ee94cb082e2d2c1b2817e856b0e3c1d58195012606242c782b480f701ec00e42b5974e2114401866326ba02a4ad08575056a1d243ab812b08ca149424195a509422ce45949609082e2d7215ac2b5135a00745058b828aeb11dc331816726ba02a41c78465043223bc88485750662128c24180e88b1f15ec0494189831217b41c7864d0e66163c3ee8ba92b3e035c98680928b1f269c0c443498b1e00720c4cbfb1776004c9838bbf26ba2b842f680a92b4204ac1a485ef03122f422f7c013260e119420b81708bdb17b4b0d8bd88bdb586c3ee8bd68bd7258400e45cd8e560da420290d28b731cac20590d3016210aa25ec5ad0979167e5cd94328afb1be4037866b26d910ae2158d688a871d7c3bd453b9a2231e422a8d188a4f075c0ec821b9726086c583821115dd149639987371699137602f8f61288e064a25dc4e7278e073496844ad839e066400943b98a760ee40dc4459838e1d4a21ad1bf034a428a1ddc3bb1899108e36a9096884325040b386f2817702ec293801c877704c470243b9834606a481c43b580064e54aa68549268d0e7e1cf87690b3d0e7e8d4874f234d0c8602d86c30f810c3626e801c859f04bc0988d4280ff01fc00e42278a4a17bc00e420180da535a0f1cf75003906be25d801c825317b430585ea81733b0409c401d8e5e57f405c873b059e0074094801d059e06bc009864b084106be00e81af01721cec1128b7b0fba1f820d7c01d076a0b3c05c873b2c8e089c0d784b5088e567c10086330c96004c1128b7316ea2dec5a9845f0e2e0f020d7c01d059e02e439d812986420894186401dab8a04a400e82cf01721cec25a84470e3e08049e88c551c2504a60d781291b7606bc3ee8dbc82530e7c00e80b90e76115c416812f03c604a46af80ad16f504a61cf801d01721cec41688e90c0e04a423183b9044e56f470f83590e662dec6c7859511b10ee605c873b003a0e7c09788e90c0a1a2c094439f859e2fa416795ca835f06bc094839f0fba0b3c5f48129035e02e439d801d073e1a0c70a439f96f6384c70f801d01721cec1678be71f3e108c34e8d5f095a2d846c741af91565714b0a80b90e7600740d7812b18aa089c0948e1f1c2e06de399853c835f150cae24129803a571416780b90e762e94661882d18aa1a0c64f812b0a8632fa00ec01d10664c3c167812917960b3c25a84588253571400e883711aa20cc98782cf01721cec1dc85df02520e7c6dd8c9f08be121435e844702be08040ab8db70fde06dc47683ed0faa12840d7846319fa587c14d915e873f20cc98783b90bbe04a441b88d5096a0eec20b839e877702e439d87830f2e10d21dcc0930776118420b83b9044e15663d783670f8a1a8c76c94ac877700746de87dd1b750ee625a865310650076419930f077200741dd809302531a2409443bb83f20eea00ed5c5059e00740098a07174900761dc85590252571422383b9012602e439d812f06e60b3c0ab881301a620cc441887112ba089cac395b908c615f43ee8d5f003a363a2bed5c510260c7c2dc45598772330c3ee8128886b23b465f43bb859e11621dcc435044e571433580b90e76115c1b98837110220c41678559002604bc1f983830f02091c3c183b92c26121435e8813088e567c0af8157125606cc8b183a900e617342be89bf077631b21dcc837110202e439d845707060fcc0978365106220cc441930f02ca11dc7a883b903660a146914653a61e3aa4b094559933e571222ccba517d23c4456c4435ab8a0dcc20887af0f8a1f04361961513050dd60578374880f527ca7642cf859e571433f8b0908410b3e20d82cf073f1f041dd87c6859f0e7cad282cf0d8651c436c9206873f0b3c36187070dda1ed490595c52baa106cae8864b2b3e0d740b88129090610c41f187d101250b3e167841b01720e7c9a19561080e195c066872b21a2)) (q (ReplayFast.packedGroup 6 0x76e0ee81db0e1505ae06685cc815711f4055851b0cfd02ae09a847d03821ee4055867b0e4652bc2c540ab8cd6426c2c5408588fa070c2ba80850f760b9c1a0408588fa19fc09a816b0a7615d4a58803b08fa07040558ee30b4a530c04984af0aaa15240a2861f058a163c2c8836105de0754a3682550109164601d82b9065e10bc24385a110b216fc042458f882644c2162c36310160b149ed8cdf0fca33a2257c16b095e11f22c6c467130d15d62ba853b026a0704a5787b90b17051404945758a7605ac09a94b10a7b14f4901453b838211f40b5853b2b3d15ce18691f88a7b47e427991f68a77185c391958f0791125e3db82e682d715cc09a822108fa05ac24b853b0cfe168c29e453b80e611f411081350ae6024c0b5866308e60d5c2ba449780e611f411081350ae605ac0498663092e282c33f858508a611cc1ab847b0a261f944e5449780e611f411081350ae605ac049866303f2282c33f85850a760d54340810f1c0105ae04983ed0b16125c5b8841308322d7c0b58b50892f125c3f28b28892f114c23983ed06a6125c44d930f1406104c3f28b688b172bbc3f28afa8aeb035c47785128ae711f40e085068a7b311c22a8c4c821f02bc06b858b021e2084411930f1052107e20f8a4e8a0f19ac33f867b0a223bc2277c4ef17f90cfe335833e89df2b9410f8c14842b084c10a8b1c881719fc23e433f8ae617ea178c46705e10cf65bb847c866b18643a542358ce24afa09ac135044208a6154822905661f941294229843e084c40b422188e211f209ac47d0626088423e866d038204d4105848b06c208a4115841913a108a60e0847d0cda082c245822908322cea114c1f5038211f4a5b866d1dc62684a02847d0cda0704a5b8ee3134256ec105848b152210641148743169e2c6439582348443070423e866d0416122c1b081c108fa19b410594b703ea3b8c4d0940504421064114426584ca2c7419f8b3e84cb0d541a28cee844307d40e0847d296e070c3368ee313425014add820b09162a44199820b091603442af917921d649740f08c151886099461841f5838211f4336820b09160ef4a5b4135838211f4336820b091652dc1b08135077a11f40e094b70cda082c24583731dc62684068940504520cd40fa82210e6643aa110c72b0442241c11580b10b2107d6395840b084e43a209ac47d2b760704336820b09162a44a5b81c309de34645b88ddb189a362c19e826506c245cc0fa8135006a5014702942f1dc513be23e8373038219b4105848b296e173c23e81c10cda082c24594b703862684047940506c21ccc068822929f60ccc91484ef13b108a621d842f045113be39980d122f2078487544c589de1312261c4ef0985137e27784de803b141c00e407780ee0072293c6ff00391406280801c80fb01f400e45038b1a007227fc4ff003913f627e801c80eb01d400e44fb89f6007227cc4f9003913de27b801c89eb13d400e44f389e60072278c4f10039132e281801c897b199c265442b9e2227aa165c2cb25a9109e4cc842a88131024213411f823a047a258c435240d0be617c8b6e81bf199c06f4493857219d21c1c457070512260ce852686831b141a04443849621ba200c40107fa0fdc67c43f587ea169c5d9443f8d8a23da0fbc5392849079e0f381f68847108c9534437a88616bc0c2435fa60e0d7a1b4cafb042a2dc219cc9b318090b763d385b4859746ec2f192ea828b05148c942bd8b460e5a15bc2b908c6120c22641d58c960bbc67985648337076c32586310cda4f9a0c8c55f046214920bdc17b03221d243be90a901de43f20c8d0ab22aa03bc87f417b8cb21d3c3ad915701de440202ac05512ee05ec0c88523044e168c0674191823a4edc03687c50836104420b810d0322111c0ab417b8f8e106c2088417021a042a02ac70512ee282c02a819b0cfe0b2c28a84710f6a4764aea867f0f724dec4bb817b056e12d4a2488130d561db43c59343063e0ce415e81d5100a197215ec90706d20f8c83c894509122b9215bc7b526f61ee42c2833102f625dc0af82b708c258ac5db817109060b84127874101d20af429283e305ba4bb21f1c44317050b7638b8b112b2e2d2a15ec741086e0af421f89410ac2084c38b85e90e7230d215ed057223e03bc3c442b78f724dec4bb86fd023a057c3c5815b133a00f41c082b708c64d0c15e87410b421c4432784b105da181c88f417b92ee04748cf848102f622ac231945512220e043c582b78e560adc4839079164e1f7459442b7900a15d20cdc7050f721ed4505810d03361ebc1ec833b056e14e425a84470bf10ade240811d02a6118498583a31d060b849a182dd056b1d043178a128337043408584b5032a230432494350a2a24b2086c38f2b8e586c0ca405580aa106c20884170f76042c1c795c70569042e0ab88470c920ada02aca0b12ee1c143e0955b0336120c9a19483019a042c33684b51026111c33f809b12e61cacaa8831f2a52055ca6e8593012614f40ea840b0e861974086824912ae0fc402a90df0fb243720ead07902bb08b487b410b9416066c2419483268603343e0955b0f0625dc381811d021619fcaea95e30a1e10c439585930bda024c0028381133a1a7c1f1933b02ba241c1b4894503aa110c32186450c7a31921b4d0ed036e44020eac94506d219a40ea84430912) (q (ReplayFast.packedGroup 6 0xd1c38585050f8a203c0f580d312922bf40db930c821706740858211035d037e1cb95990c3e192420b80df2969042e0d783970c920eac32281df08ee059412387dd16ba253c36087f90a821e0c3cd931502162832123cb91100e2d6a012c025170e1f745c24147804a0e5c0fc8447077e0e32012c397028e1af401280130836109402a81cf011e0fe2012c397028e204c069866d090a3b5c25a85bb07c6077c0ce813102ae0b345ad8b910cca1ccc4d688c7105221fc43183830166091c23195a5231200949de42cd83be04c41f18645059a1c5c1e087dd16b906be58987dd1621051e1cb814708c2105c250848301be130c009813107c61d040d7852501d205fc1538055220d06be0d792348a4347dc95081b12119141659c86b91721130e0a384612bc6120c3a0852501d20b168a782a783ce1f744444147858a106c1cb867f0b760eac1f1842508ae241c395814703da2c9c58a959d163107b615383470e0607b483c42a788922524153868f1eb1115e20d83ab2b4a09dc3a0852508861f744ba8b13169a046c594444381d22d2c59381e70e291096ae88396874f106c1cb867f0f8e1f0438e81cf039a015447242c5858a004a1bfd5a50e810b16162845707c619141bf86c10f0208444408b11124e4892162cb0316b60b145ae437f8f0a2c441bf8b90871b0e5c5c2844716210e2e23b8a1481672e0457c80b3166d09fe425908484cf3b9c22141b58fd637d2016c641026216b433081d302ce11fc10889b5129e1484452884110861e7441487771062200413385c1036a179c21286bb005a13d426187fd0f0d042623f8108823f0c3494540df84fe037c230838b071a033c7ee811f2c564fc21c6c3a70cde12b21c5c27f0716033c5db438b84fe1e5c1d3427f872e554c9ca827f07160e3425688f30a2e177213fd553072e58544059343072e554c45587410a4a09fc486850484ff05fc98c801282ff04fc903414fa75a09fa06fc397268a004c0bf8b83072e56840a78b87071e2c4c23095c7082e024c5c884a10b5a059c24180df169905fe0bf961b03871f745b3417f872e4d1400981c32b8e05fa0e1c3972b42053c1c784610386571cadc841701262c14250868d09061492102c2a908fa4d140098313043208c465d847d268a004c11883130432081237fc33b07d509165958244880310041f945c98a9201142e48e9886270c4c23e46f391b62c72371c35304c9064e4bd949f03251b6632594888dab0f3410984048d9b49ac27a90748d87421495084f5254511ee371847a8d574b0484b84f525a518f631e928a8d4332dc0b28dd48d3b23dc2e4852f8d1e14bc0079386886f009c21b469780da504c0cc425384a632f2349c7e504a91a2eadb94a7278e4cfa344d3ed00451a1697392d709f642821edc66b0f4a0f6c1e44681a14219e6963850125cd19d685092c709ea4b5a338c4ff258d19a6ae3847c8a5f1a44266852e879b1a841e6412f98ca04bc32ccdc702623102167c2cf0799195e03d90568ca746c40d392a0881b10343cb951e82530c340944495892a024a145c28b0e261c22282c19515aa12143368af2892b11f424a865f00261414328ca0708f91416281847d0312194412a86530fba271c5ce8bbd17520d3c056847f0a09194e4d3825483770ae4243932703751946009930704aa18dcad2874101d215bc4e387332249193e2a485c8864b02b4089425597f609543f58be084ab193c5d582550ca22efa12ac32503122e7c00995a5178a1d043278bab0cce194c1988ae101d22eec10992ad0b460952329d5a50e822f1406d81f912da2b84074834522751946570832503122e7c109859501ae02b41a788c917f5193e1928a07002518f683f84f5251118ae33590768c0f01ec27445ed8f7205122e7d1510b9b443c2f1914287e70fd42e68d0707e633ea2e6cbd30ea1172e2ba82ef0d6e16022dcd141228613cc8a545b5861a024a2d3c0ab2c09164687a858fa1de13cc8784015802a024a020c0410aaa5012063c2bf0572031a2c5c39b02b50be617c87dd1d1516061ab82648aeb0d541a7835719bd15ae3998d188aaf0d54253453b8a7a011449444e9861a424a26fd19508f90b9e173847c857b168c11b82bc895f22bc26f426d84da11f224bc66b268d1256505801280cb03a407380650d7911ee02b83b70f450e162c0838520ba06a48cc4475850649f220accaf0fba32b21b2d1ad2546178c95b410f821e4b6a1a4c6cd01750b1633488d684ef2a443b9827684ab01f41a4856a83eb01ec82041ef88c210540b841dd815a11d20e1cccf0fba334205cc487017107062d193c482e7118c8cf413586ca1252087c55725ed034663a8b1919fe304c109810e8157106c042c47d0382034404294b703ea3b8a042c0d1026a11f40e08413010a00ec05584d70d261a3c274833f0f66162a055c13508fa07040e187612962024c24b8144810b11f40e186a5026a021423e81c1038602ac0b989790f6e2ddc049417383de32d2055c13501a202ac29e84190442177c0b940d18156021409a822108fa07040e18073011e141c04981dd141619fc28b85110d4a05143db920901a209546038b0d198e114c1ab847a84ab215c8b340d18cda050406883610c59077620c81dd160e300c63c8c9d06aa115c23d8a0b19650776336814101a20d84132855f23d5) (ReplayFast.packedGroup 6 0x11f2071c0e308f90cde19b847c87cb124423e43e18a8a11f21ecc59f08f90f5e2ee847c841b083423e430b861611f20a0c14108f90f36b1a847c878f508c23e43c5934211f21e0ca1108f90efe36f847c8763225c23e43ab941611f21d3c96308f90e9690e847c8747568423e43978d7a11f21c9ccf308f90e3e8ec847c871b204c23e4389888e11f21c1d34508f90d9ea19847c8677560c23e42f7a6ba11f2179d59f08f90b96b0a847c85b3566423e42d1aba211f2166d5bb08f90b2ea5b847c859350f423e42c7973611f2160cba308f90ad6335847c8543192423e428f8cda11f213fc67b08f909ce33b847c84cf193423e42538c9611f2122d2890a0241fa121d43508f908fe3998254846b11f432586e7085907ae23e86490e8906c61d8847c83571a3c26b41a7a40a06ac85041a583d6149208ec47d0c46186c33d4105804a2b92062c4ef0ad608541158afc812f0f34112890680df1a9c23e406b8f7e1c9a006c47d0c9a11ac97e846b003201ac751806f020a569408e841d11a611f423582b903ae025c00680192826024c11a80c5002652140a287e9034a3c1a08ec47d001a01bc00c806b282611ac75181052b4a0ae408e81a7090e09d4122844504960f9402d824303620064264823e8487092c02d87d30f9a012412187c6848b1dd41688234823b11f4006806f003201aca09846b0126041415c81d7290a0d9437b827d1f3a0f5a035d3070032004c00c95a5020a09cc20e806100d603f2037c47d08d6193497e847d020a006408e800500de01ac29983c8823b11f432d8105002216dc08e824504fa1ebc23e866b0bf9091623e866b0dee1be4301423f81fa004a0d8d485009105fe0d882a8820b11f4ae38032817f03ec82b4033a60e11f4006803300320654ad28105017e004c0bf847d0032004c00680332b4a024c29a816902ce24e464d823107fa47b20bfc0fb02fd078e03d82a882ff069c822410580325694019841c817f00cc00c846b017e0414751805d00c605fa0d3c40107e905fe23e80192b4a00cc20e8093001a4c1c00981a7226205fc20091ed036214d443941b18432021a0d3c41d06ca0514122823107e5041623e8033017e0064326866b020a00dc29985fb081e50ca082c47d08d657ba05fc47d003211ac006864d12be2b3a019c47d08d6193401992fc810f165c12940498a46078a019c47d017e121c00c846b03ae012411f847d260a11f40438049036216ec00c82c30c9a0314acc867f0026187caa385d30f6a0f9cae889770065021e23e8049036216ec0eb82b9090e11ac08280190f8a1f1c3d689890ba20b041ec8235018a004cae895a50586099c13f8653034e021c8ce427f9c62129a0d8c78b2ab61f1a019c8050a4200cc91691cd0362419a019c0332a1d099e9168087254103f607d80fc846b4c1423e408780661afc26288a90ffe021c4b783ff0591012623e95a503ae0064235827f03760ae41e38487089a0f1450680930b761dd4133930707560bdc3c891d90cfe01243dd951b0b4a0a04031899305961ad411a85c500661b74138933509890a0663684a684ff11f413384870032188cacc87d3088a16ac2ed940d0dfe0fac347805b0f5e09fc27581e284ff4db4291426788fa0064235864d03ae099c0dd86230cf5099e23e82670c465662133c47d260e099c3659491269e0b949824267857211ac0eb83c728da033c179847d0f7a551c33f4247922e0b1c73340bf817e4c1211fc1bb281a11141f04237a0ae47e427a91f6811708fc9118237011508fe14082a1047d08de141829b20d9079e8ea91e3051e41420e2c30d236d06a683f84f9251506263d28852826f4e5c183403d80b208dc0a18189007a04dc04981a90432059c04c810d208106a611b8143007a04dc0c4809300b20e3c04c961b021a41240acc169082903f613f9048807b08dc326959f03ce08dc9ae81a905b20d640a181892b4200f402c8465071e075c0e284992c6a188c1c4944d0eea056407e83c5032903f633f838f12821d04ad084b10a2e4764b0d80fc83cf08dc9ae81a905ca0d640a181890432571c08687410126059c8cb8749233106a6b0d81a8838b1d04074894102fe047426e90a283530d7424182372b424d7401e864d08ca075ca418a0b2c6a501c7aa93fd0926188c1c481c481eb06f4a044059846e0164238818880b3571c33f838f08ca03d4251848301d201cc02c40f580f6168cb0d80790c9a01cc23281a92b4a19743958cc1229a03d490241a9833a0cc42c2838f032a4d7405487412c6a12c432a89410842086408981e70fba040a07dc0fb23da06a48c942399a4e115469b41eb8432250207cc145020e03e42e740a5814a027c9b241df8fba380a0a8cfc90725042e6ff87e51c55037e8cf94c30b05009601280df03be56e4231890702a21f7408541518e56241c0ef80cd016643da0a3c5b10822120422384610f2e0d9c98583a5081a05442bf87c707461eb44c496230472099c19d9343056904eea1087d682170334395842721ed037e5b387dd16d100960a383e3004a037c0858013083600941f18147072e037c0858013074e574433f813b019e145c0e7413b872e009432495d12b320f8c0a396150a82037c08580130136077c22b835d0d3e187c3a2872b120e033419a867f07561a948ec812b00aa1e0c3c781cd0276))))) (q (q (q (ReplayFast.packedGroup 6 0x49a4003825300ee3fcc02d83dd25e21c1c363889f24761dc4142847a80b70ad416e852b05aa016c1204007804601dc02b8ff3000e169433892c2800f27dc15a80ed07d6001c00293870f3e1a3c26885c7066d01de8008fbb0d8a182203ac1cd0f720cf2038c02515f5015e011908f21521b14375805700e2135202bc6c51cd23fcc84d938b000a135c026c40d0a92090a011d0a10352008c03d807500ee132c9708057056a3fd47f9944524e6037402680ed8d3a1fda06ec2b50bbe132c9708ff500fe3fcc12985490c620f742f992f1237a11ec0d08771230e52cc97740578f9a49cc36e93c713ee0204a5391bd0aaa453497690f70606027406e404d834e461a011c4cb0dfa4b8401187cd05261f3493993c72b6e27dc04091bd25e215548a680570d1243da011c4cb25c23fd47f982b5076a491414f8023054216bc31885490a5e135400380050f3d008e4f2944524e603b487b82b50bbe3fd47f982530a9218c41ee85f325e246f41db805710ba217c41583e9009a008c8c3914d008a06ac1d441a98dfa19e20b1c30d228904862d7812082c306a494640dd81ba05840b1863881bb08f43fa842910be2074138816501b906b60d6918885fb0fbc24f84b709f6452c17e92e8896f40ac17e90a2893f4b6417e91428933415c901850123ed125e31e844b8eae00ba216c63d0cea1d3401744258e2e3802017d2d9005e4b221f7d29120fe13ec94542458a724f4a0fdc1fb254508c6122929083c319cc1128231186100c6277803103c10f66901905709f647e2159c2b3048627da159d3b509a21dac269868f00e2089a137c6ab0566423427890928437086c676400f88161694129800b0dda1b9c37486990d1e1a6c1b0836300320fcc13f83bf0126187c1148145001e08dc17f83d9037e1eec1fa400f801e02ac98983ef0e7a12da035c0870fba1f94137402f89ea428a005c00b0816106c37483f3005e1bb437383470ca24cc410a95a502e6024c03583ef80be267404a406b854e1732005c40b0836239437483f307de00bc37686e70d32073caad85a5001610949a1806a884b102c2d28651083623940e7955b046e08841ae80e902e61094049400b8ca2094c0e781cd046e088419a80930ace002c10a95a502e61096402842518fa1e8463b4425884a30441098b16884b1094292844a884b0bb439b914e87df102c20d834107b316741b4d4b3039d0d0601d80ab1d9e52cc472430784a6134217fc2b92a8e1bb437388151d32553400380050b423a72126c73302f108561ae817109064cca0f0c21518f100be37492dd005e429c18384f5259a551c87d824d061a0782126c6e925ba13d4966954721f63ff437392f50dda49e415a83b1076a205474c924b25e2001c0028285049a15e4426944b22a1078617f8540805f1ba43769279068200bc2ff8092805f026405592b7037a482c2d3918b1d9e43ec16481e10072492c1418379005e306a1a0c6e9061a4b72183c5030dd24b9217fc0ff24150ace35584f909fe4afa151c0ff2179046e3b682b5078a0f8c1e68025020a24fc57c8ae302362ba20fdc1fb255d05e60bc836883f713cc950402b8056102a0c1d2472566256c8c441798566087c1098c4c826f1b5448340f5856a0356129827e80570bcc12985a4805300ac014840a818b0d7416f867c80570ad402f8063092d00a60558029011e00dc0e4802b018a1bf495185f70f89031606285f7105e4a92062c7c510c20fca015c0ab005200dc0e4802b0bee21843e2403184564f72015c02b0e3a0fca017c0ab006e3c9401a82c9007213bc6098461074210e4af1402b815600dc79280350592023c01c802b0a764b542c7819d230248f40f0829d09de12344ad4029812a144428d80f525aa00ac95f819d015606f495180950d6647e48c08031005249ac36e8291005e0bfc91e83071202240c9b0888f098a16f496d951b06e6289a017c6b3026d00a60de8095030602ac95191810d6605f40ed937b1eb24d5454886d70d1e4b64014923d053a04dc0174029815600ac9518fc723f20354abe825f00524d0c23380c505461f0c9459375062903d6212809481ab0ad415082430b5e13842d4840f01ea0252015c2b50056090c2709502805700ec01586d307260f62015c341056a143401d80ab00e600ac91f922b239610b43f6800f1dc6025406a83ef02f201848cd921903f60a4424c402b8056143405592a289330eb463b44978792185c13f402b8682143401d819d25aa125c8c081bd079246dc1eb85172a0603b443d806121e24b6c015926a892f00ec055812b1d9e10b628b840a817b202caa980bd08591246417832112fd11f615a861904e5042e23e810a801f001c007809488fb1fac3ee8e0081c30384571441f86ea22e4461930f107a107a238c5890b2a0f8a22bc5af081d00ae01583ad11190da61b48b12888f1b3c3e34445888a4b0495f84f72589111622292d309e64b7a222c4f109fa4b5214ac2950546490a052c0a508f9051e0a3847c885b1b6423e43db87b611f2212c50708f90cfe19f847c882b505c23e43c9879211f20e0c1c108f9103ea6a847c881b125c23e44018c5611f2032c06508f90ffe2be847c80ab015423e410d821a11f20cdc19b08f907560ea847c87fb127c23e43f9a6c611f21fac8f308f90cd619a847c87e7164c23e43eb8e5a) (ReplayFast.packedGroup 6 0x17602e8071051e052a038c40b00e20af428d80ab0236480c8f683f100161f1caad91cd053a129a038c40b023604dc06f94b10156072438e807080d7002c035413781be52c4049814502370884039c00b0451017602e800b0442037c0ce874100e60c1c0bc87e5010b03a43a0800b06c2099411982a880e7037c005808508160d8404980730e3a18b202ec3bf05960174147820b085e0b34548800b06c2021406f80930442094c156840b0392519c288851b023616fc3e3955b0ada170c11683328237002c1b0814506ca041c247826481bf00a417984db0d0d01ce3e294af028901c629e94b30f8d00ae30285248017102caea802b00e60054005808f057a01c4231835d0282037c088c0b30fba109a06fc0cd0e56046a038c0730156503caea817106b203a40158071002a037c153911e81bf03a43a086050589002e2d28253077e002c2d280df005601cca589331022204dc039800b0156111a088d34b005601cca58800b00e2575400a80ab06b2500c09a803b099a553436795030672530c5e6873d29c9037e06f802b00e6002c2d294b104a601c400a8111077e4cc409a85b9006a4fec0ae86ef054e120c063832e822301cc01d84d712321524088865100e6575401d94c3001602ac998816306b20574377821482c701cc998802b00e20054055848d033a1d0415387c70ba2058c0c18605223d058e3a091210c0a455206fc00b0b4a094c039802b01560efc99888ff04fe22ac0b1861f089216a41b680df00be06f4144840f123252aa0b1c43b0866578a0aec07301561f12005d5d500e602ac01594af0642002cb3c41358b7214f4078859080e3102c03995d50056005405580710a4a120c1ac81732bc658ac219815d075600943998afa80e3102caea802b00e60054055813509060d64af1962b086605cc0ae8163075601c20b9c40b00e619440a0808f0b49058e09a84832bc610ccb1595d506b2102c039802b002a02ac0ae83ab004a1f7457c415d866a1694a01834111ca4cc4129856704fe20ec1d986c90c3e16a49a994c3065d04d6aea813502e60d7209bc2a70b7104d609b8135038504de3a0802b00e6150400a8afb004a19441d580e9111252c40b141358e8201cc055944904ee1f74221411ba1ee04dc86740d18a822bf458d8b29163206dc09a407388360344039802b06790446129954d07d61f9a068c41b080501ce039841b2baa0c840e781cd00aa003c38340c5861e4eaa039c0730a1e102a039c6eb0056408c4ea402b805609b4039841b084101ce3b6842901ea00a426d80ab05ca102c33487c520c21eac7ac802b00e61cac0f794fb014e07b409b878c814f0334395865d02ba0412039c4290056023c055802909b60bcc30b83c902ee07cc3b682e5037a060420580f50f8e575483086330f060cc42c283350cd201cc23193430fe6578c07487410236029c21c846d018a02a44f983a108b2034417683370222208c491843f2a5911663a080e903da0a9c21fc75b0e924552214c41b085110de28481b0885303d40e681cf081601542d24421881616941a38403839e01540e643f188b202ac0e443eb8542100c13f4153a832054a1f4c72b21ee025c11e90ba87bb00941e68af8877b01cc02493c7236214048dd43b7983e34a40578b28816702cc1db80b1015a317a1dbc0b30162359a1c2c5e50a8e0332159c21b093105660ac82d0848f02ec159822682b3102c12980990e6205641548637094e01ec3a48385000e429c2a58553004e091c0244159813205642a98749000d05663ab874902b2001a1d4c4e90125091ea2295b70bea17c44f382470c6210f406e438581321f6412a87570e921d5400382a900f60ea473083b7212e154c0ac836106c6021c10c83851c1e32ac5ee8ddb104615a4414800d1b66271462643b78132169484b43a98eaa02643a480070e9e19442d2836b2131007612987d9077e088412687570e9e1d541548385197a035c5ee8667195620844128ddb261e22d43f681ff0126178c00e43858fd6336c2398f3e86e738d43f58e04863f428c3a7909e82b308c45a3863c82671d0418f83a681b705640988133042e036c617413b8c8e04ea1b4c46f20e10d6e323864318c10ba687d82e921e10b1e36782c72a362724502856529c50cce1ad833321cd0cf63e287c72b6e0da402440d981b2324219cc1cf00763b3a117c22f16be2c741f88b50866f349c60e8c7b11ea340a116c22d1669038e0718014860f093400a823e852f0a5c83e829f251d032e41f80cb05910c0e57d87a115d90b763498ad68323064411f427182fe18da0fac637055203b40fa420784e2081a16ac16702d21fac65642cf862e0e9a149c2090416122c1de42718c6e059c043424396462c9c3c28b18847b04bc38c82ce843b03b482042118432089419c41ab804a0f8c38b8af883531d041c284210a4a06940fa412f8cb20dcc099812e803f14ac296824109c6007a0d0c2b5086d056606b821c81c3009407040ed82ce056206ec3630e7e0d8203bcafd04222b9202dcafb04222c4a02bc4891c95001e0038685000e19d402b86c505b20c1c13f4057800e4b5c15a85b4809b125431b40238b9210fa003c023000e12e434040238056426a003c02325ce015c003802300ee3fcc84d938b000a013474c405780464b3c3759539236a426c2ef8057288a)) (q (ReplayFast.packedGroup 6 0x9c005819d04a617fc1df8307046d008615e86c50e0e1bb440282bd004e00842ff80150016024c36287070dda154c00385552ad6161412984130f760efc0878229006a0cc41b185a101ba034c15480870faa01f43318fb70a2611cc6ec4035801617fc04982ef020e15d41544021857a094c01084130f7606fc17983bf05ce267474c4021857a1b1438386ed001e022a004c00100120084113855500910086004800b0002094c01a80f5015601d400a805d00be169c15e851d03b60f14160855d0c464f2c6ee8021023e0d841b182e30d62048c063844d062a0c743c683c3129209343ae84750c690086198804f0eca0a62004c3ab000203c403a80ab01ea002c29881350a4e057403080950012008401d859103f611148c29243052a16141bc823b02320d841b1806f26760c5c161894d0b72027405b88111032014c42a825112de1ab48d9824104ea1e4a0aec00101e201d4055833902ba07ea09ac00101e201d40558339026a07ec2229331052a161408c806f02bb057414e8291243213cc90b415da4860a0c93840f18016089c15e80490aa605746368361062e149c0b8807d203640b4078905882e3002c154415d8092002c1f782ef025b172c1a5406f80160b3c1b0401f8436214a008c25304821c841d7400584a614ac97d86e107f100061d59445009601bc6d180110016007c5fb80f509ce020427293c7092a00141c6868f04be281412e80010351007e037804b04a6007c002954f0f7a0bccadb40a18482253412e401f84a60bcc273401180de012c00f812d288a368c5fb825301420d8c17082df0ace2654295862709ce56dc27293c7002200143e1868f04be083caad81cd2a420aca096c06f1b46012c00f825301420bcc6d18003288a139c04094a709ca1834002873d0d1e0d8c12f849d060a07f420c82b2805300a404c40a186c21b8c118406f8096511407a94b118d9012e07a909a803f39ac00f812d0de2012c0ae817100de094c2b2847d294d01be286806f0142511413d94a7056a094c1eb863082e31b4caa68a050ac50576a498005294e0ad4286944502ba0e4c1da82232a9e263c26f415da1b21524a498005294e1434a22827b081a4d2c26b412d8a1a5114636812d0a92007c00183930da6011ca36825d129a090437a815d056a103445b945c82bb14340ae800b092a01fc0b5c527213d057604993c701021554524850d288a0d8406e868b09160fac10d81f4825b007c096815d0da628141e0415d8a1a5114636412d8a1a51144e485030561007e2869445003e154c096401f8e02007c34896b4803f524c0028011294e0ad4a22850d0516135c00f934714fe3982025c6cb009504b675e812d252104ce28f826e81b3035c06c410b8816006e085813307c6002c009815d0b4a05ac11281711c56332c1cb84b507121ccc00d805504ae0dfc8b541718016004c1f1816b044a057409987dd06b6333425a83890036371471084630f0a56e43608de682d704cc63087dd18bd05760ae8e2b08fe002c00983e30432161406b8a4f108a209c08a8d2682bb002c00983e3043204cc2c287dd18c205746e2882d1072209c0b58de702e201e469441718822002c00983e3043205c4254934306623d2c6c9417198c20f8c2138d69069e05420b5c3e3043220b4419930f13960e2a0aec66702b9059623084170ab1057620b8c610016004c1f182190b0a05740a3930b1c421a0c4198839261e209c7648d9306b234a421396491ad1057600983e3043207e46f3847711ae05948be8e2102560ff43cb81950f8e17643e781b88267042c189822100260f8c01e8465021a586c33484a30b0e120c3a082a70ac203a4889401b8036099c110801302ba09fa00dc0cd02221cac869874921aa006c1f1813302d6597c77f4133819a044439590d30e924354099801a82bb06741f1828f056a042c0ae803d07460bdc23293fd0946504c24084830b0e1d042b0919882bb0ad4049828f019a05ac0b381110e560f8c2c290d30ec612f20a1c169209104b683f84cb2519047e09b811981560574005811f03b60234047805d023a05c48f29291025a00540a182cd02ea00c4146829d07be488c08c87c307aa0e74a8d4143825a00540ae91e5023e02ac047800b02860a3401881410e824a54292800b0bde08ac2b54143825a479408f808f011a002c0ce8a9126aa05041839294825b05c40558075001604b40b98383028608ba0b9c0ab00ea04b4792815d23ca047c046800b00620a349aa824d252905c60559282823f05c407a94b1023e024a0b8c5a5251905760ae809301ea04dc1a3928c82bb05242ef94af023d052628d840a826f16142054075837a017200cc13700ba07340e3801902ba149c4c780750126480c3dc8e6b028901d602e81cd082601d40c4833e803300640a482e500ba0734209809302e2058c205417190a61e948e6814524060a7c898874f20b9052602e81c70292073420c953f093a57849a58f92803301740e684130832071c005817100ea0cfc3d28853054a562424e80432bc20b7c00c934b02b60aa49f3817a82e301740e684130832071c0498015179a102c15e816302e2214caad95530f7a4dbc024417191a61e940a241638a1e17b20aec05d039a10640e38499046e1eec03a92f904420e3c5e641378016129a06fc35500e3166c0578fc91c99) (q (ReplayFast.packedGroup 6 0x15c27294a70b4a1a6c03f807b063d012e01480230016139403785a480631b8c37940238052001c018804b00161394011806f8d3601ba025c007006202ec014804b00ea095424a94a70102022c2ae8503228e1f9456b408b8a06504203ac029000e00c405d95b7278e1ef4a5985031295012e0038247006352c4014c4db00520ad400380d5004500be1b987e503bd008e2d28246800f1ee4003800b0046426c04580750b49008e3dc8007131a0fcc04980230442002c20581450b4a094c00083bf0061008e3dc8007001608841f9898d0156104c3dd81bf08160b9c2d2825300020efc018899d1d3208da003c099000e263420585a50002008c0d080932136181ca974023aad6263420585a50002001c04c952f00f6008c04c87b9131a102c2d280012ad6001ca97807b214e1044328808d009601ec01787d907a2343463e844b195502367358e9901820ea2045c3d7056a06141f040078552263400383ed082e1044168807f80021944068400781320aa433480f506d606ac003407d81aa004a03ac98d00df00042534067834e40ea030c1210791017e37284ae80b71a6c000405780161252029c26703ae11ac0dd883e809f46dc82484f52361011e0eb855506760b24234864f0aa100ee11f87330073016c10c8225181900d68518747213d00ce7f88e6309f63f1a013cfef1f8a13ec730400f812601340bf8572800702ac04c40018756000c01c80330002003c013807f05b9009eab5802382b2428a000c003007218dc03e800f00020ea403e800f0066009c000803b06aa00d4000800f0066009c0d886290bfe0ec415a80390006015c02386c500463a64383907f06c20d8c15c82ff0186063420e8198808f00ccab58039001e000c0008046807700ccab58039001e000c000825306ce154c0234035807604ca019c52700a601f40008003001e00e401982270092154c2aa8045006a1524733804e80a700e4154404f9cca425420685b4808b01241b1812d07dd00d602482270726261c233803500fa05aa01ac15703a2149c8c240338072003c0008033006a01242a98555008a0e4c027836106c61634006404f808a00cc0078001006a01242a485550aa600e41f785cb03aa0d2a022c033001e000401a80490a9215542a9803904a6014c2678a4907de172c3f382ef069500d601983130072003c001800104a6009cab580450342024c029804f0dda00d437181070c7a065429c85550a921b6c3f38bfe806b0ca401a80d3103e041c2ab835316be2dc42bd8b0680a70d841b189cf0019011601c8045260e0d8a027d56b009d0116ab5800f006600e40018001008a013e383854f0d8a10b2022d56b008a011e0ac802e808b1bb41c98bfe806700e400780010266089c0198e99008a07f41b180468067003c000822702661b1438386ed00720684023836106c6273c0194047801e000401c801d02c100ee1d881b11efe1dfa01cc3ab04a60bcc001849500fe003c00083a880430a5c9204011892a15bc1a1836104364462007c003000a102a004c9390d41001615e809880070004004800f057a000c28e80050ecd000e00782bd00120004369804728da202c01d82bb009e00440298227015601d404681db10ce38e401c8003016a1bbc19482c70c420f12001c80b28da119c01c8003264a002c010831d062a1bea01cc00b06c200e2029c0090da6202c007804f057a1c0c008404f809e003c15e800100121b4c502800b0dc6047c11380470e820182027c00910160b6c3698a05007651b4129800f057a000c00580010172014c9ad8f7326fa0074027405380121b4c502800f057a002c00080530042089a029c43d0012000ca36880b0172011c129800f057a002c0008519003a013c4be841906f9013e1b38093117a041a01dc00f098e0024405946d008e1b4c12982bd0582000c00093e701d204e415c803b044e019c02780bd01ca4cbc029824f00be0c8c030c7030141017e07184190396162c4718e5111f23952029c2b904a61594178862f06360e6c3928b00809f003c15e8009101600ec00082270e061c8201dc253001e0af41608009001602349e593890aca2724010c11f003b155c154400f8012000400e8d3900420124363956b0e0e125c007804880731b8c08f401d80120074010d46d07d6553200ec0090002007401c802100921b1ca528707001e0ca201cc001001255ac0248021807202ac03a8ece803b002c1b086e3023e18f2004c0010012007407a8093002a00ec39482cd004255ac186800b25b209348fc4021803a002401d8729059a0184a7a86ed00ea002c15e808f00a600841b187210d6224144eb4021803a002401d8729059a0184a7a8053011e0af43768d05090e01d408f802105721c8415d86b106562414404403b803a002400582530076047c37180210572013c15e85190582014c11a832880a70294989404faad60ca4193848b266100ee00e80090002102c15e803b001e153a01dc2bd04a600ec1df933080770af4ab5800b06c601d406e85a70b41007600e840a806b0ca4243832708820afc997854c8043002c2ba834a803b094c00e82f3012500760008009006a008415e80270076429c00482bd0002008401a803b2ad600bc005801c80770c3401d923705360a1494f944f24cd00ee91e829b050a1b0ca2786cc806b0af4ab58021005e) (ReplayFast.packedGroup 6 0x7e15a8007002a008401a8c4d051e05e400f8e01083e1c5c707401f806a035c14782b5000e005401081790caa383c01b803103fe007c2154031856a001c00a8c4d0c8e117c14781790126187c42088451052248c4018c55113204ac01883f50bd61e0c7d54037806a00847078007056a0054626828f02f2024c32a86230172119c6ed816f08ee45f4095834d0002346201ac28f056a001c00a802102f2188c23989ef0fd64c3c44d8035006e114c01f80b91bea14fc253403f851e0ad4003801502f21fac02883fb094d00de15a8007002a011201ac28f056a001c00a802102f21fac02284731aea00ce1a79002804300841544031857a262a010c0210057035c23f8a4f108a200c01584550756042a015c2b501261ccc2f5402380ba0732010c007051e01aa00fc15f00ba0c2200bc55f2249003e00984711295001e15a828f0c2a187c00b83ff000e007c00780030056008c0ca881f00da237c10084c128260f2c2d9937101ba51b428484710042129a015c02b0005003e00f8007002e0ad430a861f001e52c408085110b520d22007c017001e0ad41478697051e03ec0bf9056803f001c00b800f056a185430f86eb10c2426c285936d0ba601b43dd80fc800f005c00782b5051e001c0188539006e00d2003c01f000e00cc00b800f056a00fc0cc84bb25a24db49b787030f8500fe147801f000e00cc00b800f056a000c260803525a24db49b780408067005c1ff800f056a0a3c106814d027a237c01880fd00060e5420582bd0a1e08142ea403180c60242003c01f002e0ffc00782b5051e00c4106813d0732237c07e94b110c204042888063116218041f38471000e46e2018c01f002e003c15a828f043600c429c84c1279200440cc40318062067c1cc80be803f005c00782b5007e055c019828f007e086c023801707fe003c15a80930a72065440f806d276e08049e3936d0e06102c1d587c50a22064c1e5951b01ba007c0798278807f003c30a804b107e07c40298199033e00fc0014053802e00c615a80308097011c00b82b50bb64db434d868f0f31011e00b82b5008e012c2ed936d26de0104273404b802e003c15a8615107e07c40198017056a4f1c01fc3ab007d011e00b800f056a055c01a806d276e4f1c9b680418e061ef201ac2b50067067c018d4b1005714442054023856a00ac011401780560ad400b8023851e081c8c9401780560ad4147861f0a72065400b8023081600cc26083cf002207ac0184033851e003c15a86150c3e00a40fb888b0f2e52d43e382a90a2a195a014c2b5051e187c20781990a2e0912011c017056a0a3c29c93c9005600d40ca800f0046066426083cf0065008e15a828f0021005e15a828f002200ac00b8035056a0a3c0ca85390052102c15e802309b21ef41e987c6805300ac00b8035051e0ad40ca85390c46185428f82bd126200fc41f8053207e503401483610982079c253403f856a0a3c1304035856a0a3c29c8245046e3a641ec4017856a0a3c00b8245001e00ac0f19056802f0a3c15a861f006a222c9b88016806b0a3c15a81950c3e00ac0078615006a175c30a92fd03e2066401f83cf006100d615a828f0a7200ac81f861f0aee00ce3ef8031a0ae476c2b891cc8057003c147817e802f0ad414786150a72222c22880170195003e009840b056a0a3c15e800f004f000c15a85f521361f12011c51527690046a0c84508013018c751400781260b540044003881600ac11080070046000c1ec802b08320124a368033004e0044018828f074e0bec2458141041616940208093099e094c2a480f1024a0c3484992db21e203fc1214031800e008c03983d88057000c0088023000e00ac018803507b20e9c10d404582da205a01ac02b004610441c685a504a60bcc24a8093032a03b40e240318046001c001804900620bdc2aa82d08063008c0038003006601242d28045008e0ad4007402b8046001c0018049002200ac01885a5009200cc0228381009200cc01a8045851e011a01ac0490a9200cc01393e7006a1034007403580921554133892480630bdcad285552a9100ae01180070006012401583ef0b4a154c3b186848057008c00380030062105c0088483082200cc013831109360cd4226802b0b4900c60118007000601240208027002216942a98035008a00c418d8363070e261a018c0490aa61adc01840458066009c218842f291e0e440184035800e008c00880030b4a0124020946d00620c5c14040318092154c1f785cb00b609640228b148057049c0cd877904c61ef2008c0110b4a094c1df80e88023008c0038031000601242d28555006a094c0258023000e0f643a082fd00de104417b82f300560042037c35f043500d6001804b0046001c1c683d903221d0485192d909f64ba2018c0030062008c00380490096004c56985530aaa1d044b6868521f200d4077914e8097008c003800b009500c60118007033a00c41c68099009201bc13382a104a6156c03a83d904221a12037c0310046001c0ce8099082201bc1684075804a2ba2037c049071a155417b802b833a09fc15a874107b200ac0ca84348063067404c803080b7154c255404b86c200a41f740318046001c1ec819d03c20c4c13840238096008c25340298b0200c2011c0290046139402d85a48097012c0148023000e0fb420b84110132)))) (q (q (ReplayFast.packedGroup 6 0xe0400f807900424d0c00d82a72169008639581110cba43da00fc007072e00541e283cd003e0a9c9a181112031007e81390290c1640841d6805e802f001c00a8055000a002c1e692d128d20e5c000809301da412400a805501f6001200ac2d10023001c06a4005800e002c03e400180021ebc3e283210f8200140b287070dd60ec44c14005800e00043d787c5000a063c19087c12c8e12041e683c50e06092c00a83c704e60f5c30e8401002239ac3cc832d0f624d34085814f070a14da00ac0010f5e1f1428783f28023118498580c50d4500162ff83e10a1e1242000c0070902002c02b801500220dbc00b8253078a000413980050b3a0ee4a5980930b32059c824804f21360ef200bc017000e00540088057079a002c066897b2686102448784070771005e30780168013001c1e68008803702bc03c8031076d005e00380150022015c1e680930e56044487b840502ce430a00ac00700ae12041e6800b071a19441c484b5094217e41f284630f5204441f4401180ae00540cc800b00210056003800b0a720f340fb8147279100261ee80250fba2bea003c009003e009c003840b0036005415a805700160a3c30a861f007a0e8c086809b2b4e12c4001802108ba145c2d580f90f6e174a004c2b5000e015c14780090072005c013401f80120ad4003805700160a3c0d284830076009c00f8006804f001c004840b00360ad402b800b051e18943118615004e00a40d2803b0906569417b8465290621d400182bd19823d5424993fd0d5d00a600a82b5000e015c14780270a6a002c0ca801b237d009e00380090816006c15a805700160a3c208961b115600ec09f81f7035a00a40e8917e803700ac00d934d0e82002415a800700ae002c14780272b721044ac388ab063201dc2c1800103ee00442564027800e0a3c15a80570036005400581950a6a00b41d58027038900b615a9131000e1d04ad2802b00364d2c00a8025120e022418192f08057001c3a08483269a189431183a308ca586c43a84a32ae651ba00dc0070e82120c00d801f807a4d9a00bc225002d006e00482b5000e015c112828f0072005e10c801e80130ad4049801b00120ad4003805700160a3c0158539032a102c3ee95b90822586ca6d81af15f200a400b8b848057006c00482b5000e015c14791930fba059c5884021856a1444a58401b856a001c02b800b003601ec04c90568037102c15a800700ae002c30a861f0056026c01e801b0042509c07d90570a2e16a4a5a815280430ad4003805700160154014401b800e102c015809b007a0af415a805700160a3c010819500aa064cadc88ab0036118c05883e88043001c04d803d056a015c005942702ae22ac010402b88160ad4003805700160a3c2088417032a058c015802d0a220514901913101da1d3c8cc402d851e001c00582b5032a015c0cf815700b20872015c28f000e002c15a8411032a105c20582bd0012015c015801b005a41040cf805900f2101c86080af00631f7460e402d851e001c00582b50822065430a861f0a2e14442e987b7028900ae1478007056a03b402b4021851e001c00582b5032a015c0769192803f1f746054017821200b2004c28f00122c4c15a800700ae15040b3800b002e06548c940178816002415a800700ae22acadc84112c362d74227846317222bec59c80250e320eac09d878311c9002615a800700ae195431085950012005c06b80150d52059c00f8845108612f4413880101520454094932b05ee34b40e083b6803f0d141aa8007003e569467b401f8042005c15a800700ae002c147802b032a007c00a8167231d007e00b8007056a00f400f8c691ade37bc23b80328057001c15a961b0056024c00fc595002e035c00382b500ae1aa40b38845104e045400f8c1e8057561c003402186aa129200bc595051e005c63e8355051e31f4003802b056a335402b800b2b4a321c01084170822328c0ca85bf195e092412d8169231900ae14780e90e822504081912480430a3c003809b007a303415a805718fa01e464380ad02a2336a00bd20b00131e6c00b828f0012303415a800700ae31f403c802108c6118464381dd1945008600395b9051e0ad466a800700160654657840b056a001c02b800b02860514288809880130ad41478cd5000e015c005961b00b204342328145195e00240a14017800e165415a805701ae005c04986a9108a209c08a8c1f00b20c2a00bc2b50126005c06b8595056a001c02b86550d52059c4228827022a33a41a78324803f195419893a90225005e06b8595056a001c02b828f0caa118c00a86a9108a209c4018115002e007c1ac80e90e8203ac67b401f856a001c02b86a9108a200c0b380d70f361654005828f2b7a0654010801f1a5100860b385950e621d5c1cf91a30c2254a4083401f8bd60af48dc401781ae107c057818b200d005615a8092800f0a3c04382b5000e0054147801f0552005c126821f0109005e154802b05520a3c00f8889056a001c00a81790e8203a400b85ef2249005e00f8021051e222415a8007002a05e43a080e9002d008614782b5000e00540bc801f06e219544448203108a200c420882910a2042c14788890e8203a415a80930fd617a46cf85eb057a4ab200fc2a9051e0ad40038015004205e432a80d70b2a00d4626801f1ab20d3c056845b05a5) (q (ReplayFast.packedGroup 5 0x12141c48ed7023a0f9456a8197055e22b403280c9002a0adc00d800f0162042a007c0070002000c1e28009071a10440058005072e2b5403281d9023a121476b88ad056e0f34009841707ca065c0648389055e005400d80b30a86024c01281ab12262bd2004c00705b2001c00583cd0002105c0ab80050822065400183c50026067c0038017001e000400183c502160014049800b08ba0f347e08411032a004c89880ed00120a9c16290b1015e17ba00bc0070002003ca4580050126102c001851b001611741e283cd1f8210440ca801306f644c40768111218a1d3c87a400f800e0014049840b0002000c288800b08ba0f141e68fc1082206542e782e9054e56940884005800e002c1e68001082e00140ab8003078a004c00780172b4a0334088801b8e5642ec04b90be802f001c007800b079a000420b800500060f14009841103a2095c04180171f82102c13f95a50a36185c39580b129f608f41ed90fd21c60a1c86d4017800a003c00ac0070016000420b83cd03a2000c1e28013010601e40ab95a50e5608f4033400f800e002c1e68001082e00140ab8003078a004c208800f03b20e341cb8485023a2bcc7bd80a3002a074412b8083025e01e438b80672b161cac7e7846308990056003800b0002003c1c68f7b090a3ac400183cd082e00140ab83c50026005400482a30e8245ac85d801b0ac100563a0903d2066149411285ee801f001c002800b0002000c1e28013082e0f3400780e101b60bb406c807906aa035c10b822500e1003e00380e90002000c3a0800b079a105c00283c50822003c16b8015229e17bc2b080af216900563a081570a4a0744883400f800e0004001874100160f3420b800502ae0f148a785ef0ac2149405790b51f82003c19f80070002000c00583cd082e00140ab83c5002614440cf4005800e000400183c7000a510c20a87b70a120e92002c0070b5e0f1c1508001082e000c1e6800b00aa23f422b87b7086d000600382d9000e005c3e38015078a001400083cd0016007c02a815725a20554067955b072e11843ca9469017601242c287a5021633742cc8021020a4d0c2b6821905da03a43a08331229e17bc3fd8238803f00140cc801f0002002c01382f51ef60e32013c00b003e00141cb8faf054e443c88281a32279007e00b87c7000a066400f86d1000e4d0c00b8015078a001400083cd003e1a3c7ac82eb014d007e24180170966112200bc015000a005c0a48198802f001c00a83c5000a0f34005805525a251a423880170a1e108a00bc007002a01541cb80170bbe0f14002800b079a4b44a34810b00121c0c000827d02aa18ec82180610086) (ReplayFast.packedGroup 4 0x21c18983772992011402a815f0062191401e83f7107220dc41488bf106222740258059097200a40d9812b0262115c01740198126007c0858471000a004c01e800b1052034c153889d06ee016402a401581ea024a002c001000a18da004c009007e008a002c00101260bcc129801d044201140858031026e001404380130032057c021400581260efc0be86170009004e000809305e6094c133861700a2004c08d817d000b005400284be80b3114c1b4402d806200f497f802c80af362c3ee8d8880ab1f940da40358262077c1dd401b806a564402740038006006a029cf3f00350026004801a8017002c00d40518c7e006a027c3750035012e34a801a8093290c00d40478a7e006a021c4bd00350106215801a800f001c23c403f88aa006a01ec851003500ee442801a80733edc00d4037948e006a01ac26b003500ce1a8801a806302bc00d402d822e006a015c079003500a607b801a804f08ac00d4025869e006a00bc1d7002d008e2128e0e800b001c105842f041201a40a580e7013e0ceca7f8293000a106416c815a8043035c00d401f86ae006e00082a8802f15a4006401582fa008a007c00704fd002e11585e08013084c20f400580ba071a001c22500f2037a000c00700160f3400080030822105c1e28013000a00240ec838d072e))) (q (ReplayFast.packedGroup 3 0x152001c0010126004c0028019026e00241898045002a042c17c8529000616bc459800d0036013c22f88b91c1e37643998006801b16bc08586450a5204dc00087490e2e008c6ec8007106607940f4812b07fa0c02003c92f118a001a001c00100120c4c022810b006a000c253400981ea00040438667004204dc085800909da00fc0228057001a00943ab8d59135a005c4678849008100360008e0f010e008400e800d1ab2012472c8036803b000404386670042061c6ed801d0071006600280130002007c09b8019010e11cc029801d8056129a00cc001012604dc00f800500260c4c02280f50216006400580d30042) (q (ReplayFast.packedGroup 2 0x42c022802f03a600c42d6865f0a520014003886300121f2c18088932a8624cc463871b0076015c3ee8d570e6615a415540099c1e008c3e49542800f197c2d68833107a09a430987cb1c1d00160008011021611c413380450006129c2ef8027007a114c0198829005a002c44e802b0042011c0268087059a) (ReplayFast.packedGroup 0 0x1e004423880010006099c30e86330542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34303 : (runProg 6 (evenMask 217) (s34303,get4 s34303 0) p34303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h39 h44 h56 h64 h72 h80 h84 h103 h108 h120 h124 h126 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,Z6656,(R u1 Z3 1)⟩,⟨Z747,Z4231,(R Z7465 u80 80),Z747⟩,⟨Z1430,Z5059,Z1430,Z1430⟩,⟨(R Z2240 u108 108),(R Z5724 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z162,Z3566,Z6823,Z162⟩,⟨Z990,Z4531,Z7635,Z990⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6052,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z365,Z3794,Z7027,Z365⟩,⟨Z1165,(R Z4770 u72 72),Z1165,Z1165⟩,⟨Z1834,(R Z5345 u84 84),Z1834,Z1834⟩,⟨(R Z2652 u60 60),Z6260,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z547,Z4054,(R (R Z7258 u44 44) u108 108),Z547⟩,⟨Z1329,(R (R Z4874 u72 72) u126 126),Z1329,Z1329⟩,⟨(R u39 Z2001 39),Z5526,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2942,Z6464,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,Z3392,Z6732,Z35⟩,⟨Z786,(R Z4272 u84 84),Z7501,Z786⟩,⟨(R u29 Z1469 29),Z5090,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R Z5801 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R (R Z6864 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1006,(R Z4615 u126 126),(R (R Z7690 u44 44) u108 108),Z1006⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5245 u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z6108,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R Z7076 u80 80),(R u65 Z441 65)⟩,⟨Z1193,(R (R Z4790 u72 72) u84 84),Z1193,Z1193⟩,⟨Z1867,(R (R Z5380 u84 84) u126 126),Z1867,Z1867⟩,⟨Z2770,(R Z6314 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z567,Z4094,(R (R Z7325 u44 44) u108 108),Z567⟩,⟨Z1354,Z4923,Z1354,Z1354⟩,⟨(R u56 Z2050 56),Z5587,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R Z6764 u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4379,(R (R Z7539 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5125 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z5899,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z291,Z3677,(R Z6917 u80 80),Z291⟩,⟨(R u93 Z1083 93),(R Z4707 u127 127),(R (R Z7741 u44 44) u108 108),(R u93 Z1083 93)⟩,⟨Z1734,Z5271,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6146,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z496,(R Z3978 u72 72),(R (R Z7130 u44 44) u108 108),Z496⟩,⟨Z1209,(R Z4816 u72 72),Z1209,Z1209⟩,⟨Z1946,Z5434,Z1946,Z1946⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6368,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z599,Z4138,(R (R Z7380 u44 44) u108 108),Z599⟩,⟨Z1385,Z4968,Z1385,Z1385⟩,⟨(R Z2158 u44 44),Z5620,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6570,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z6794,(R u65 Z117 65)⟩,⟨Z934,Z4442,(R (R Z7581 u44 44) u108 108),Z934⟩,⟨(R u93 Z1527 93),(R Z5164 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R (R Z6002 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z343,Z3721,Z6959,Z343⟩,⟨Z1134,(R (R Z4750 u72 72) u127 127),(R (R Z7798 u44 44) u108 108),Z1134⟩,⟨Z1799,(R Z5318 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z6192,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z513,(R Z4012 u72 72),(R Z7189 u80 80),Z513⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4839 u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1972,(R Z5472 u127 127),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z6422 u44 44) u108 108),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z682,(R Z4187 u127 127),(R Z7419 u80 80),Z682⟩,⟨Z1407,(R Z5011 u127 127),Z1407,Z1407⟩,⟨Z2205,(R Z5671 u127 127),Z2205,Z2205⟩,⟨(R u64 Z3268 64),Z6612,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z6664,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R Z4247 u126 126),(R (R (R Z7471 u44 44) u80 80) u108 108),(R Z772 u80 80)⟩,⟨Z1440,Z5068,Z1440,Z1440⟩,⟨(R u45 Z2300 45),(R Z5742 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z166,Z3578,Z6834,Z166⟩,⟨Z994,(R Z4548 u126 126),(R (R Z7645 u44 44) u108 108),Z994⟩,⟨(R u93 Z1591 93),Z5222,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z6062,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z370,Z3823,(R Z7053 u80 80),Z370⟩,⟨Z1171,(R Z4774 u72 72),Z1171,Z1171⟩,⟨Z1845,(R Z5353 u84 84),Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6270,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z4062,(R (R Z7274 u44 44) u108 108),Z555⟩,⟨Z1336,(R (R Z4892 u72 72) u126 126),Z1336,Z1336⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5540 u126 126),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2969 u60 60),Z6472,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,Z6737,(R u1 Z39 1)⟩,⟨Z790,(R (R Z4306 u84 84) u126 126),Z7508,Z790⟩,⟨(R u29 Z1474 29),Z5096,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R Z5810 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3641,Z6869,Z247⟩,⟨Z1010,Z4651,Z7706,Z1010⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5249,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6118,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z455,Z3877,Z7084,Z455⟩,⟨Z1197,(R (R (R Z4798 u72 72) u84 84) u127 127),Z1197,Z1197⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5389 u84 84) u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2783 u120 120),(R Z6326 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z573,(R Z4118 u127 127),Z7339,Z573⟩,⟨Z1359,(R Z4935 u126 126),Z1359,Z1359⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5598,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3029 124),Z6526,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z88,Z3467,(R (R Z6772 u44 44) u108 108),Z88⟩,⟨Z894,Z4386,(R (R Z7549 u44 44) u108 108),Z894⟩,⟨(R u93 Z1497 93),Z5143,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z5956,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3683,(R Z6933 u80 80),(R Z295 u72 72)⟩,⟨Z1111,(R (R Z4732 u126 126) u127 127),(R (R Z7750 u44 44) u108 108),Z1111⟩,⟨Z1750,Z5279,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z6154,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z500,(R Z3983 u72 72),Z7148,Z500⟩,⟨Z1213,(R Z4821 u72 72),Z1213,Z1213⟩,⟨Z1951,(R Z5442 u127 127),Z1951,Z1951⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6388,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4148,(R Z7400 u80 80),(R (R Z614 u80 80) u108 108)⟩,⟨Z1391,Z4980,Z1391,Z1391⟩,⟨Z2171,(R Z5637 u127 127),Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6578,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z6800,(R u65 Z127 65)⟩,⟨Z943,(R Z4467 u127 127),Z7592,Z943⟩,⟨(R u93 Z1532 93),(R Z5182 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z6012,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3738,Z6977,(R (R Z350 u72 72) u103 103)⟩,⟨Z1140,(R Z4754 u72 72),(R (R Z7819 u44 44) u108 108),Z1140⟩,⟨(R Z1814 u103 103),(R (R Z5326 u84 84) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6204,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,(R Z4028 u72 72),(R Z7197 u80 80),Z522⟩,⟨(R u93 Z1286 93),(R (R Z4848 u72 72) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R Z5480 u127 127),Z1976,Z1976⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6432,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z695,Z4202,(R Z7429 u80 80),Z695⟩,⟨Z1411,(R Z5020 u127 127),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R Z5691 u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6620,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z6680,(R u65 Z25 65)⟩,⟨Z778,(R Z4252 u127 127),(R Z7479 u80 80),Z778⟩,⟨(R u124 Z1446 124),(R Z5074 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2310 45),(R Z5759 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3589,Z6844,(R (R Z188 u72 72) u84 84)⟩,⟨Z998,Z4553,(R (R Z7667 u44 44) u108 108),Z998⟩,⟨(R u64 Z1624 64),Z5226,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2507 113),Z6072,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z376,Z3847,Z7062,Z376⟩,⟨Z1177,(R (R Z4782 u72 72) u126 126),Z1177,Z1177⟩,⟨Z1851,(R Z5364 u84 84),Z1851,Z1851⟩,⟨Z2734,(R Z6294 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z559,Z4075,(R Z7296 u80 80),Z559⟩,⟨Z1344,(R (R (R Z4903 u72 72) u126 126) u127 127),Z1344,Z1344⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5550 u127 127),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2976 124),Z6486,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z6744,(R u1 Z44 1)⟩,⟨Z794,Z4314,Z7517,Z794⟩,⟨(R u93 Z1485 93),Z5104,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z5845 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z263,Z3652,Z6885,Z263⟩,⟨Z1042,(R Z4671 u127 127),(R (R Z7713 u44 44) u108 108),Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5258,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6126,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3881,Z7091,Z472⟩,⟨Z1201,(R Z4803 u72 72),Z1201,Z1201⟩,⟨Z1924,(R (R Z5407 u84 84) u127 127),Z1924,Z1924⟩,⟨Z2787,(R Z6336 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z582,Z4123,(R (R Z7355 u44 44) u108 108),Z582⟩,⟨Z1370,(R Z4940 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2115 109),(R Z5606 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3041,Z6540,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R Z6781 u80 80),(R u1 Z92 1)⟩,⟨Z908,(R Z4414 u126 126),Z7557,Z908⟩,⟨(R u29 Z1501 29),Z5150,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z5978,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3707,(R Z6940 u80 80),(R Z299 u72 72)⟩,⟨Z1118,(R Z4736 u72 72),Z7760,Z1118⟩,⟨Z1759,(R Z5297 u127 127),Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z6162,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z505,(R Z3990 u72 72),(R (R Z7156 u44 44) u108 108),Z505⟩,⟨Z1218,(R Z4827 u72 72),Z1218,Z1218⟩,⟨Z1961,(R Z5453 u127 127),Z1961,Z1961⟩,⟨(R u56 Z2846 56),Z6406,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z618,Z4162,(R Z7406 u80 80),Z618⟩,⟨Z1395,(R Z4990 u127 127),Z1395,Z1395⟩,⟨Z2182,(R Z5646 u127 127),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6588,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z6809,Z139⟩,⟨Z962,(R Z4506 u126 126),(R (R Z7612 u44 44) u108 108),Z962⟩,⟨(R u29 Z1555 29),(R Z5193 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6032,Z2435,Z2435⟩⟩,⟨⟨Z355,Z3758,(R (R Z7002 u44 44) u108 108),Z355⟩,⟨Z1145,(R Z4758 u72 72),(R (R Z7825 u44 44) u108 108),Z1145⟩,⟨Z1819,(R Z5330 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6218,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z536,(R (R Z4043 u72 72) u126 126),Z7212,Z536⟩,⟨Z1304,(R (R Z4858 u72 72) u127 127),Z1304,Z1304⟩,⟨(R u39 Z1989 39),(R Z5501 u126 126),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2895 49),Z6444,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z719 u80 80),Z4211,(R Z7439 u80 80),(R Z719 u80 80)⟩,⟨Z1415,(R Z5041 u127 127),Z1415,Z1415⟩,⟨Z2229,(R Z5700 u126 126),Z2229,Z2229⟩,⟨Z3317,(R (R Z6632 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R (R Z6724 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z782,(R Z4260 u84 84),Z7492,Z782⟩,⟨(R u124 Z1455 124),(R Z5081 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),(R Z5778 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3613,Z6857,(R (R Z192 u72 72) u84 84)⟩,⟨Z1002,(R Z4587 u127 127),(R (R Z7671 u44 44) u108 108),Z1002⟩,⟨Z1637,(R Z5234 u127 127),Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z6086,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,(R Z7070 u80 80),(R u1 Z408 1)⟩,⟨Z1181,(R (R Z4786 u72 72) u84 84),Z1181,Z1181⟩,⟨Z1860,(R (R Z5372 u84 84) u127 127),Z1860,Z1860⟩,⟨(R u56 Z2749 56),(R Z6304 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z563,Z4083,(R Z7303 u80 80),Z563⟩,⟨Z1349,Z4911,Z1349,Z1349⟩,⟨Z2045,(R Z5576 u127 127),Z2045,Z2045⟩,⟨(R Z2997 u126 126),Z6504,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R (R Z6757 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z798,(R Z4362 u126 126),(R (R Z7524 u44 44) u108 108),Z798⟩,⟨(R u93 Z1489 93),Z5116,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z5856 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z281,Z3671,Z6897,Z281⟩,⟨(R u93 Z1070 93),(R Z4692 u127 127),Z7718,(R u93 Z1070 93)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6134,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z488,Z3885,Z7113,Z488⟩,⟨(R u56 Z1205 56),(R (R Z4812 u72 72) u127 127),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1937,Z5420,Z1937,Z1937⟩,⟨(R u39 Z2807 39),Z6356,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z590 u44 44),Z4130,(R (R Z7370 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1381,(R (R Z4950 u84 84) u126 126),Z1381,Z1381⟩,⟨Z2133,Z5611,Z2133,Z2133⟩,⟨(R u124 Z3087 124),Z6548,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R Z6787 u80 80),(R u1 Z103 1)⟩,⟨(R Z930 u84 84),Z4422,Z7572,(R Z930 u84 84)⟩,⟨(R u29 Z1507 29),(R Z5156 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5986,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3715,(R (R Z6952 u44 44) u108 108),(R u39 Z310 39)⟩,⟨Z1124,(R Z4741 u72 72),(R (R Z7778 u44 44) u108 108),Z1124⟩,⟨Z1763,(R Z5306 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6182,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z509,(R Z3998 u72 72),(R Z7173 u80 80),Z509⟩,⟨Z1229,(R Z4833 u72 72),Z1229,Z1229⟩,⟨Z1966,(R Z5463 u127 127),Z1966,Z1966⟩,⟨(R u56 Z2850 56),Z6414,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4182 u126 126),(R Z7415 u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1402,(R Z5001 u127 127),Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R Z5661 u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 Z3216 64),(R (R Z6602 u44 44) u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z158,Z3542,Z6813,Z158⟩,⟨(R Z984 u84 84),Z4515,(R (R Z7616 u44 44) u108 108),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),(R Z5197 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6042 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z361,Z3763,(R (R Z7018 u44 44) u108 108),Z361⟩,⟨Z1154,(R (R Z4766 u72 72) u126 126),Z1154,Z1154⟩,⟨Z1825,(R Z5340 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6246,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z543,(R (R Z4047 u72 72) u127 127),Z7234,Z543⟩,⟨Z1321,(R Z4863 u72 72),Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z5510,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2928 113),Z6456,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z4218,(R (R (R Z7454 u44 44) u80 80) u108 108),Z724⟩,⟨Z1421,(R Z5050 u127 127),Z1421,Z1421⟩,⟨(R Z2236 u108 108),(R Z5715 u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3321,(R (R Z6640 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z6658,(R u1 Z18 1)⟩,⟨Z748,Z4234,(R (R (R Z7468 u44 44) u80 80) u108 108),Z748⟩,⟨(R Z1437 u60 60),Z5062,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2241,(R Z5736 u126 126),Z2241,Z2241⟩⟩,⟨⟨Z163,Z3572,Z6825,Z163⟩,⟨Z991,Z4536,(R (R Z7636 u44 44) u108 108),Z991⟩,⟨(R u93 Z1581 93),Z5216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6054,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3797,Z7032,Z366⟩,⟨Z1167,(R Z4771 u72 72),Z1167,Z1167⟩,⟨Z1837,(R (R Z5350 u84 84) u126 126),Z1837,Z1837⟩,⟨(R u124 Z2662 124),Z6262,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z548,Z4055,(R (R Z7265 u44 44) u108 108),Z548⟩,⟨Z1330,(R (R Z4875 u72 72) u127 127),Z1330,Z1330⟩,⟨(R u39 Z2002 39),Z5527,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2946,(R (R Z6466 u44 44) u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R Z6733 u80 80),(R u1 Z36 1)⟩,⟨Z787,(R Z4277 u84 84),(R (R Z7505 u44 44) u108 108),Z787⟩,⟨(R u29 Z1470 29),Z5091,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R Z5805 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R (R Z6865 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1007,(R Z4616 u126 126),(R (R Z7698 u44 44) u108 108),Z1007⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5246 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6110 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R Z7077 u80 80),(R u65 Z446 65)⟩,⟨Z1194,(R (R Z4792 u72 72) u84 84),Z1194,Z1194⟩,⟨(R Z1868 u108 108),(R (R Z5381 u84 84) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2779,(R Z6318 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z568,(R Z4114 u126 126),Z7335,Z568⟩,⟨Z1355,Z4926,Z1355,Z1355⟩,⟨Z2067,Z5593,Z2067,Z2067⟩,⟨(R Z3023 u60 60),Z6516,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z6766,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4381,(R (R Z7546 u44 44) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),Z5127,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z5907,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z292,Z3679,(R (R Z6925 u44 44) u108 108),Z292⟩,⟨Z1095,(R Z4708 u127 127),Z7743,Z1095⟩,⟨Z1735,(R Z5275 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6148,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z497,(R Z3979 u72 72),(R (R Z7138 u44 44) u108 108),Z497⟩,⟨(R u56 Z1210 56),(R Z4817 u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1947,Z5436,Z1947,Z1947⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6374 u44 44) u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z605,Z4142,Z7384,Z605⟩,⟨Z1388,(R Z4977 u126 126),Z1388,Z1388⟩,⟨(R Z2159 u44 44),(R Z5623 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6572,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,Z6795,(R u65 Z118 65)⟩,⟨Z936,Z4450,Z7582,Z936⟩,⟨(R u93 Z1528 93),Z5172,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z6004 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3722,Z6966,(R Z347 u72 72)⟩,⟨Z1135,(R Z4751 u72 72),(R (R Z7799 u44 44) u108 108),Z1135⟩,⟨Z1811,(R Z5321 u84 84),Z1811,Z1811⟩,⟨(R u49 Z2590 49),Z6198,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z515,(R Z4016 u72 72),(R Z7191 u80 80),Z515⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4840 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1973,Z5475,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z6424 u44 44) u108 108),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z692,(R Z4188 u127 127),(R Z7423 u80 80),Z692⟩,⟨Z1408,Z5014,Z1408,Z1408⟩,⟨Z2209,Z5674,Z2209,Z2209⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6614,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z6666,(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R Z4248 u126 126),(R (R (R Z7472 u44 44) u80 80) u108 108),(R Z773 u80 80)⟩,⟨Z1442,(R Z5071 u126 126),Z1442,Z1442⟩,⟨(R u45 Z2302 45),(R Z5745 u126 126),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z167,Z3581,Z6835,Z167⟩,⟨Z995,(R Z4550 u127 127),(R (R Z7653 u44 44) u108 108),Z995⟩,⟨(R u93 Z1593 93),Z5223,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),Z6066,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z372,Z3826,Z7056,Z372⟩,⟨Z1172,(R Z4775 u72 72),Z1172,Z1172⟩,⟨Z1847,(R Z5357 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6272,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z4070,(R (R Z7276 u44 44) u108 108),Z556⟩,⟨Z1341,(R (R Z4893 u72 72) u127 127),Z1341,Z1341⟩,⟨(R u39 Z2034 39),(R Z5541 u127 127),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2970 u60 60),Z6476,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R (R Z6741 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z791,(R (R Z4308 u84 84) u126 126),Z7513,Z791⟩,⟨(R u29 Z1477 29),(R Z5100 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z5816 u126 126) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z255,Z3642,Z6870,Z255⟩,⟨Z1012,(R Z4666 u126 126),Z7707,Z1012⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5252,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6120,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3878,Z7086,Z459⟩,⟨Z1198,(R Z4799 u72 72),Z1198,Z1198⟩,⟨(R u109 Z1905 109),(R (R Z5401 u84 84) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6328 u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z576,(R Z4119 u127 127),Z7344,Z576⟩,⟨Z1360,(R Z4936 u127 127),Z1360,Z1360⟩,⟨(R (R Z2082 u72 72) u120 120),Z5599,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3033 124),Z6534,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3472,Z6775,(R u1 Z89 1)⟩,⟨Z901,Z4388,(R (R Z7550 u44 44) u108 108),Z901⟩,⟨(R u93 Z1498 93),(R Z5146 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z5970 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3684,(R Z6934 u80 80),(R Z296 u72 72)⟩,⟨Z1114,(R Z4733 u72 72),(R (R Z7751 u44 44) u108 108),Z1114⟩,⟨Z1751,(R Z5283 u126 126),Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6155,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z501,(R Z3984 u72 72),(R (R Z7152 u44 44) u108 108),Z501⟩,⟨(R u56 Z1214 56),(R (R Z4824 u72 72) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1953,Z5444,Z1953,Z1953⟩,⟨(R u56 Z2843 56),Z6394,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z615 u108 108),Z4151,(R Z7402 u80 80),(R Z615 u108 108)⟩,⟨Z1392,Z4981,Z1392,Z1392⟩,⟨Z2172,(R Z5641 u126 126),Z2172,Z2172⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6580,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3530,Z6801,(R u65 Z128 65)⟩,⟨Z957,Z4471,(R (R Z7598 u44 44) u108 108),Z957⟩,⟨(R u93 Z1534 93),(R Z5185 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6014,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3739,Z6978,(R (R Z351 u72 72) u103 103)⟩,⟨Z1142,(R Z4755 u72 72),(R (R Z7821 u44 44) u108 108),Z1142⟩,⟨Z1815,(R Z5327 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R (R Z6206 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z524,(R Z4030 u72 72),(R Z7198 u80 80),Z524⟩,⟨(R u93 Z1287 93),(R Z4849 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),(R Z5493 u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2859 56),Z6434,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z696,Z4203,(R Z7430 u80 80),Z696⟩,⟨Z1412,(R Z5027 u126 126),Z1412,Z1412⟩,⟨(R Z2213 u44 44),(R Z5692 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6622,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z6694,(R u65 Z26 65)⟩,⟨Z779,(R Z4254 u84 84),Z7489,Z779⟩,⟨(R u124 Z1449 124),(R Z5075 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2312 45),(R Z5772 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3591,(R (R Z6849 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z999,Z4556,(R (R Z7668 u44 44) u108 108),Z999⟩,⟨(R u64 Z1625 64),Z5228,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2508 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z377,Z3848,Z7064,Z377⟩,⟨Z1178,(R (R Z4783 u72 72) u127 127),Z1178,Z1178⟩,⟨Z1854,(R Z5367 u84 84),Z1854,Z1854⟩,⟨(R u56 Z2736 56),(R Z6298 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z560,Z4078,(R (R (R Z7300 u44 44) u80 80) u108 108),Z560⟩,⟨Z1345,Z4904,Z1345,Z1345⟩,⟨(R u39 Z2039 39),(R Z5558 u127 127),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2986 124),Z6498,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R Z6749 u80 80),(R u1 Z45 1)⟩,⟨Z795,Z4318,Z7518,Z795⟩,⟨(R u93 Z1486 93),Z5109,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z5846 u127 127),Z2329,Z2329⟩⟩,⟨⟨Z267,Z3653,(R Z6886 u80 80),Z267⟩,⟨(R u29 Z1044 29),(R Z4686 u126 126),(R (R Z7714 u44 44) u108 108),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5259,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6128,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z475,Z3882,Z7096,Z475⟩,⟨Z1202,(R Z4804 u72 72),Z1202,Z1202⟩,⟨Z1930,(R (R Z5410 u84 84) u126 126),Z1930,Z1930⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6350,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z586,Z4124,Z7356,Z586⟩,⟨Z1374,(R Z4941 u84 84),Z1374,Z1374⟩,⟨(R u109 Z2116 109),(R Z5607 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3051 u127 127),(R (R Z6542 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R Z6782 u80 80),(R u1 Z99 1)⟩,⟨Z926,(R Z4416 u126 126),Z7558,Z926⟩,⟨(R u29 Z1503 29),Z5151,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z5980,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z300,Z3708,(R Z6941 u80 80),Z300⟩,⟨Z1119,(R Z4737 u72 72),(R (R Z7769 u44 44) u108 108),Z1119⟩,⟨Z1760,(R Z5301 u126 126),Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z6164,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z506,(R Z3991 u72 72),Z7158,Z506⟩,⟨(R u56 Z1219 56),(R Z4828 u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1962,Z5454,Z1962,Z1962⟩,⟨(R u56 Z2847 56),Z6408,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4163,(R Z7407 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1396,Z4991,Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R (R Z5652 u126 126) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6592,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3538,Z6810,Z141⟩,⟨Z979,(R Z4507 u126 126),(R (R Z7613 u44 44) u108 108),Z979⟩,⟨(R u29 Z1556 29),(R Z5194 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2455 64),Z6036,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z356,Z3759,(R (R Z7009 u44 44) u108 108),Z356⟩,⟨Z1146,(R Z4759 u72 72),(R (R Z7827 u44 44) u108 108),Z1146⟩,⟨Z1821,(R Z5333 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z6236 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,(R (R Z4044 u72 72) u126 126),Z7215,Z539⟩,⟨Z1307,(R Z4859 u72 72),Z1307,Z1307⟩,⟨(R u39 Z1990 39),(R Z5502 u127 127),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2901 49),Z6450,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z720 u80 80),Z4212,(R Z7440 u80 80),(R Z720 u80 80)⟩,⟨Z1416,(R Z5045 u126 126),Z1416,Z1416⟩,⟨Z2230,(R Z5701 u127 127),Z2230,Z2230⟩,⟨Z3318,(R (R Z6634 u44 44) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3382,Z6725,(R u65 Z30 65)⟩,⟨Z783,(R Z4262 u84 84),(R (R Z7494 u44 44) u108 108),Z783⟩,⟨(R u124 Z1458 124),(R Z5082 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),(R Z5781 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3614,Z6858,(R (R Z193 u72 72) u84 84)⟩,⟨Z1003,(R Z4588 u127 127),Z7673,Z1003⟩,⟨Z1643,Z5235,Z1643,Z1643⟩,⟨(R u113 Z2512 113),Z6088,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3861,(R Z7071 u80 80),(R u1 Z421 1)⟩,⟨Z1182,(R (R Z4787 u72 72) u84 84),Z1182,Z1182⟩,⟨Z1863,(R Z5373 u84 84),Z1863,Z1863⟩,⟨(R u56 Z2750 56),(R Z6308 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z564,Z4086,Z7311,Z564⟩,⟨Z1350,Z4916,Z1350,Z1350⟩,⟨(R u56 Z2046 56),(R Z5579 u126 126),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2999,(R (R Z6506 u44 44) u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z6759,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4364 u126 126),Z7526,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z5117,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R (R Z5862 u126 126) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z282,Z3672,(R Z6902 u80 80),Z282⟩,⟨(R u93 Z1076 93),(R Z4702 u126 126),Z7719,(R u93 Z1076 93)⟩,⟨Z1723,(R Z5266 u126 126),Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6136,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z489,Z3886,Z7114,Z489⟩,⟨Z1206,(R Z4813 u72 72),Z1206,Z1206⟩,⟨Z1940,Z5421,Z1940,Z1940⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6358,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4132,(R (R Z7377 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1382,(R (R Z4951 u84 84) u127 127),Z1382,Z1382⟩,⟨Z2136,(R Z5615 u126 126),Z2136,Z2136⟩,⟨(R u124 Z3093 124),Z6552,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R Z6788 u80 80),(R u1 Z104 1)⟩,⟨(R Z931 u84 84),Z4426,Z7573,(R Z931 u84 84)⟩,⟨(R u29 Z1508 29),Z5158,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z5988,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3716,Z6954,(R u39 Z320 39)⟩,⟨Z1127,(R Z4744 u72 72),(R (R Z7779 u44 44) u108 108),Z1127⟩,⟨Z1765,(R (R Z5312 u126 126) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z510,(R Z4006 u72 72),Z7177,Z510⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4836 u72 72) u126 126),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,Z5464,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6416,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4183 u126 126),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1403,Z5002,Z1403,Z1403⟩,⟨Z2187,(R Z5662 u127 127),Z2187,Z2187⟩,⟨Z3237,(R (R Z6604 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z159,Z3543,Z6818,Z159⟩,⟨(R Z985 u84 84),Z4516,Z7618,(R Z985 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5206 u84 84) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6044 u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z362,Z3765,(R (R Z7020 u44 44) u108 108),Z362⟩,⟨Z1155,(R (R Z4767 u72 72) u127 127),Z1155,Z1155⟩,⟨Z1828,(R Z5341 u84 84),Z1828,Z1828⟩,⟨Z2626,Z6250,Z2626,Z2626⟩⟩,⟨⟨Z544,(R (R Z4048 u72 72) u127 127),(R (R Z7241 u44 44) u108 108),Z544⟩,⟨Z1322,(R (R Z4866 u72 72) u126 126),Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z5514,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2933 113),Z6458,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z729,Z4219,(R Z7456 u80 80),Z729⟩,⟨Z1424,(R (R Z5056 u126 126) u127 127),Z1424,Z1424⟩,⟨(R Z2237 u108 108),(R Z5716 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3325,(R (R Z6642 u44 44) u108 108),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z6660,(R u65 Z19 65)⟩,⟨Z750,Z4236,(R (R (R Z7469 u44 44) u80 80) u108 108),Z750⟩,⟨(R Z1438 u60 60),Z5064,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2297 45),(R Z5737 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z164,Z3575,(R (R Z6832 u44 44) u108 108),Z164⟩,⟨Z992,(R Z4546 u126 126),Z7637,Z992⟩,⟨(R u93 Z1582 93),(R Z5220 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6056,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z367,Z3799,(R (R Z7046 u44 44) u108 108),Z367⟩,⟨Z1169,(R Z4772 u72 72),Z1169,Z1169⟩,⟨(R Z1840 u44 44),(R (R Z5351 u84 84) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z2668 124),(R (R Z6266 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z551,(R Z4058 u84 84),(R (R Z7272 u44 44) u108 108),Z551⟩,⟨Z1332,(R (R Z4887 u72 72) u126 126),Z1332,Z1332⟩,⟨Z2030,(R Z5530 u126 126),Z2030,Z2030⟩,⟨Z2965,(R (R Z6468 u44 44) u108 108),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3394,Z6734,(R u1 Z37 1)⟩,⟨Z788,(R Z4280 u84 84),Z7506,Z788⟩,⟨(R u29 Z1472 29),Z5092,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R Z5806 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R (R Z6866 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1008,(R Z4619 u127 127),Z7699,Z1008⟩,⟨(R (R Z1657 u80 80) u128 128),Z5247,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6112 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R Z7078 u80 80),(R u65 Z447 65)⟩,⟨Z1195,(R (R Z4793 u72 72) u84 84),Z1195,Z1195⟩,⟨(R Z1869 u108 108),(R Z5383 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z6322 u44 44) u80 80) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z570,(R Z4115 u126 126),(R (R Z7336 u44 44) u108 108),Z570⟩,⟨Z1356,Z4927,Z1356,Z1356⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5596 u126 126),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3025,Z6518,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,Z6768,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4382,(R (R Z7547 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1495 93),Z5129,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z5939,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z293,Z3680,Z6928,Z293⟩,⟨Z1107,(R (R Z4730 u126 126) u127 127),(R (R Z7748 u44 44) u108 108),Z1107⟩,⟨Z1736,(R Z5276 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z498,(R Z3980 u72 72),Z7141,Z498⟩,⟨(R u56 Z1211 56),(R Z4819 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1948,Z5438,Z1948,Z1948⟩,⟨(R (R Z2839 u103 103) u127 127),Z6378,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4146,(R Z7398 u80 80),(R Z612 u80 80)⟩,⟨Z1389,(R Z4978 u127 127),Z1389,Z1389⟩,⟨Z2161,(R Z5624 u127 127),Z2161,Z2161⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z6574 u44 44) u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3510,Z6797,(R u65 Z125 65)⟩,⟨Z941,(R Z4462 u126 126),Z7583,Z941⟩,⟨(R u93 Z1529 93),(R Z5176 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6006,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3733,Z6971,(R (R Z348 u72 72) u103 103)⟩,⟨Z1137,(R (R Z4752 u72 72) u84 84),(R (R Z7801 u44 44) u108 108),Z1137⟩,⟨(R Z1812 u103 103),(R Z5322 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),Z6200,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z518,(R Z4023 u72 72),(R Z7194 u80 80),Z518⟩,⟨(R u29 Z1255 29),(R Z4844 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5476,Z1974,Z1974⟩,⟨(R u56 Z2856 56),Z6426,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z693,(R Z4190 u84 84),(R (R (R Z7427 u44 44) u80 80) u108 108),Z693⟩,⟨Z1409,Z5016,Z1409,Z1409⟩,⟨(R Z2210 u44 44),(R Z5678 u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6616,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z6668,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R Z4250 u127 127),(R Z7474 u80 80),(R Z774 u80 80)⟩,⟨(R u124 Z1443 124),(R Z5072 u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),(R Z5746 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z176,Z3582,(R (R Z6841 u44 44) u108 108),Z176⟩,⟨Z996,(R Z4551 u127 127),(R (R Z7660 u44 44) u108 108),Z996⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6068,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z374,Z3827,Z7057,Z374⟩,⟨Z1173,(R Z4777 u72 72),Z1173,Z1173⟩,⟨Z1848,(R (R Z5362 u84 84) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6278,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z557,Z4071,(R Z7293 u80 80),Z557⟩,⟨Z1342,(R (R Z4896 u72 72) u126 126),Z1342,Z1342⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5545,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2972 u60 60),Z6478,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,Z6742,(R u1 Z42 1)⟩,⟨Z792,(R (R Z4310 u84 84) u127 127),(R (R Z7515 u44 44) u108 108),Z792⟩,⟨(R u29 Z1483 29),(R Z5101 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),(R Z5841 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z261,Z3644,Z6874,Z261⟩,⟨Z1014,(R Z4667 u126 126),Z7708,Z1014⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5256 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6122,Z2522,Z2522⟩⟩,⟨⟨Z466,Z3879,(R (R Z7088 u44 44) u108 108),Z466⟩,⟨Z1199,(R Z4800 u72 72),Z1199,Z1199⟩,⟨(R u109 Z1906 109),(R (R Z5402 u84 84) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2785 u126 126),(R Z6332 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z577,(R Z4120 u127 127),(R (R Z7346 u44 44) u108 108),Z577⟩,⟨Z1368,(R Z4937 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z5601,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),Z6536,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R Z6779 u80 80),(R u1 Z90 1)⟩,⟨Z906,Z4395,Z7552,Z906⟩,⟨(R u93 Z1499 93),(R Z5147 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z5974,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3686,(R Z6935 u80 80),(R Z297 u72 72)⟩,⟨Z1116,(R Z4734 u72 72),(R (R Z7752 u44 44) u108 108),Z1116⟩,⟨Z1755,(R Z5284 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6156,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,(R (R Z3986 u72 72) u84 84),(R (R Z7153 u44 44) u108 108),Z502⟩,⟨Z1215,(R (R Z4825 u72 72) u127 127),Z1215,Z1215⟩,⟨Z1954,Z5445,Z1954,Z1954⟩,⟨(R u56 Z2844 56),Z6402,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4155,(R (R (R Z7404 u44 44) u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1393,Z4986,Z1393,Z1393⟩,⟨Z2179,(R Z5642 u127 127),Z2179,Z2179⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6584,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z6806,(R u65 Z129 65)⟩,⟨Z959,Z4475,(R (R Z7605 u44 44) u108 108),Z959⟩,⟨Z1553,(R Z5186 u127 127),Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6016,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3741,Z6987,(R Z352 u103 103)⟩,⟨Z1143,(R Z4756 u72 72),(R (R Z7823 u44 44) u108 108),Z1143⟩,⟨(R Z1817 u103 103),(R Z5328 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z525,(R Z4031 u72 72),(R Z7199 u80 80),Z525⟩,⟨(R u93 Z1292 93),(R Z4854 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),(R Z5497 u126 126),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6436,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z714,Z4207,(R (R (R Z7437 u44 44) u80 80) u108 108),Z714⟩,⟨Z1413,(R Z5028 u127 127),Z1413,Z1413⟩,⟨(R Z2214 u44 44),(R Z5696 u126 126),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 Z3280 64),Z6624,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z6696,(R u65 Z27 65)⟩,⟨Z780,(R Z4256 u84 84),Z7490,Z780⟩,⟨Z1451,(R Z5077 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R Z5773 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3594,Z6850,(R (R Z190 u72 72) u84 84)⟩,⟨Z1000,Z4563,(R (R Z7669 u44 44) u108 108),Z1000⟩,⟨(R u64 Z1626 64),Z5229,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2509 113),Z6078,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z378,Z3854,(R Z7068 u80 80),Z378⟩,⟨Z1179,(R (R Z4784 u72 72) u84 84),Z1179,Z1179⟩,⟨Z1856,(R Z5368 u84 84),Z1856,Z1856⟩,⟨(R u56 Z2747 56),(R Z6300 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z561,Z4079,(R Z7301 u80 80),Z561⟩,⟨Z1347,Z4906,Z1347,Z1347⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z5571 u127 127),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2987 124),Z6500,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z6752,(R u65 Z62 65)⟩,⟨Z796,Z4336,Z7520,Z796⟩,⟨(R u93 Z1487 93),(R Z5113 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R Z5852 u126 126) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z268,Z3654,(R (R Z6894 u44 44) u108 108),Z268⟩,⟨(R u29 Z1056 29),(R Z4687 u126 126),(R (R Z7715 u44 44) u108 108),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6130,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,Z3883,Z7103,Z478⟩,⟨Z1203,(R Z4806 u72 72),Z1203,Z1203⟩,⟨Z1931,(R (R Z5411 u84 84) u127 127),Z1931,Z1931⟩,⟨(R u56 Z2796 56),Z6352,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4126 u84 84),Z7357,(R Z587 u44 44)⟩,⟨Z1376,(R Z4942 u84 84),Z1376,Z1376⟩,⟨(R u109 Z2121 109),Z5608,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3080 124),(R (R Z6544 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z6785 u80 80),(R u1 Z100 1)⟩,⟨Z927,(R Z4418 u127 127),Z7567,Z927⟩,⟨(R u29 Z1505 29),Z5152,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5982,Z2382,Z2382⟩⟩,⟨⟨Z308,Z3710,(R Z6942 u80 80),Z308⟩,⟨Z1121,(R Z4738 u72 72),(R (R Z7776 u44 44) u108 108),Z1121⟩,⟨Z1761,(R Z5302 u127 127),Z1761,Z1761⟩,⟨Z2574,Z6172,Z2574,Z2574⟩⟩,⟨⟨Z507,(R Z3994 u72 72),Z7159,Z507⟩,⟨(R u56 Z1220 56),(R Z4829 u72 72),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1963,Z5459,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6410,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4167,(R Z7411 u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,Z4997,Z1400,Z1400⟩,⟨(R Z2184 u108 108),Z5657,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u64 Z3169 64),Z6594,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z150,Z3539,(R (R Z6811 u44 44) u108 108),Z150⟩,⟨Z980,(R Z4510 u127 127),(R (R Z7614 u44 44) u108 108),Z980⟩,⟨(R u29 Z1564 29),(R Z5195 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u44 44),Z6038,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z358,Z3760,(R (R Z7016 u44 44) u108 108),Z358⟩,⟨Z1147,(R Z4761 u72 72),(R (R Z7828 u44 44) u108 108),Z1147⟩,⟨Z1822,(R Z5335 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6238,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,(R (R Z4045 u72 72) u127 127),(R (R Z7220 u44 44) u108 108),Z541⟩,⟨Z1309,(R Z4861 u72 72),Z1309,Z1309⟩,⟨(R u39 Z1994 39),(R (R Z5508 u126 126) u127 127),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2921 113),Z6452,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4215,(R Z7445 u80 80),(R Z721 u80 80)⟩,⟨Z1418,(R Z5046 u127 127),Z1418,Z1418⟩,⟨Z2232,(R (R Z5707 u126 126) u127 127),Z2232,Z2232⟩,⟨Z3319,(R (R Z6636 u44 44) u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,Z6726,(R u65 Z31 65)⟩,⟨Z784,(R Z4265 u84 84),Z7495,Z784⟩,⟨(R Z1460 u84 84),(R (R Z5086 u84 84) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2317 109),(R Z5782 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,Z6859,(R u1 Z195 1)⟩,⟨Z1004,Z4594,Z7678,Z1004⟩,⟨(R Z1653 u80 80),Z5236,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),Z6102,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R Z7074 u80 80),(R u65 Z434 65)⟩,⟨Z1183,(R (R Z4788 u72 72) u84 84),Z1183,Z1183⟩,⟨(R Z1865 u108 108),(R Z5375 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2754,(R Z6310 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z565,Z4087,(R (R Z7313 u44 44) u108 108),Z565⟩,⟨Z1351,(R Z4919 u126 126),Z1351,Z1351⟩,⟨(R u56 Z2047 56),(R Z5580 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3011,(R (R Z6508 u44 44) u108 108),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z6760,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4368 u127 127),(R (R Z7532 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z5118,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R (R Z5868 u126 126) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z283,Z3674,(R (R Z6910 u44 44) u108 108),Z283⟩,⟨(R u93 Z1077 93),(R Z4704 u126 126),Z7723,(R u93 Z1077 93)⟩,⟨Z1729,(R Z5267 u127 127),Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z6138,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z491,(R Z3974 u72 72),(R (R Z7121 u44 44) u108 108),Z491⟩,⟨Z1207,(R Z4814 u72 72),Z1207,Z1207⟩,⟨Z1943,(R Z5430 u127 127),Z1943,Z1943⟩,⟨(R (R Z2835 u120 120) u127 127),Z6362,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z593,Z4134,(R (R Z7378 u44 44) u108 108),Z593⟩,⟨Z1383,(R Z4964 u126 126),Z1383,Z1383⟩,⟨Z2156,(R Z5616 u127 127),Z2156,Z2156⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6554,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R Z6789 u80 80),(R u65 Z115 65)⟩,⟨(R Z932 u84 84),Z4431,Z7574,(R Z932 u84 84)⟩,⟨(R u29 Z1509 29),Z5159,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z5996,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z321,Z3718,Z6955,Z321⟩,⟨Z1132,(R Z4746 u72 72),(R (R Z7780 u44 44) u108 108),Z1132⟩,⟨(R u39 Z1770 39),(R Z5313 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),Z6186,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z511,(R Z4007 u72 72),(R (R Z7181 u44 44) u108 108),Z511⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4837 u72 72) u127 127),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1969,Z5467,Z1969,Z1969⟩,⟨(R u56 Z2852 56),Z6418,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4184 u126 126),(R Z7417 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,Z5007,Z1404,Z1404⟩,⟨(R Z2188 u108 108),Z5666,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6606,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨Z160,Z3563,Z6821,Z160⟩,⟨(R Z986 u84 84),Z4519,Z7619,(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5207 u84 84) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6046,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z363,Z3773,Z7022,Z363⟩,⟨Z1158,(R (R Z4768 u72 72) u84 84),Z1158,Z1158⟩,⟨Z1830,(R Z5342 u84 84),Z1830,Z1830⟩,⟨Z2628,Z6256,Z2628,Z2628⟩⟩,⟨⟨Z545,Z4050,Z7243,Z545⟩,⟨Z1327,(R (R Z4867 u72 72) u127 127),Z1327,Z1327⟩,⟨(R u39 Z1999 39),(R Z5519 u126 126),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2934 113),Z6460,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z745,Z4220,(R (R (R Z7461 u44 44) u80 80) u108 108),Z745⟩,⟨Z1425,(R Z5057 u84 84),Z1425,Z1425⟩,⟨(R Z2238 u108 108),Z5720,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3326,(R (R Z6646 u44 44) u108 108),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z6662,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z4246 u126 126),(R (R (R Z7470 u44 44) u80 80) u108 108),(R Z771 u80 80)⟩,⟨(R Z1439 u60 60),Z5066,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2299 45),(R Z5741 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z165,Z3577,Z6833,Z165⟩,⟨Z993,(R Z4547 u126 126),Z7638,Z993⟩,⟨(R u93 Z1590 93),(R Z5221 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6060,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z369,Z3813,Z7049,Z369⟩,⟨Z1170,(R Z4773 u72 72),Z1170,Z1170⟩,⟨(R Z1843 u44 44),(R Z5352 u84 84),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6268 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z554,(R Z4060 u84 84),(R (R Z7273 u44 44) u108 108),Z554⟩,⟨Z1335,(R (R Z4888 u72 72) u127 127),Z1335,Z1335⟩,⟨(R u39 Z2032 39),Z5537,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2968 u60 60),Z6470,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,Z6735,(R u1 Z38 1)⟩,⟨Z789,(R Z4292 u84 84),Z7507,Z789⟩,⟨(R u29 Z1473 29),Z5093,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z5809 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3639,(R (R Z6867 u44 44) u108 108),Z244⟩,⟨Z1009,(R Z4620 u127 127),(R (R Z7705 u44 44) u108 108),Z1009⟩,⟨(R (R Z1658 u80 80) u128 128),Z5248,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R Z7080 u80 80),(R u65 Z452 65)⟩,⟨Z1196,(R (R (R Z4797 u72 72) u84 84) u126 126),Z1196,Z1196⟩,⟨(R Z1870 u108 108),(R (R Z5388 u84 84) u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z6324 u44 44) u80 80) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z571,(R Z4116 u126 126),Z7337,Z571⟩,⟨Z1357,Z4932,Z1357,Z1357⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5597 u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3028 124),Z6520,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z6770,(R u65 Z71 65)⟩,⟨Z883,Z4383,(R (R Z7548 u44 44) u108 108),Z883⟩,⟨(R u93 Z1496 93),Z5139,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5954,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3682,(R Z6932 u80 80),(R Z294 u72 72)⟩,⟨Z1108,(R (R Z4731 u126 126) u127 127),(R (R Z7749 u44 44) u108 108),Z1108⟩,⟨Z1749,Z5278,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6153,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z499,(R Z3982 u72 72),(R (R Z7145 u44 44) u108 108),Z499⟩,⟨Z1212,(R Z4820 u72 72),Z1212,Z1212⟩,⟨Z1950,(R Z5441 u126 126),Z1950,Z1950⟩,⟨(R u56 Z2841 56),Z6386,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4147,(R Z7399 u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨Z1390,Z4979,Z1390,Z1390⟩,⟨Z2170,(R Z5636 u126 126),Z2170,Z2170⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z6576 u44 44) u108 108),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,(R (R Z6799 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z942,(R Z4466 u127 127),Z7588,Z942⟩,⟨(R u93 Z1531 93),(R Z5181 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6008,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3735,(R (R Z6975 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1138,(R Z4753 u72 72),(R (R Z7818 u44 44) u108 108),Z1138⟩,⟨(R Z1813 u103 103),(R (R Z5325 u84 84) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z6202,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z519,(R Z4026 u72 72),(R (R (R Z7195 u44 44) u80 80) u108 108),Z519⟩,⟨(R u93 Z1281 93),(R (R Z4847 u72 72) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z5479 u126 126),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6428,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z694,(R Z4192 u84 84),(R Z7428 u80 80),Z694⟩,⟨Z1410,(R Z5019 u126 126),Z1410,Z1410⟩,⟨(R Z2211 u44 44),(R Z5679 u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z3274 64),Z6618,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z6676,(R u65 Z24 65)⟩,⟨Z776,(R Z4251 u127 127),(R Z7475 u80 80),Z776⟩,⟨Z1445,(R Z5073 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2305 45),(R (R Z5752 u126 126) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z182,Z3585,Z6843,Z182⟩,⟨Z997,(R Z4552 u127 127),Z7661,Z997⟩,⟨Z1623,Z5225,Z1623,Z1623⟩,⟨(R u113 Z2506 113),Z6070,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z375,Z3830,(R (R Z7061 u44 44) u108 108),Z375⟩,⟨Z1175,(R Z4779 u72 72),Z1175,Z1175⟩,⟨Z1850,(R Z5363 u84 84),Z1850,Z1850⟩,⟨Z2731,Z6280,Z2731,Z2731⟩⟩,⟨⟨Z558,Z4074,(R Z7295 u80 80),Z558⟩,⟨Z1343,(R (R Z4897 u72 72) u127 127),Z1343,Z1343⟩,⟨(R u39 Z2037 39),(R Z5549 u126 126),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2975 124),Z6480,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,Z6743,(R u1 Z43 1)⟩,⟨Z793,(R (R Z4312 u84 84) u127 127),Z7516,Z793⟩,⟨(R u93 Z1484 93),Z5102,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z5842 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z262,Z3649,Z6875,Z262⟩,⟨Z1015,(R Z4668 u126 126),(R (R Z7712 u44 44) u108 108),Z1015⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6124,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3880,Z7089,Z471⟩,⟨Z1200,(R Z4802 u72 72),Z1200,Z1200⟩,⟨(R Z1920 u103 103),(R (R Z5406 u84 84) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6334 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z579,Z4122,Z7349,Z579⟩,⟨Z1369,(R Z4939 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z5603,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3035 124),Z6538,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R Z6780 u80 80),(R u1 Z91 1)⟩,⟨Z907,Z4396,Z7553,Z907⟩,⟨Z1500,Z5148,Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z5976,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z298,Z3688,(R (R (R Z6939 u44 44) u80 80) u108 108),Z298⟩,⟨Z1117,(R (R Z4735 u72 72) u84 84),Z7754,Z1117⟩,⟨Z1756,(R Z5296 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6158,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z504,(R (R Z3988 u72 72) u84 84),(R (R Z7154 u44 44) u108 108),Z504⟩,⟨(R u56 Z1217 56),(R Z4826 u72 72),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1957,(R Z5452 u126 126),Z1957,Z1957⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6404,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4156,(R Z7405 u80 80),(R (R Z617 u80 80) u108 108)⟩,⟨Z1394,(R Z4989 u126 126),Z1394,Z1394⟩,⟨Z2180,(R Z5645 u126 126),Z2180,Z2180⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6586,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3533,Z6807,(R u65 Z130 65)⟩,⟨Z960,Z4487,Z7606,Z960⟩,⟨(R u29 Z1554 29),(R (R Z5192 u126 126) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z354,Z3756,(R (R Z6994 u44 44) u108 108),Z354⟩,⟨Z1144,(R Z4757 u72 72),(R (R Z7824 u44 44) u108 108),Z1144⟩,⟨Z1818,(R Z5329 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6210,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,(R (R Z4042 u72 72) u126 126),(R (R Z7208 u44 44) u108 108),Z531⟩,⟨(R u93 Z1293 93),(R (R Z4857 u72 72) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1987 39),(R Z5498 u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2863 56),Z6442,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z718 u80 80),Z4210,(R Z7438 u80 80),(R Z718 u80 80)⟩,⟨Z1414,(R Z5040 u126 126),Z1414,Z1414⟩,⟨Z2215,(R Z5697 u127 127),Z2215,Z2215⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z6630 u44 44) u108 108),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3376,(R Z6716 u80 80),(R u65 Z28 65)⟩,⟨Z781,(R Z4257 u84 84),Z7491,Z781⟩,⟨(R u124 Z1452 124),(R Z5079 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),(R Z5777 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3596,(R (R Z6856 u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z1001,(R Z4584 u126 126),(R (R Z7670 u44 44) u108 108),Z1001⟩,⟨Z1627,(R Z5233 u126 126),Z1627,Z1627⟩,⟨(R u113 Z2510 113),Z6080,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z379,Z3856,(R Z7069 u80 80),Z379⟩,⟨Z1180,(R (R Z4785 u72 72) u84 84),Z1180,Z1180⟩,⟨Z1857,(R (R Z5371 u84 84) u126 126),Z1857,Z1857⟩,⟨(R u56 Z2748 56),(R Z6302 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z562,Z4082,(R Z7302 u80 80),Z562⟩,⟨Z1348,Z4910,Z1348,Z1348⟩,⟨(R u56 Z2042 56),(R Z5575 u126 126),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2988 124),Z6502,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z6753,(R u65 Z63 65)⟩,⟨Z797,Z4342,Z7522,Z797⟩,⟨(R u93 Z1488 93),(R Z5114 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z5855 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z270,Z3656,Z6896,Z270⟩,⟨(R u29 Z1057 29),(R Z4691 u127 127),(R (R Z7716 u44 44) u108 108),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6132,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z486,Z3884,(R (R Z7111 u44 44) u108 108),Z486⟩,⟨Z1204,(R (R Z4811 u72 72) u126 126),Z1204,Z1204⟩,⟨Z1936,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1936,Z1936⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6354,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4128 u84 84),(R (R Z7363 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1380,(R Z4943 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5610,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3082 124),Z6546,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R (R (R Z6786 u44 44) u80 80) u108 108),(R u1 Z102 1)⟩,⟨Z929,(R Z4420 u127 127),(R (R Z7571 u44 44) u108 108),Z929⟩,⟨(R u29 Z1506 29),(R Z5155 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5984,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3712,Z6948,(R u39 Z309 39)⟩,⟨Z1122,(R Z4740 u72 72),(R (R Z7777 u44 44) u108 108),Z1122⟩,⟨Z1762,(R Z5305 u126 126),Z1762,Z1762⟩,⟨Z2575,Z6178,Z2575,Z2575⟩⟩,⟨⟨Z508,(R Z3996 u72 72),Z7163,Z508⟩,⟨(R u56 Z1221 56),(R Z4831 u72 72),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1964,(R Z5462 u126 126),Z1964,Z1964⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6412,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4170,(R Z7412 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1401,(R Z5000 u126 126),Z1401,Z1401⟩,⟨(R Z2185 u108 108),Z5658,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3183,Z6596,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z156,Z3540,Z6812,Z156⟩,⟨(R Z983 u84 84),(R Z4511 u127 127),(R (R Z7615 u44 44) u108 108),(R Z983 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5196 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6040,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z359,Z3761,(R (R Z7017 u44 44) u108 108),Z359⟩,⟨Z1148,(R Z4763 u72 72),(R (R Z7830 u44 44) u108 108),Z1148⟩,⟨Z1824,(R (R Z5339 u84 84) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6242,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,(R (R Z4046 u72 72) u127 127),Z7224,Z542⟩,⟨Z1310,(R Z4862 u72 72),Z1310,Z1310⟩,⟨(R u39 Z1995 39),Z5509,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2927 113),Z6454,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z722,Z4216,(R (R (R Z7446 u44 44) u80 80) u108 108),Z722⟩,⟨Z1419,(R Z5049 u126 126),Z1419,Z1419⟩,⟨Z2235,Z5712,Z2235,Z2235⟩,⟨Z3320,(R (R Z6638 u44 44) u108 108),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3385,Z6727,(R u65 Z34 65)⟩,⟨Z785,(R Z4266 u84 84),Z7496,Z785⟩,⟨(R u29 Z1468 29),(R (R Z5087 u84 84) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z5788 u126 126) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R (R Z6863 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1005,Z4595,Z7688,Z1005⟩,⟨(R Z1654 u128 128),Z5237,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2514 113),Z6106,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R (R (R Z7075 u44 44) u80 80) u108 108),(R u65 Z440 65)⟩,⟨Z1184,(R (R Z4789 u72 72) u84 84),Z1184,Z1184⟩,⟨(R Z1866 u108 108),(R Z5376 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2759,(R Z6312 u80 80),Z2759,Z2759⟩⟩,⟨⟨Z566,Z4088,Z7323,Z566⟩,⟨Z1353,(R Z4920 u127 127),Z1353,Z1353⟩,⟨(R u56 Z2049 56),(R (R Z5586 u126 126) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3012,Z6510,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z6761,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4370,Z7533,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1492 93),Z5121,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z5879,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z290,Z3675,Z6912,Z290⟩,⟨(R u93 Z1082 93),(R Z4706 u127 127),(R (R Z7734 u44 44) u108 108),(R u93 Z1082 93)⟩,⟨Z1730,Z5270,Z1730,Z1730⟩,⟨(R u49 Z2532 49),(R (R Z6142 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z495,(R Z3977 u72 72),Z7124,Z495⟩,⟨(R u56 Z1208 56),(R Z4815 u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1945,Z5432,Z1945,Z1945⟩,⟨(R (R Z2836 u103 103) u120 120),Z6366,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z594,Z4136,(R (R Z7379 u44 44) u108 108),Z594⟩,⟨Z1384,(R Z4965 u127 127),Z1384,Z1384⟩,⟨(R Z2157 u44 44),Z5618,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6556,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z6793,(R u65 Z116 65)⟩,⟨(R Z933 u84 84),Z4434,Z7580,(R Z933 u84 84)⟩,⟨(R u29 Z1510 29),(R Z5163 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6000,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z340,Z3719,Z6957,Z340⟩,⟨Z1133,(R (R Z4749 u72 72) u126 126),(R (R Z7797 u44 44) u108 108),Z1133⟩,⟨Z1789,(R Z5316 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6190,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,(R Z4008 u72 72),(R Z7188 u80 80),Z512⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4838 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1971,(R Z5471 u126 126),Z1971,Z1971⟩,⟨(R u56 Z2853 56),Z6420,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z671,(R Z4186 u127 127),(R Z7418 u80 80),Z671⟩,⟨Z1406,(R Z5010 u126 126),Z1406,Z1406⟩,⟨Z2189,(R Z5670 u126 126),Z2189,Z2189⟩,⟨(R u64 Z3267 64),Z6608,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨Z161,Z3564,(R (R Z6822 u44 44) u108 108),Z161⟩,⟨Z988,Z4520,Z7624,Z988⟩,⟨(R u29 Z1569 29),Z5212,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6050,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z364,Z3793,Z7023,Z364⟩,⟨Z1160,(R Z4769 u72 72),Z1160,Z1160⟩,⟨Z1831,(R Z5343 u84 84),Z1831,Z1831⟩,⟨(R u56 Z2647 56),Z6258,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z546,Z4051,Z7244,Z546⟩,⟨Z1328,(R Z4871 u72 72),Z1328,Z1328⟩,⟨(R u39 Z2000 39),(R Z5520 u127 127),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2939 113),Z6462,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z746,Z4227,(R Z7463 u80 80),Z746⟩,⟨Z1427,Z5058,Z1427,Z1427⟩,⟨(R Z2239 u108 108),(R Z5723 u126 126),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3328,(R (R Z6648 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34303 ok34303)
