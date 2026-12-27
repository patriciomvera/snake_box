import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 8560036922513145774088) (lf 57349)) (node (lf 1368227) (lf 1144024264971190339) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 95668115193886) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080093924) (lf 9150539935839179931724) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 4899086345) (lf 3449251) (lf 936826793724870670) (lf 4899086345)) (node (lf 7315234829) (lf 5829873768000938803216) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 7527082324569524437036) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 1130537656016338952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938927759) (lf 10469269532) (lf 9003056025554968707094) (lf 96217938927759)) (node (lf 134152566636692) (lf 7527136352371890192400) (lf 134152566636692) (lf 134152566636692)) (node (lf 104576584825608356753915930) (lf 9371810776238875213870) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153058410315284712) (lf 1130537657895387172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30238650327059) (lf 1116999921649516590) (lf 129749620408376) (lf 30238650327059)) (node (lf 4228243487) (lf 963869286773194780) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 109963377180726) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 135248185573446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204359) (lf 3391829) (lf 74772696842248) (lf 1204359)) (node (lf 3691372583) (lf 1135019269370642508) (lf 3691372583) (lf 3691372583)) (node (lf 127557309112456) (lf 9150404802561591132190) (lf 127557309112456) (lf 127557309112456)) (node (lf 68726792478765) (lf 138552693194836) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 702640711203520528) (lf 738671708655091732) (lf 13624270987)) (node (lf 96218744414351) (lf 7526983229984559317008) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933395) (lf 7527136367765052981292) (lf 5704933395) (lf 5704933395)) (node (lf 9298276040563618513108) (lf 85221547114508) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5435957257) (lf 918841536971112478) (lf 140748494667812) (lf 5435957257)) (node (lf 1107986125593821334) (lf 8265060158517142978576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 9298167915131978907694) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782210711) (lf 900827140072210486) (lf 107758045675588) (lf 118209782210711)) (node (lf 17248559295) (lf 9298023790048298139676) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 109964048269376) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 17181139032) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 1152999579327774732) (lf 4630814725)) (node (lf 3825524745) (lf 123159664394307) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162573) (lf 9150485867354883948574) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 9298276029010826690656) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95117487743115) (lf 918841536031588368) (lf 9002947938064399990804) (lf 95117487743115)) (node (lf 4362461201) (lf 9371720687753653223440) (lf 4362461201) (lf 4362461201)) (node (lf 102762974726248130400632900) (lf 112161729380396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204444672215) (lf 137998641856532) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12013707411) (lf 900814488306475052) (lf 9076861023945032040484) (lf 12013707411)) (node (lf 516123) (lf 139647641436176) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 7822284277342989189172) (lf 16980353237) (lf 16980353237)) (node (lf 141304358953151) (lf 134150821412920) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10478164998020038606860) (lf 918841539252813888) (lf 1044949469739221062) (lf 10478164998020038606860)) (node (lf 97926681115943859833552900) (lf 116558702215196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1117010368217940032) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 630578718380752904) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 9076861010750892507148) (lf 4764803079)) (node (lf 7181017131) (lf 1144037459110920259) (lf 7181017131) (lf 7181017131)) (node (lf 8707800064226900869260) (lf 9298167906335885885470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395719213236274) (lf 882790748243132424) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7526974222789667537028) (lf 1135014318145765392) (lf 747680007421476886) (lf 7526974222789667537028)) (node (lf 1482805) (lf 8264952072126085890064) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 9372062976718496792620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957162926262) (lf 1062934734277804054) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12147925139) (lf 878300895061114926) (lf 1044926379995103270) (lf 12147925139)) (node (lf 4362575901) (lf 7379472334386467536924) (lf 4362575901) (lf 4362575901)) (node (lf 2089183) (lf 1144031965176905780) (lf 2089183) (lf 2089183)) (node (lf 141304224555201) (lf 1062957274601717828) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12953313437) (lf 1144019866924613667) (lf 1153049061915164752) (lf 12953313437)) (node (lf 12027736542807803314182) (lf 9372080982320913285148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 9298077857433082495048) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 666607516339306504) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 74771488768008) (lf 155655)) (node (lf 3557138469) (lf 954875284275494988) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852041) (lf 7084360459103108497438) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080077512) (lf 1144031966787518540) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13490004103) (lf 3391869) (lf 140747018534926) (lf 13490004103)) (node (lf 95119165653132) (lf 7084252365015470014480) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750363153) (lf 98967589650476) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 140754333794312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480967) (lf 1116999920441557020) (lf 747687702794911780) (lf 10671480967)) (node (lf 65424767508519) (lf 9150449830861283524624) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 7822338317239982850094) (lf 2056413) (lf 2056413)) (node (lf 140754200461544) (lf 137999849816102) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1252030385236402182) (lf 878307492533633076) (lf 1044949469739221048) (lf 1252030385236402182)) (node (lf 12953575599) (lf 963870386284838940) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 9150539923744552026166) (lf 942183) (lf 942183)) (node (lf 3457285) (lf 17180876870) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1335435) (lf 3211609) (lf 936823495189987336) (lf 1335435)) (node (lf 819750800901554310) (lf 117661971939395) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679563) (lf 7527136360068471586846) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 9372081013107238862932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957888523) (lf 774708755769425936) (lf 8560036929110215540756) (lf 24740957888523)) (node (lf 131404458745999) (lf 9150296708473952649232) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 105564659515436) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 1130533258238197772) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9731956873) (lf 117660831694878) (lf 936838887815823396) (lf 9731956873)) (node (lf 66524279136309) (lf 9371864802941729341456) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321693) (lf 139649654702126) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527069) (lf 10402447416) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237129) (lf 12214255651) (lf 8560226106682844512324) (lf 1237129)) (node (lf 614467) (lf 963880281889636380) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 7822338327135587500096) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 1130533264412213352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 936825693676175372) (lf 11074084997)) (node (lf 303113) (lf 136353804124227) (lf 303113) (lf 303113)) (node (lf 114912724082829) (lf 112160789856286) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493627318318) (lf 139654889193596) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 112711552835723) (lf 117660831580176) (lf 1098959680724205588) (lf 112711552835723)) (node (lf 532497) (lf 7379481334988652527632) (lf 532497) (lf 532497)) (node (lf 121510330671253) (lf 9150539918246993887276) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775308983) (lf 81372115566612) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7748434236364146507923) (lf 954857684640227372) (lf 936839987327336486) (lf 7748434236364146507923)) (node (lf 1564843) (lf 6346391615862070296604) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 9150449850652492824628) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106302) (lf 17181139000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990878240020267148) (lf 117660629622848) (lf 130849266401350) (lf 990878240020267148)) (node (lf 125908377215173) (lf 14362574876) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 9150593972437638709312) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 630578720528236552) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 1153012773601722382) (lf 4764917767)) (node (lf 15772000427) (lf 16912769148) (lf 15772000427) (lf 15772000427)) (node (lf 16040730827) (lf 139648580960286) (lf 16040730827) (lf 16040730827)) (node (lf 16577880275) (lf 74775045652488) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046286980976582788) (lf 878296495806578716) (lf 1044917583901818902) (lf 7527046286980976582788)) (node (lf 64325255864357) (lf 9371756716550672252944) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332425) (lf 7084369475098456277038) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393785) (lf 137999715598372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537312389) (lf 900827139535339566) (lf 9003056034351061729318) (lf 10537312389)) (node (lf 8389107765) (lf 94568469331996) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 138550545711156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9482770506747171569856) (lf 1107993268728021060) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1286289) (lf 918844288233209928) (lf 1153055658985029712) (lf 1286289)) (node (lf 48933166964805) (lf 7527046288075924013086) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 9371900862525073948744) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 738665109437841416) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 1098953083654176776) (lf 548883)) (node (lf 99517413499013) (lf 1008918473160097859) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 9150395795362336374814) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 138552156323916) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490069641) (lf 3506557) (lf 1153052356020912142) (lf 13490069641)) (node (lf 129753983254668) (lf 9297861653864642740240) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101206733) (lf 7379517379178834346028) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028021) (lf 1130493675819008012) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 878296495940796446) (lf 9002758795676143108132) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7822320286348798918672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 116559910174766) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 936839992360697894) (lf 2072827) (lf 2072827))) (node (node (lf 12282224791) (lf 117659824316468) (lf 130849266401336) (lf 12282224791)) (node (lf 12819292319) (lf 9297978754052024352796) (lf 12819292319) (lf 12819292319)) (node (lf 876611) (lf 9150593966940080570422) (lf 876611) (lf 876611)) (node (lf 3178761) (lf 1044949473161969744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3359067) (lf 140746615881736) (lf 872488965)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 105563719991326) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 1144037465016746080) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957921293) (lf 819734300642795536) (lf 1098959680723943444) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 6715389541134645952528) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 7527172396562072010796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511223) (lf 85221681070094) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697043081) (lf 13087522846) (lf 140748494782500) (lf 114908697043081)) (node (lf 4362543157) (lf 9298113855443775946768) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 7379517383576880857140) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606910172) (lf 10402594872) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 253979) (lf 1135007169977540662) (lf 1044942872669519940) (lf 253979)) (node (lf 1728707) (lf 9298059818845317169180) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 9371864829330008408128) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 140753058881640) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 8560172032700990390284) (lf 13221601413)) (node (lf 7046733833) (lf 139652339056707) (lf 7046733833) (lf 7046733833)) (node (lf 114912724033677) (lf 9298113863140357341214) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1130484879457419272) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293082253) (lf 10939924496) (lf 1153051256911921172) (lf 95118293082253)) (node (lf 7717953587) (lf 9150368766067990708240) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653364884) (lf 14362705964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323415) (lf 1130537656821645332) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801122323) (lf 11543085091) (lf 140748628885542) (lf 46732801122323)) (node (lf 1466523) (lf 7822131141761518780444) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 9150485879449511854132) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002361) (lf 107760394485828) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10551960982613777399830) (lf 12885426211) (lf 140753058463814) (lf 10551960982613777399830)) (node (lf 125907840311429) (lf 123155772080156) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 138551351017536) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 7231763262812585050120) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3228021) (lf 1098956382189060110) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 17046986878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681615) (lf 6715398563727063498796) (lf 16040681615) (lf 16040681615)) (node (lf 2007157) (lf 137997836812296) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 864776894858919964) (lf 82469278236694) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 7822239221555506102288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449987481672) (lf 9150404811357684154414) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528306077753) (lf 90168208441380) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295408773) (lf 117659421491235) (lf 107756837699640) (lf 14295408773)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 7527136373262611120182) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 138002668585030) (lf 3162371) (lf 3162371))) (node (node (lf 1843345) (lf 117661167542344) (lf 140753863868504) (lf 1843345)) (node (lf 57729796874311) (lf 9297933719155262193694) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 9371954905720602493000) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 8560027915313891016712) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 882780299661443080) (lf 1204357)) (node (lf 1026915284114751620) (lf 13691805772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557309112516) (lf 7379517371482252951582) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040943787) (lf 1135024768069632084) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3408255) (lf 6125057704176870785044) (lf 5033287691)) (node (lf 7449468967) (lf 6641539514444890226704) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 100067101294636) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461525) (lf 882790748511567884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973577) (lf 864777994370547742) (lf 936838887815708708) (lf 1140973577)) (node (lf 135801968320663) (lf 9298059812248247402512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728667) (lf 14362722350) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1044926383417786406) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 1135006070465912884) (lf 1108015258624950328) (lf 14429905047)) (node (lf 17114325151) (lf 963875883843059740) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 139650191573046) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 127553751547992) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 1153055654153191432) (lf 2483134469)) (node (lf 7046750245) (lf 1135023662652096579) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 7822320294045380313118) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413930598572) (lf 1144050659156279416) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42333143932933) (lf 900799095143686160) (lf 81369766608916) (lf 42333143932933)) (node (lf 4362461229) (lf 7822194185559232315408) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610181) (lf 9150485875051465343020) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672243) (lf 140754333843470) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675923) (lf 1135014319085289502) (lf 1044925280483475492) (lf 1543675923)) (node (lf 516157) (lf 9298167898639304491024) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 100067638165556) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 129752774836280) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269899) (lf 900825483422752832) (lf 9076861041537218084932) (lf 1269899)) (node (lf 97926681115943860034904130) (lf 8265060165114212745244) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 9298113881832055013440) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 1130538762238869612) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 1153035863212032012) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 15033172035) (lf 7046897673) (lf 7046897673)) (node (lf 121509793800333) (lf 1117010365936238622) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983726) (lf 747682759421771784) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093893) (lf 1116971880478695440) (lf 9002749780780306956310) (lf 112710479093893)) (node (lf 16308936883) (lf 7084360451406527102992) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 136350985551916) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968363734) (lf 137998776074262) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 46732801122309) (lf 1116999921515298860) (lf 1044926379994955814) (lf 46732801122309)) (node (lf 2056347) (lf 9150296715071022415900) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 116560312827956) (lf 17114603743) (lf 17114603743)) (node (lf 141304358969537) (lf 107762542116932) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12819095695) (lf 1116998268757762112) (lf 1062963868517204048) (lf 12819095695)) (node (lf 8412670170696942895236) (lf 136349911810076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9372081002112122585152) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 1152999579059339272) (lf 3424565) (lf 3424565)))) (node (node (node (lf 747680011046158471) (lf 3277175) (lf 1153029266276384782) (lf 747680011046158471)) (node (lf 59926403964965) (lf 1135043458626453624) (lf 59926403964965) (lf 59926403964965)) (node (lf 130855844003982) (lf 9297942734051098345516) (lf 130855844003982) (lf 130855844003982)) (node (lf 68727597867061) (lf 1130533257969762312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96216999387275) (lf 954870333855924252) (lf 1044917583902081046) (lf 96216999387275)) (node (lf 99517749035156) (lf 9150404794865009737744) (lf 99517749035156) (lf 99517749035156)) (node (lf 12691900407449987481672) (lf 963875885051019310) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141303956300021) (lf 1130531060825522212) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 117110136348821) (lf 11678277678) (lf 1098986069003108408) (lf 117110136348821)) (node (lf 8523358271) (lf 8264925057125391384604) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 105565330604086) (lf 15101305041) (lf 15101305041)) (node (lf 3227907) (lf 138004279394374) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 1117002666804314179) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 7379481342685233922078) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 9298276015816687157320) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227973) (lf 7231871349203642138632) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 9002758780282980319240) (lf 90117)) (node (lf 1400995) (lf 1144024269602144328) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 9150368773764572102686) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542600) (lf 9298113888429124780108) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205138888510980100) (lf 3187075) (lf 8560226076996030562318) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 6346382602065745772560) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 7822230229749414133804) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320661) (lf 1107970729612066824) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 10940022812) (lf 9076861016248450646038) (lf 11745239183)) (node (lf 1499191) (lf 7822284257551779889168) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 963880283097595950) (lf 1827037) (lf 1827037)) (node (lf 140754200477940) (lf 1130538757407031332) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 30238650327047) (lf 819754092724666420) (lf 134148203790392) (lf 30238650327047)) (node (lf 8523341871) (lf 98966515908636) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 9150485880549023481910) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 138005219033158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3424597) (lf 1044909887320539144) (lf 1335431)) (node (lf 100617059360903) (lf 1144026463994478659) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249731208) (lf 9297978755151535980574) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792429645) (lf 139652204838996) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7453250302387237781643) (lf 711647910458277904) (lf 8560027921910960783380) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 7822131135164449013776) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512450370236071954) (lf 7822284272944942678060) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 9298276040563618513076) (lf 1044920335097200652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035389073414974177288) (lf 954849988058832926) (lf 882795691616272420) (lf 10035389073414974177288)) (node (lf 1107989974220062870) (lf 112159850332176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 9371954891426951331886) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 140754334040102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026205551422750854) (lf 954863182198366262) (lf 1044942872669372484) (lf 7896026205551422750854)) (node (lf 17181450430) (lf 9371810766343270563868) (lf 17181450430) (lf 17181450430)) (node (lf 1925351) (lf 9150485886046581620800) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 17180876888) (lf 3195157) (lf 3195157)))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 666609716570521612) (lf 78582687194285503361908741)) (node (lf 7046897703) (lf 123159665205344) (lf 7046897703) (lf 7046897703)) (node (lf 59928551661581) (lf 9298059819944828796958) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9372081019704308629600) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 954842291477438480) (lf 1044916484390453268) (lf 112709673787531)) (node (lf 532525) (lf 6641611572038928285712) (lf 532525) (lf 532525)) (node (lf 102762089264516544363790356) (lf 9298077842039919706156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204444672183) (lf 1130511268542185492) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161191059) (lf 918828887084204067) (lf 1153055656032239652) (lf 14161191059)) (node (lf 1007679) (lf 9298275985030361579536) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 963875885453672500) (lf 14832803997) (lf 14832803997)) (node (lf 141304358887647) (lf 138005084799032) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10537312397) (lf 954868679756480547) (lf 1062963868517138502) (lf 10537312397)) (node (lf 117111747322053) (lf 9150539909450900865052) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1135024766727454784) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 7231754255613330292744) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3244399) (lf 666610813934665742) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 1144037463741677664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 9371954882630858309662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 882780302010253320) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046280383705464964) (lf 1143993478645571600) (lf 8560036930209727168534) (lf 7527046280383705464964)) (node (lf 31339638579221) (lf 98965710602256) (lf 31339638579221) (lf 31339638579221)) (node (lf 135254360342678) (lf 9372080991117006307372) (lf 135254360342678) (lf 135254360342678)) (node (lf 9372058511608756486326) (lf 1107970730551590934) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14295408787) (lf 819750793317302307) (lf 1062940778773020710) (lf 14295408787)) (node (lf 8389140541) (lf 7527046286976412385308) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 123157382692916) (lf 1826975) (lf 1826975)) (node (lf 141303956119745) (lf 1130533261996294212) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1302673) (lf 1144019866924638272) (lf 9003074071839315427408) (lf 1302673)) (node (lf 1468229558381068294) (lf 6641602572536254922782) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7986864231) (lf 963886881912291400) (lf 7986864231) (lf 7986864231)) (node (lf 3506491) (lf 6124994647185017716744) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3457353) (lf 936823494652919816) (lf 548871)) (node (lf 3557072901) (lf 117661435715660) (lf 3557072901) (lf 3557072901)) (node (lf 57729796874249) (lf 7379508364282998194206) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 123158993305676) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907717) (lf 3416479) (lf 1153049057485979662) (lf 9731907717)) (node (lf 129753983303844) (lf 7822122127965194256400) (lf 129753983303844) (lf 129753983303844)) (node (lf 1513262256791060552) (lf 9297969755648862617644) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 134706483601589) (lf 698136016963354636) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745222791) (lf 1135014318951071772) (lf 7674593222366639472676) (lf 11745222791)) (node (lf 65424767508503) (lf 9298023783451228373008) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 963882482120884270) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 882796796832153638) (lf 1024123) (lf 1024123))) (node (node (lf 10256632915856606773254) (lf 900827139937992756) (lf 1098992666072973368) (lf 10256632915856606773254)) (node (lf 12953575583) (lf 8264961085922410414108) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 1008923976489762870) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 17181925446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3277145) (lf 8560226073697495678984) (lf 1597579)) (node (lf 1035927981531652258) (lf 117661972848724) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772262603) (lf 7822284265248361283614) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 15034138720) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143932939) (lf 783715955024183312) (lf 81368558534676) (lf 42333143932939)) (node (lf 855780147877691534) (lf 9297870661063897497616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 9150449846254446313516) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040562678857908) (lf 1098963530625744908) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114908697059465) (lf 1008913529518686238) (lf 90165859631140) (lf 114908697059465)) (node (lf 4362543159) (lf 8265096187314162008080) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 9298276001523035996206) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 16844898360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1220745) (lf 12215148598) (lf 8707800059272789360708) (lf 1220745)) (node (lf 680003) (lf 8265042150715703230492) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 112163071557696) (lf 1990891) (lf 1990891)) (node (lf 3227927) (lf 1071984265065775208) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 140746884055052) (lf 13221568645)) (node (lf 860197) (lf 136353804738680) (lf 860197) (lf 860197)) (node (lf 130305886871749) (lf 9150503881753393463326) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 698134917183275016) (lf 17114718443) (lf 17114718443))) (node (node (lf 86321394720901) (lf 1008885487811190800) (lf 140747421188116) (lf 86321394720901)) (node (lf 1466419) (lf 7527055287578597376016) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 9298113870836938735660) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 1044920335634071572) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1220629) (lf 954870334929666092) (lf 91265371144230) (lf 1220629)) (node (lf 1564827) (lf 6420178592157042720796) (lf 1564827) (lf 1564827)) (node (lf 9298167940976408625308) (lf 9371810779537410097204) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099733975230) (lf 17181925432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 1008911876090232867) (lf 134148203937862) (lf 1302559)) (node (lf 117111478853765) (lf 1117010365802020892) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 9298167925027583557696) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1152998479547695112) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3359091) (lf 882783596854050830) (lf 4765048839)) (node (lf 11745452171) (lf 16912449603) (lf 11745452171) (lf 11745452171)) (node (lf 14027415695) (lf 9298275992726942973982) (lf 14027415695) (lf 14027415695)) (node (lf 16577880243) (lf 137997836664840) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 783712101566103580) (lf 1098960780235571222) (lf 1171471)) (node (lf 64325255864341) (lf 7084369458605781860368) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769429) (lf 7822239238048180518958) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295513) (lf 882795697320525860) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147990677) (lf 918829986596020270) (lf 1153049059096592422) (lf 12147990677)) (node (lf 4094009373) (lf 9297933718055750565916) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 139650057355316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564759124213952) (lf 140750642962500) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1581213) (lf 954873077803057219) (lf 140753058463832) (lf 1581213)) (node (lf 57729259987013) (lf 7822194193255813709854) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 14362935368) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 7231862342004387381256) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 140746615619592) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1008918479804039244) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 9297969747952281223198) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 139651667968076) (lf 15906726091) (lf 15906726091))) (node (node (lf 900799099506311300) (lf 3539325) (lf 6051207677487115059220) (lf 900799099506311300)) (node (lf 1433647) (lf 9371648630159615164432) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 7527091331768779194412) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205973) (lf 747682759690207244) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9346855575561) (lf 783713199668355102) (lf 1153012775078117412) (lf 9346855575561)) (node (lf 135801968418983) (lf 963880281084330000) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 9298113871936450363438) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1130517866820010022) (lf 2089211) (lf 2089211))) (node (node (lf 14429708439) (lf 1008913530995081268) (lf 17180590136) (lf 14429708439)) (node (lf 17114325175) (lf 7379562406379015110684) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 9298167919530025418806) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 1130531063778312272) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 1153049057083326472) (lf 2483101701)) (node (lf 319525) (lf 14228676692) (lf 319525) (lf 319525)) (node (lf 15772246155) (lf 9150449838557864919070) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 16644751480) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42333143965709) (lf 878301992559493136) (lf 140747420925972) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 7084324422609508073488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 7822320301741961707564) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 1044920335231418382) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14026940557) (lf 1116979577060089886) (lf 936838888352776228) (lf 14026940557)) (node (lf 66524816023605) (lf 9371900831738748370960) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241755165) (lf 7822239241346715402292) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 16845045816) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286299) (lf 1135014320695902262) (lf 1071964470836396100) (lf 1286299)) (node (lf 1613893) (lf 9371846795140289593372) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 963886881375420480) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 140754334580840) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3260777) (lf 1153029266142167052) (lf 11074183301)) (node (lf 466953) (lf 139652339622014) (lf 466953) (lf 466953)) (node (lf 121510062301325) (lf 9371900839435329765406) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452463) (lf 698140414741495816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479126669) (lf 9664225296) (lf 7674584207470803320854) (lf 112710479126669)) (node (lf 92487031301390908245950482) (lf 9297942718657935556624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098995421161226388) (lf 1135024765385277484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310323383) (lf 1130493676490096662) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004465157) (lf 11544059948) (lf 882796792335859750) (lf 29139004465157)) (node (lf 2056371) (lf 963857192145109020) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 9371846808334429126708) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002337) (lf 138001863196740) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10551960982613777399822) (lf 12886237248) (lf 1108015258624950342) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 9150593952646429409308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 139650862661696) (lf 15906676901) (lf 15906676901)) (node (lf 3195187) (lf 639585918575034376) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 140747018272782) (lf 10134610055)) (node (lf 1417261) (lf 17046683715) (lf 1417261) (lf 1417261)) (node (lf 16040845455) (lf 7527055302971760164908) (lf 16040845455) (lf 16040845455)) (node (lf 68727329415253) (lf 1044920334828765192) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 25840603750411) (lf 900827138327379996) (lf 1044917583901933590) (lf 25840603750411)) (node (lf 99517816152213) (lf 963870385479532560) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054346960968) (lf 7379562416274619760686) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 66528305946681) (lf 137999715713060) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295670933) (lf 117659421663278) (lf 936856480001851448) (lf 14295670933)) (node (lf 4362592311) (lf 7527055294175667142684) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 7822284278442500816950) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3187075) (lf 10402594886) (lf 3187075) (lf 3187075))) (node (node (lf 1843393) (lf 13422362659) (lf 9076861061328427384936) (lf 1843393)) (node (lf 44535120453641) (lf 9371720695450234617886) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 136352864600136) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 9002749773083725561864) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 8560172030501967134728) (lf 1335429)) (node (lf 1026919682161262724) (lf 1117004865827602499) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114362699776136) (lf 7822239229252087496734) (lf 114362699776136) (lf 114362699776136)) (node (lf 9224444023324234301610) (lf 1144031967324389460) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3441023) (lf 738671706507608084) (lf 9597722763)) (node (lf 7449600047) (lf 6715326490739862650896) (lf 7449600047) (lf 7449600047)) (node (lf 114912724066449) (lf 9150404810258172526636) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461493) (lf 1130511268005314572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5435957263) (lf 900806791725080606) (lf 90165859516452) (lf 5435957263)) (node (lf 855784546461073558) (lf 9371846788543219826704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056395) (lf 1117010367009980462) (lf 2056395) (lf 2056395)) (node (lf 68727329366109) (lf 1130531060959739942) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118208171532435) (lf 1144013269854871604) (lf 140753326932024) (lf 118208171532435)) (node (lf 9371810785588483047582) (lf 8265006121918684200988) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 7527172407557188288576) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 138004279394392) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 639588117598289932) (lf 4630618117)) (node (lf 466983) (lf 1135023667417153620) (lf 466983) (lf 466983)) (node (lf 59928551710733) (lf 963880282023854110) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 136354475212896) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42334217805837) (lf 900827137522073616) (lf 1044916484390305812) (lf 42334217805837)) (node (lf 3154485265) (lf 94567664025616) (lf 3154485265) (lf 3154485265)) (node (lf 48933972254741) (lf 9298059827641410191404) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775538391) (lf 1130493676355878932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3422740499) (lf 1144001175226966046) (lf 140748494929956) (lf 3422740499)) (node (lf 499763) (lf 9371954874934276915216) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 9371765743541136310324) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 138004547862584) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1286173) (lf 900827140743299136) (lf 1153051260133146692) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 112160655638556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 9371900858127027437632) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 140754334613612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3309933) (lf 1044912086343942156) (lf 1105927)) (node (lf 1400875) (lf 15033983072) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1144031963700510750) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 1130494775062216712) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835717) (lf 1116999919636250640) (lf 1153011674626949142) (lf 112711552835717)) (node (lf 12282388627) (lf 7379508356586416799760) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 138550008840236) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957968363702) (lf 882790749182656534) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10182836931262867980292) (lf 1144008871808172067) (lf 936839987864404006) (lf 10182836931262867980292)) (node (lf 1126004372394033306) (lf 9371657643955939688476) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827031) (lf 9150539922645040398388) (lf 1827031) (lf 1827031)) (node (lf 141304358772929) (lf 138001863344196) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140077751713934) (lf 1135012667535654947) (lf 1098992666073038928) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 138548935098396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7822338331533634011208) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 6051198663690790535176) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3309943) (lf 936826793187917838) (lf 1122313)) (node (lf 59926403964941) (lf 1144050653250650179) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978771065159822) (lf 9371729710346070769708) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 66528305913909) (lf 1071941932593037320) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956875) (lf 117658213703708) (lf 1071939182068957206) (lf 9731956875)) (node (lf 134152566751396) (lf 9297978747454954586128) (lf 134152566751396) (lf 134152566751396)) (node (lf 778333) (lf 8265006131814288850990) (lf 778333) (lf 778333)) (node (lf 136905775554793) (lf 1062939682415673380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117110136283269) (lf 11677491246) (lf 140750642249784) (lf 117110136283269)) (node (lf 4228309039) (lf 95667980976156) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 9150449851752004452406) (lf 17248821469) (lf 17248821469)) (node (lf 3260675) (lf 129752774836294) (lf 3260675) (lf 3260675))) (node (node (lf 352291) (lf 1117002671837872200) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 7822203200455068467230) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 9372062992111659581512) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 747672309632122888) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 1153012773199069192) (lf 155653)) (node (lf 1466531) (lf 954875282128011340) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 9297942726354516951070) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1008923977966157900) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731907719) (lf 3219847) (lf 1153035863346249742) (lf 9731907719)) (node (lf 95119232770189) (lf 6641530507245635469328) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388905489) (lf 963869287846936620) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320629) (lf 1130538755527983112) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671480971) (lf 10469531676) (lf 747687701855387684) (lf 10671480971)) (node (lf 31339772796951) (lf 8265006115321614434320) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 109962840309806) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 140754334023716) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1252030385236402194) (lf 864790088797028387) (lf 17180442680) (lf 1252030385236402194)) (node (lf 8523341855) (lf 7084369465202851627036) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 112162400469046) (lf 827459) (lf 827459)) (node (lf 3416479) (lf 17180442651) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3539285) (lf 1098953083654291464) (lf 1597575)) (node (lf 127005875364007) (lf 1144026468625399884) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9371765731446508404766) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 9298276022413756923988) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 878288798419763216) (lf 747678905762365460) (lf 1155085)) (node (lf 105015105872015) (lf 8264852992934283558928) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 963875884916801580) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618382004) (lf 1130531059214909452) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 79724190736521) (lf 954870333990141982) (lf 7674728330355460833316) (lf 79724190736521)) (node (lf 35737953558581) (lf 9150503874056812068880) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 136351119769646) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719069) (lf 107762541953080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237141) (lf 117659958534198) (lf 140750642266180) (lf 1237141)) (node (lf 565315) (lf 7527172387765978988572) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9298059838636526469184) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 17181925464) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7674584201973245181964) (lf 9463472261)) (node (lf 7046750217) (lf 1753155) (lf 7046750217) (lf 7046750217)) (node (lf 100344237589254090412032012) (lf 7822338308443889827870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 138555109113976) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049483) (lf 954870333050617872) (lf 1062930883168370708) (lf 95118293049483)) (node (lf 368657) (lf 6715398548333900709904) (lf 368657) (lf 368657)) (node (lf 102762974726248130400632852) (lf 9371864818334892130348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775440087) (lf 85222083837972) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12013723795) (lf 918828887084392492) (lf 882796790993584166) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 9372062961325334003728) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 8265006135112823734324) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388927) (lf 135250333057080) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14832345237) (lf 954868679756505152) (lf 140751447654470) (lf 14832345237)) (node (lf 125907840344261) (lf 9298113862040845713436) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1144031965982212160) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 630578719320277000) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 7674584203072756809742) (lf 4764852231)) (node (lf 11745468587) (lf 16643981379) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 136350046027806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 1130511267736879112) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980976582794) (lf 1144021517400522768) (lf 8707610882799672016918) (lf 7527046286980976582794)) (node (lf 64325255864371) (lf 9150395787665754980368) (lf 64325255864371) (lf 64325255864371)) (node (lf 135254830145686) (lf 963869287981154350) (lf 135254830145686) (lf 135254830145686)) (node (lf 2039929) (lf 747687708499165220) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 819750794189783086) (lf 140748629147686) (lf 99516339626131)) (node (lf 4094074925) (lf 7822194192156302082076) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 9150593965840568942644) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124410592) (lf 1130537660042870852) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1581215) (lf 918844280247222307) (lf 9076861048134287851600) (lf 1581215)) (node (lf 1646665) (lf 7084324430306089467934) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 116561655005256) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 675614715594063880) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 74772696727560) (lf 548875)) (node (lf 29140078338053) (lf 117661435002947) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745161) (lf 963869286907412510) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742795) (lf 9298167931624653324364) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499205) (lf 3441021) (lf 9076861011850404134926) (lf 110510650499205)) (node (lf 129753983303820) (lf 85771570872336) (lf 129753983303820) (lf 129753983303820)) (node (lf 1513254010118275088) (lf 9371756731943835041836) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104933028069) (lf 698139315498287116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745353871) (lf 1144000075715338268) (lf 747687704002871332) (lf 11745353871)) (node (lf 65424633258007) (lf 9371810759746200797200) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 112161863598126) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 1130511269750145062) (lf 1040507) (lf 1040507))) (node (node (lf 12282159251) (lf 918833285130903604) (lf 140751447654456) (lf 12282159251)) (node (lf 17114341567) (lf 100066027552796) (lf 17114341567) (lf 17114341567)) (node (lf 843811) (lf 14362787894) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 114359611883600) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 1153035862943596552) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1008922871206674499) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 963875883977277470) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1117015867252473952) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944059559941) (lf 810727102260609040) (lf 81369766494228) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 9371657637358869921808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 9298023798844391161900) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 140747891376140) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 10940039198) (lf 1044925280483328036) (lf 14026940559)) (node (lf 66524816023607) (lf 116557896908816) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 9372062977818008420398) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975724) (lf 114359611818040) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10067542152) (lf 12214362166) (lf 9002947964452679057476) (lf 10067542152)) (node (lf 1614019) (lf 109961632350236) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 9150503900445091135552) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 1130537662458789992) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 882782497476739084) (lf 10000375941)) (node (lf 3825508361) (lf 138552827412547) (lf 3825508361) (lf 3825508361)) (node (lf 112713566560397) (lf 963886879093719070) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 698136016694919176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 9003056024455457079316) (lf 95117487743109)) (node (lf 3691421747) (lf 963865987432955920) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 9371900847131911159852) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 1130531059751780372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465171) (lf 117659287257123) (lf 1044926379994841126) (lf 29139004465171)) (node (lf 2056383) (lf 7084261378811794538524) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 7527172400960118521908) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 107756837699611) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551816850382935736334) (lf 1008911876090257472) (lf 17180590150) (lf 10551816850382935736334)) (node (lf 125907571875973) (lf 1135024764311535644) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 9371954901322555981888) (lf 15638241445) (lf 15638241445)) (node (lf 3260715) (lf 6124958618387998687240) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 936826793187803150) (lf 9597689991)) (node (lf 15772016811) (lf 16913031292) (lf 15772016811) (lf 15772016811)) (node (lf 16040845521) (lf 9372062969021915398174) (lf 16040845521) (lf 16040845521)) (node (lf 16309182643) (lf 936833943771676680) (lf 16309182643) (lf 16309182643))) (node (node (lf 17043571204107) (lf 878300893853155356) (lf 140747555143702) (lf 17043571204107)) (node (lf 64324987297813) (lf 7379517363785671557136) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865737) (lf 963870387492798510) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440164409) (lf 1130511269615927332) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14295474325) (lf 954858784151855150) (lf 9076861025044543668262) (lf 14295474325)) (node (lf 8389107757) (lf 9371720694350722990108) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 9372062981116543303732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564758855778496) (lf 140754334285892) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1843357) (lf 954873085252239432) (lf 1108015258624950360) (lf 1843357)) (node (lf 40136939708425) (lf 94568603549726) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1117010368754810952) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 7674584199774221926408) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 882780298453483528) (lf 1106053)) (node (lf 810742502000967812) (lf 13691543628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595131529) (lf 9371756724247253647390) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 14363033684) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3359103) (lf 6124994653782087483412) (lf 1138699)) (node (lf 3154468879) (lf 6346391609265000529936) (lf 3154468879) (lf 3154468879)) (node (lf 15101206729) (lf 7822239236948668891180) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205941) (lf 1130494775330652172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1140973581) (lf 810734798842003486) (lf 882795691481956388) (lf 1140973581)) (node (lf 135801968418967) (lf 109960827043856) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 9371900848231422787630) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 91269867700262) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 12080144436) (lf 1099005860212703288) (lf 12282159239)) (node (lf 12819226783) (lf 7527136358968959959068) (lf 12819226783) (lf 12819226783)) (node (lf 548899) (lf 136351656640566) (lf 548899) (lf 548899)) (node (lf 3326217) (lf 1062963871671484496) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 9076861008551869251592) (lf 4630585349)) (node (lf 3825524773) (lf 1117009263874179139) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 9298023791147809767454) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 16913186940) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217707533) (lf 864770297587589136) (lf 7674728321559367811092) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 7379472327789397770256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 8265042159511796252716) (lf 64327403610195) (lf 64327403610195)) (node (lf 13798732086666477846630) (lf 1062934733740933134) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 14026940553) (lf 1116999920575774750) (lf 8560226089090658467876) (lf 14026940553)) (node (lf 8120639541) (lf 14362476560) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 963870387895451700) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 127553751547960) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 1144014369366499382) (lf 140750642413636) (lf 1302683)) (node (lf 46734412161093) (lf 7822338307344378200092) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 116561118134336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 1099008061853302892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 936825694213242892) (lf 13221666949)) (node (lf 860217) (lf 15033172003) (lf 860217) (lf 860217)) (node (lf 130306155323533) (lf 1008923974879150110) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 738675560167014408) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552868493) (lf 13087408144) (lf 738672808166719510) (lf 112711552868493)) (node (lf 12282405043) (lf 9371729694952907980816) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1144031964640034860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310192311) (lf 1130494776001740822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190509573) (lf 13087637548) (lf 8560172046994641551398) (lf 46731190509573)) (node (lf 1400987) (lf 8264852999531353325596) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 112162266251316) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002305) (lf 936856485035114564) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10671546511) (lf 12885450816) (lf 140753863868486) (lf 10671546511)) (node (lf 7822338331541218279556) (lf 9298167905236374257692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 9298276011418640646208) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 7674485120582419595272) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3211639) (lf 882783596988366862) (lf 11208351879)) (node (lf 3020251149) (lf 17047249022) (lf 3020251149) (lf 3020251149)) (node (lf 130856783577290) (lf 963865989312004140) (lf 130856783577290) (lf 130856783577290)) (node (lf 68727329415221) (lf 1130531058946473992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 25840603750407) (lf 918820090991370268) (lf 140747555258390) (lf 25840603750407)) (node (lf 134702322573477) (lf 8264961079325340647440) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549304248486494280) (lf 7527136368864564609070) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 66527500640313) (lf 137999715860516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626117) (lf 117660831825966) (lf 107758045659192) (lf 99516339626117)) (node (lf 4362592303) (lf 7822203199355556839452) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 963875885587890230) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 16845045830) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880251736208) (lf 13422362691) (lf 1153055660595642472) (lf 1008911880251736208)) (node (lf 57730333745223) (lf 6715398556030482104350) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 138551887888456) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 1153011673687425032) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 1153029265873731592) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1117004870861127756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 8264961087021922041886) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 123159530176596) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3506559) (lf 738671707447132180) (lf 13624254603)) (node (lf 7449468943) (lf 7084261372214724771856) (lf 7449468943) (lf 7449468943)) (node (lf 1008921229187940496) (lf 9297978762848117375020) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664330421) (lf 85221546967052) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140957193) (lf 900827138461597726) (lf 1044925280483213348) (lf 1140957193)) (node (lf 1107989974220161190) (lf 7822338300747308433424) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 1144031964774252590) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 1062940781927301158) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145171) (lf 1144021519816441908) (lf 140753863868472) (lf 118209782145171)) (node (lf 1581121) (lf 105563585773596) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 7822320312737077985344) (lf 1990885) (lf 1990885)) (node (lf 3326223) (lf 129752774836312) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 7674485122781442850828) (lf 2483200005)) (node (lf 319497) (lf 1144030862041055299) (lf 319497) (lf 319497)) (node (lf 59928820162629) (lf 8265042151815214858270) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 138553498501216) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81000834017446539126980612) (lf 918813493921341456) (lf 140747421040660) (lf 81000834017446539126980612)) (node (lf 532527) (lf 9150359758868735950864) (lf 532527) (lf 532527)) (node (lf 64327403610133) (lf 7822338316140471222316) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775538359) (lf 747682760227078164) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5570224147) (lf 1144021518340046878) (lf 9003056033251550101540) (lf 5570224147)) (node (lf 499739) (lf 136349106503696) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 7379562419573154644020) (lf 15101304989) (lf 15101304989)) (node (lf 115457101795695841518534718) (lf 130852286480440) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 918839882200645667) (lf 1153055658179723332) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 9298077833243826683932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1008923977160851520) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 5239505895649074839560) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3342701) (lf 140746884317196) (lf 1543577607)) (node (lf 3154485291) (lf 1117015865977405536) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 123155906297886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 85221278416904) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552966797) (lf 1134986279256350736) (lf 747680005273993238) (lf 112711552966797)) (node (lf 16308953267) (lf 7527082309176361648144) (lf 16308953267) (lf 16308953267)) (node (lf 135254830145746) (lf 139649520484396) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372063017957968232630) (lf 882787998591647766) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10182981059645083369476) (lf 1144021519279570988) (lf 8560226090190170095654) (lf 10182981059645083369476)) (node (lf 4362575925) (lf 6715389547731715719196) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 1008923976355545140) (lf 17114587351) (lf 17114587351)) (node (lf 141304224751841) (lf 1044942876092203076) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1302685) (lf 1135012667535679552) (lf 140751447720016) (lf 1302685)) (node (lf 1468213065706651654) (lf 139648446742556) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 7449944167) (lf 112163608428616) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 6124985639985762959368) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1140924421) (lf 3342711) (lf 78071231725582) (lf 1140924421)) (node (lf 3020201997) (lf 1144052852273938499) (lf 3020201997) (lf 3020201997)) (node (lf 130856783577230) (lf 7084360466799689891884) (lf 130856783577230) (lf 130856783577230)) (node (lf 68727329169461) (lf 1130534357481406472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387271) (lf 117660831678492) (lf 1098960780235833366) (lf 96216999387271)) (node (lf 134152566751380) (lf 9371765723749927010320) (lf 134152566751380) (lf 134152566751380)) (node (lf 778323) (lf 105564793733166) (lf 778323) (lf 778323)) (node (lf 141303956300009) (lf 1130533259848810532) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7822230220957683957892) (lf 13087653934) (lf 5906153528) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 9371729701549977747484) (lf 4228309023) (lf 4228309023)) (node (lf 17248821457) (lf 9298023804341949300790) (lf 17248821457) (lf 17248821457)) (node (lf 3285391) (lf 138004547862598) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 1135017065582231619) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 963865988372480030) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 9372081006510169096264) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293509) (lf 7674593206973476683784) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 882780298319167496) (lf 548869)) (node (lf 1351717) (lf 954875276826345539) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 9371729702649489375262) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 14362968140) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 110510650499207) (lf 3375485) (lf 1044913185855569934) (lf 110510650499207)) (node (lf 130303739076749) (lf 6715317483540607893520) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 8264952087519248678956) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 140747891343368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222795) (lf 13087506460) (lf 7231871364596804927524) (lf 11745222795)) (node (lf 31339772698647) (lf 105562780467216) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 9371846805035894243374) (lf 1810635) (lf 1810635)) (node (lf 140754200477928) (lf 91269867438118) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1252030384766599174) (lf 864790088998453300) (lf 114355115524152) (lf 1252030384766599174)) (node (lf 12953575607) (lf 7822239228152575868956) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 116560447045686) (lf 876647) (lf 876647)) (node (lf 3449251) (lf 17181139014) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3178841) (lf 140746615734280) (lf 1204363)) (node (lf 127005338427527) (lf 117661972586580) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328511995280900106) (lf 7379562407478526738462) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13429720636300764741676) (lf 9372062998708729348180) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 15944059559947) (lf 774698303698001936) (lf 747678907909849108) (lf 15944059559947)) (node (lf 131403384938639) (lf 86871082516496) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 8265006130714777223212) (lf 16309199059) (lf 16309199059)) (node (lf 9150688575524852891828) (lf 1062934733606715404) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9731956877) (lf 117658347921438) (lf 1153029267752779812) (lf 9731956877)) (node (lf 3825655861) (lf 9298077826646756917264) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 138550143057966) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 138001863180344) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659209) (lf 1008913531129298998) (lf 936856480538820676) (lf 10134659209)) (node (lf 581699) (lf 7822320292945868685340) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 9371846814931498893376) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 1062977065811017832) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 1153011673955860492) (lf 10000343173)) (node (lf 466981) (lf 1753283) (lf 466981) (lf 466981)) (node (lf 100344827939109294114947084) (lf 963882481047142430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 139654620758136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093899) (lf 117657408397328) (lf 1071938082557329428) (lf 112710479093899)) (node (lf 4362444817) (lf 7084333429808762830864) (lf 4362444817) (lf 4362444817)) (node (lf 117112149942421) (lf 116559775957036) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440055) (lf 85222083985428) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 91264163184678) (lf 14161207443)) (node (lf 1564851) (lf 9372080975723843518480) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 105565196386356) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106334) (lf 138005219033144) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832345229) (lf 954870336271843392) (lf 127550328864838) (lf 14832345229)) (node (lf 112713432342661) (lf 1008923974744932380) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 123158187999296) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 7674476113383164837896) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 7674593210272011567118) (lf 2617434119)) (node (lf 11611234443) (lf 16644595832) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 138549069316126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 85221278531592) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046286980775231620) (lf 878288799225069596) (lf 82469278122006) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 9297969740255699828752) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 98967723868206) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393817) (lf 90170355810340) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117110136283283) (lf 900815587817930787) (lf 8781695105466144456742) (lf 117110136283283)) (node (lf 4094074909) (lf 963864888726618140) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 136351522422836) (lf 1843297) (lf 1843297)) (node (lf 1157564759124410560) (lf 1107993270875504708) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1843359) (lf 918844280247222339) (lf 1153051260938453072) (lf 1843359)) (node (lf 44535120453701) (lf 7379472335485979164702) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 9298113886230101524552) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 1153003977105915912) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 1044909887320424456) (lf 286739)) (node (lf 88255274414894044026257412) (lf 117661435977804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485861384) (lf 98966650126366) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 136353133035596) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004101) (lf 3473789) (lf 9076870019049658892302) (lf 13490004101)) (node (lf 1062944631225090188) (lf 9150287701274697891856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 7084369473998944649260) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 738675560435449868) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6420178585566483398790) (lf 1144021518205829148) (lf 8560036937906308562980) (lf 6420178585566483398790)) (node (lf 93696104730989123407855654) (lf 7527172381168909221904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 963886880167460910) (lf 1827019) (lf 1827019)) (node (lf 1007731) (lf 137999849930790) (lf 1007731) (lf 1007731))) (node (node (lf 14429642899) (lf 954862082686738484) (lf 127550328864824) (lf 14429642899)) (node (lf 12819292335) (lf 9150404801462079504412) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 123157516910646) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 138002668650576) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3342681) (lf 1044909887320686600) (lf 1089541)) (node (lf 1035927981061849222) (lf 1008922877850550356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1925323) (lf 8265006123018195828766) (lf 1925323) (lf 1925323)) (node (lf 139104127590605) (lf 1135030265761988704) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 24740152582149) (lf 878300893047848976) (lf 1044916484390191124) (lf 24740152582149)) (node (lf 1071952929991475342) (lf 6641602564839673528336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 9371810775139363586092) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511283) (lf 747682759824424974) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9731940489) (lf 10603749406) (lf 1098968476817080356) (lf 9731940489)) (node (lf 8120639543) (lf 9150539902853831098384) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 9372080992216517935150) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975708) (lf 138002668585016) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 237595) (lf 13087719478) (lf 1153035866970128452) (lf 237595)) (node (lf 1663171) (lf 9150485866255372320796) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 9298077853035035983936) (lf 1925283) (lf 1925283)) (node (lf 3326231) (lf 1130538761970434152) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 7674728317161321299980) (lf 11074117765)) (node (lf 7046897701) (lf 138552827994236) (lf 7046897701) (lf 7046897701)) (node (lf 130306155323589) (lf 116558836432926) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 698139315229851656) (lf 16040943791) (lf 16040943791))) (node (node (lf 112709673787525) (lf 9663963152) (lf 9076861015148939018260) (lf 112709673787525)) (node (lf 3557187603) (lf 95667175669776) (lf 3557187603) (lf 3557187603)) (node (lf 990909030104334484) (lf 1008923975818674220) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805995245751) (lf 1062934734143586324) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46731190509587) (lf 117659287445548) (lf 1098969576328593446) (lf 46731190509587)) (node (lf 1466539) (lf 7379409283991684235292) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 109963242962996) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 107762541969476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 1099005860212703302) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 1144031963566293020) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 136352327729216) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 639585917635510280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 78071231610894) (lf 10134560903)) (node (lf 15771984011) (lf 17046683683) (lf 15771984011) (lf 15771984011)) (node (lf 16040730767) (lf 9372080983420424912926) (lf 16040730767) (lf 16040730767)) (node (lf 9224480056519836713138) (lf 85221278679048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17043571204103) (lf 878301993364799516) (lf 882787996242837526) (lf 17043571204103)) (node (lf 93091568025198314593337380) (lf 7527091316375616405520) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 100067235512366) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 90170355925028) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147925125) (lf 954870335063883822) (lf 1153052357631524902) (lf 12147925125)) (node (lf 8389107741) (lf 6715398554930970476572) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 7379562420672666271798) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157563659344150720) (lf 114359611818054) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1581201) (lf 117661166534723) (lf 140753326932056) (lf 1581201)) (node (lf 48933703852103) (lf 9150359766565317345310) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 123158724870216) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 738665111585325064) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 7674728314962298044424) (lf 1138821)) (node (lf 1026919682631049378) (lf 13690830915) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107132035209) (lf 7084369466302363254814) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1117010369560117332) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3383707) (lf 675621311724306452) (lf 1006739467)) (node (lf 3154436111) (lf 6420178585559972954128) (lf 3154436111) (lf 3154436111)) (node (lf 14027399313) (lf 963870387358580780) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 85221546852364) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898509) (lf 819741998096760862) (lf 90164651556900) (lf 44531361898509)) (node (lf 135802505322663) (lf 9150485859658302554128) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 1008923975952891950) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 137999850078246) (lf 2056427) (lf 2056427))) (node (node (lf 14429642887) (lf 13087703092) (lf 140753058463800) (lf 14429642887)) (node (lf 17114325167) (lf 7822284264148849655836) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 138550679928886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 140754334384208) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1153051256106614792) (lf 1409392645)) (node (lf 2617548809) (lf 1117009268907638868) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162635) (lf 9371810767442782191646) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135037413930598604) (lf 17047404670) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 24740957888517) (lf 864770297789153296) (lf 882786896731209748) (lf 24740957888517)) (node (lf 385069) (lf 7527046280379342618640) (lf 385069) (lf 385069)) (node (lf 64327135158293) (lf 109962706092076) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798705064518622167094) (lf 140747891392526) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 936828446616682632) (lf 1134993975838007326) (lf 9076734923155465437220) (lf 936828446616682632)) (node (lf 8120705081) (lf 123154966773776) (lf 8120705081) (lf 8120705081)) (node (lf 15101305045) (lf 8264961099116549947444) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 138004279394360) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 1144021519950659638) (lf 1153049061109858372) (lf 1269907)) (node (lf 46734143692805) (lf 963882480912924700) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876069) (lf 9150539929242110165056) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 1108015261108060268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 8560226075896518934540) (lf 13221798021)) (node (lf 860169) (lf 15033720928) (lf 860169) (lf 860169)) (node (lf 130306960629957) (lf 14362591262) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 1130493675550572552) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049477) (lf 1116971880478433296) (lf 8560027923010472411158) (lf 95118293049477)) (node (lf 12148170899) (lf 6715425569931664982032) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 123156845821996) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805189939383) (lf 85222217941014) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801187861) (lf 1116987273641295907) (lf 91265371258918) (lf 46732801187861)) (node (lf 2056363) (lf 86871887822876) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 9150503893848021368884) (lf 1843423) (lf 1843423)) (node (lf 141304358969569) (lf 1130517868833275972) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12819095703) (lf 13087801408) (lf 1044949469739286608) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 9371954881531346681884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 9372062987713613070400) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 639585919782993928) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 882783598196326414) (lf 11208417415)) (node (lf 7315234859) (lf 1135043453861691459) (lf 7315234859) (lf 7315234859)) (node (lf 122059750981774) (lf 95669054717996) (lf 122059750981774) (lf 122059750981774)) (node (lf 68727597867093) (lf 1062934733338279944) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961448974183116652550) (lf 918841536836894748) (lf 936831191771381782) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 100065222246416) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549304248956297288) (lf 7822284274044454305838) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 13872496543863466033208) (lf 1044925283906158628) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117108525670533) (lf 11677319203) (lf 1044942872669356088) (lf 117108525670533)) (node (lf 4362592287) (lf 963865988238262300) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 8265006136212335362102) (lf 17248821471) (lf 17248821471)) (node (lf 3219847) (lf 127553751547974) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 13423370312) (lf 9076870070726705397868) (lf 303139)) (node (lf 48933166964745) (lf 7084333437505344225310) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 139651399532616) (lf 8121032777) (lf 8121032777)) (node (lf 3195205) (lf 747672308692598792) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 936823494653034504) (lf 1138823)) (node (lf 1368103) (lf 1135019264605519939) (lf 1368103) (lf 1368103)) (node (lf 127556839309448) (lf 100066161770526) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792478797) (lf 136353669906516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 3539327) (lf 7674584206371291693076) (lf 11476787339)) (node (lf 61026049810447) (lf 7379409277394614468624) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 9371765739143089799212) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 936833944040112140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5435957261) (lf 918821190502998046) (lf 1098968476816965668) (lf 5435957261)) (node (lf 1107989974220161174) (lf 963882480107618320) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956932425629850) (lf 123156980039726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050138345532) (lf 1130533259983028262) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118208171532423) (lf 864791188510081078) (lf 936856480001867844) (lf 118208171532423)) (node (lf 1441187619047702584) (lf 9150449837458353291292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 8265042170506912530496) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 138004547862616) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 639588118806249484) (lf 4630683653)) (node (lf 860199) (lf 1144030866671910996) (lf 860199) (lf 860199)) (node (lf 44535388872717) (lf 109961766567966) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 139653010145376) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321394720907) (lf 918813493921603600) (lf 936830092259754004) (lf 86321394720907)) (node (lf 385041) (lf 9297933711458680799248) (lf 385041) (lf 385041)) (node (lf 64327135043605) (lf 963882481986666540) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672231) (lf 85222083723284) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10134659219) (lf 819749693805658147) (lf 1153049058962374692) (lf 10134659219)) (node (lf 1007677) (lf 138548129792016) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 7527136372163099492404) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953199) (lf 138004682096696) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10478164998020038606868) (lf 918839882200670272) (lf 114355115524166) (lf 10478164998020038606868)) (node (lf 97926681115941660810297348) (lf 8265096193911231774748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 14362869824) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 6124949611188743929864) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 1153049057351761932) (lf 2617319431)) (node (lf 3020251147) (lf 1135030259721961507) (lf 3020251147) (lf 3020251147)) (node (lf 8117504253868195217548) (lf 9150593953745941037086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679251) (lf 137997836550152) (lf 7852679251) (lf 7852679251))) (node (node (lf 6346382602072256233604) (lf 1134986279256612880) (lf 747680006213517334) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 7822230214356251344912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122060220809366) (lf 9298276000423524368428) (lf 122060220809366) (lf 122060220809366)) (node (lf 9150697582724241866934) (lf 1130531059885998102) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 810743594935025710) (lf 1153035864956862502) (lf 10537312403)) (node (lf 4362575917) (lf 7084324429206577840156) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 14362771508) (lf 14967038111) (lf 14967038111)) (node (lf 141304224751809) (lf 1130531062973005892) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10671595665) (lf 1135014321366990912) (lf 9003056057440805912656) (lf 10671595665)) (node (lf 12027736542807803314182) (lf 9298275991627431346204) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 9150503904843137646664) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 666607515399782408) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338245) (lf 3424633) (lf 1044913185855422478) (lf 40133315338245)) (node (lf 7315234853) (lf 1144052856904466556) (lf 7315234853) (lf 7315234853)) (node (lf 130856783528078) (lf 7379508371979579588652) (lf 130856783528078) (lf 130856783528078)) (node (lf 112434528969722038816768052) (lf 1098963530357309448) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 140747555405846) (lf 9731956871)) (node (lf 1098977826827436180) (lf 7379562399781945344016) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778315) (lf 9150449847353957941294) (lf 778315) (lf 778315)) (node (lf 141303956283625) (lf 1071946881670430756) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 1116988373153112110) (lf 127550328717368) (lf 1237015)) (node (lf 8523341879) (lf 7527082315773431414812) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 9371810780636921724982) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293443) (lf 138004682096710) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 1135017070347386952) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 8264925058224903012382) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 116561923440716) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 747672310840082440) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22144328775100a4bbc2c683e08d5744d498c86ab1fd91e062f4806b03f20e9c977934b0f010f661d683d88d57446435585b726624d429adc0f70f36200a9acc6ed26aa44da9abc5ef26a11aae355934ca6ab17b430053538a2a143c26e46aba2321aac9a8c23b22154d3e1a782aa8d5744a403483a7040217bc355822f224a0c0c899934925f14d360d490d2a6971f9c40483e08d5717bc20a86aaa69300fc25d8139077e061c3fa87a791061e9a9a3c30b0d6d4d1628a84dc88b30eb40288458a63f201c98f86b6a68710a423d53418c16189a99fc5cb0c014cf609c8186a677169c2d4802c88b3116c1eb444d88b2113428f53398ab6147a272c7ad10ca139299bc5e50c914cd62f283dea667070c02680e0a66317bc300532f8d7216d2996c06106454cae333835aa65315843a7532786260c5c1ad53258f2a4c8e3f3887ca64322144258596a63f20e443d531d8b8e180298dc201045d1e4e3c98082a633094c88c530d80c24c3404153178c2218ea982d3050c6d4c5633187230d414c4e3d987bea62309b41ad52b1a5621fda987c03526054c363ca87e710124af2191c3a706454c2e9248800a61317c439f92cf260f16ac32c485187be4aa442853058b561a82981c3a50b8612e41df53018f2a1f9c40483dd874e0f72272c3a7100a0f72271c4e30a1a139297fc05503594bf625284e0a5f7198c2ea85b4a5f306ac84f52f789760efa97ac32325e34bc40c347f1875a1fc2979c04d03864b2a978d2eb10090c8e2f383e086430c841a38322a5df018c04b8012a5db1a8416c86408f3721dc3cd52eb90ca1eb2974c1b10e1a153c1c2873923fe0742973c55b09b94b960c9855f09c14b8e0b6854309a1494e1cb9252a5c31044355c5cb0bfd1a9621484768c831aac2ce86a48c7b19042cd863c814311f423a80a1021d131e263851ea5bf026c06f51df8cc6175435151db871e0c6a378c6f123be476c8eb52dd8b324b6e2cd8658a3bf1bc48c451db8de6477a378d2db23b61bc48c352db8dea1bbc8c552d98cc64b3a96bc09b021d1b8638987110ed11b7636e85a50dc14b5610082318bea08c2969c38924b14b4644f87e5868a1fcc3f247dd91021f72967c5f10e7e1b6a966c28b0522099c07052cb81360382964c1b903660382963c4a70cdd4b16400886f910a21ba961c20304ce00b2960c73f0cb14afe01185b4a57b17a41efc3a707bd21ce4328872a5770b541ad52b9840217cc2da52b78aae11da95ac06d25454ace9598ae70cee2b7a959c6790cf62cc2958c8850f251ffe95488148f231ffc4418790a55f09941554ed19e860b9c76852ad89822234411c88110454aae32b810f08ed22262f586008f0b22243c2883d0ad921fe1b0839e8f0f1e1c43f43bd874a0ef2954c8830ffd4a9e285851d08bd4a9638a86650a3d4a8e132809f021d4a8634e872ea53f064c2af81da81d315941cc874c81cb039400b80e8a53b14fc1e1845ea5371c4c2ae86d50e954a6634c86870b694a5e1b686250e3d4a5642188450fdd4a4e29184e90ad14a4638885410d1e1cca947c38d0e994a360d7856d097a06fa398c5450e614a2e21787170ac2192c3a683490c354a26388872f0e62198c2e785b4a50f01541ea477780261ddc3ba52858ade1cec91ec89510750006005800124794a0e1cb874ea5031734301527f8daa1db293ec56703e949ee2f7822ea4f3027c150810ea4ef0b741ad52758a7e118a415c2d506391df63be882b09e907260d981c88e9f1c4c3a75271875a49c2939c3ad03fe015c016527187b6123c1ec526f8a7e147a3e5c00900021f2a3d1c8850f45217e441885ea477176402b83d68ffb20e43fe47cb82ba48ec27a47c9910a1f223c1c7830f95028e0dc80a2a47b13d491e83be90a7214c936c8651055490e1758d5a8f7b490c3de5269840249a2935c5390852124422f5269845e17bc20f525da4ba1ef2933c64305611e3e3de878f24cb20ec2b752638e2608c42f985f50e9d49862fa822ea4bf0804118525d912e20ea92dc16302e200b292cc2650561495e29f84cea4ab49142b752538e26158432b874ca4a314e424c845ea49f1fe43ccc8770f311e9643287a490b321dc42c524d8cc61a8291dd23b0f45492e3888730a49322143fb52478f6620f2922d2051079490e44b8886a4831514232523f89ea48f63fb923b910a20a291cc7d911021ed23a4c7130e9148de1bc838319e548d633c83690e3948ce3088638a463099415646098b321b6a303c6070b321822917c28906b6081c16582eea45b1e2c448522b814a187490f52298be21b6a60cc385183105ee0bd83cf09ad489e44a8886a44b481490bc367242d488e1a782b4a443080c102835aa43f0994146521d962a0b1c65b521b885a147a90cc7110c6a1cca424c70b1091485e38585350cf21c72188c37306214856904839ea4271fac3d9c88b0f651f5e44587d6a4230ebc1d8851ea41f0b54906c26506b5482e0d78535037d482690287ea86230b3418848498a6a1c723f8c5d507b11e363c687f08ee71dcc4248596827f04fc0165207894a1342902c88b1111480e3f49201912e1ef28ffc89d0f8b21143e24895912e22528fec0a505191ee644a88970fd11e2e3c587b88ae706bc2948361037d15c60d8855106ee074227dc57309f615c28fdc61b06aa147a8fcc42f08e9) (ReplayFast.packedGroup 6 0x1f4441e4817891a205c40a92492552225a996c065265a0a749ad538385aa0be29c0c5f504594dfe16e92c6a6fb09b42da537b8a26147423b537989960f6a9bbc5a30c6d4dd62b181daa49f170404b803b050202f492783bca6e717ac98e5099897642629b8c5c90bda1bec300536f885211729b6d26d10094dae2dc85f8a6d317441ed53678faa1ec29b2c537099d4d762b1839103b51de63bc80f6a66b012c2e583d6a62b2014975933ca617027407052fb8f461ea297ac07101254a862f686fb25e9441610085f3263600b416d814890d721ac88e823f22091de63cd8778a52f4c2c1ef528d899e145422f52638852117a91ac0970eed47ee2e887aca267132c3f851298bd6180a887c56503b53bce21680a29ddf3bbc779851e9fdb4bac00948979fda0ef2445c5c70c05221690081d0910710d424648818e12198c38348798ba20f5a43bc50d0a2a11da05fc0bf005921ae12a823b221d21a62f9822c909b140c42648658aae1a92427c7a5002521362838476908b14a494648438402498a41cc71723f520de1d69128906b0eb497d48338e164a5a418c711254105ee29f817a837f06bc0df41cd836207320e9c1b103a51c863858720841f07dc10741c1835e07020dec1af03790ee61d283b887770e941dd43c1874a0f02188c325062107460d881d0839f06c40e7473d8e1a1cf239cc70d0e711cde3868736905b1c2c91a471d8e161c721f1c3a707c51c7e385871e8e771c3439d481d880244ca3f9c6f926291f1e3f987c68f771fcc3dd47d3908a1f4a3f3c84510851e263f387888f3b1f9c3ce47958fce1e523bfc8390efd206641c882c900f20e4403404390d2010a408c8691021202e434880a8f3f21a43cf47d991021f623e8c88b0fa11f3e44587ce901f222c4074661912e19823eac8970fa91f6e44b87da901b219443c47e390ee2062169c88505a5109e44184268f9b220c3e6477191061dc2330c86b0cc1165e42785968fc321342cb4501906e14023eac8310a011f4e41a85008fa320cc28044a3903a128a213c80d084d0d163f183448f9f1f841a242d38fa60b4a3e6c7d105a51e263ea82d284c71f3c131477b8f9a098a021c7890085004e3bd80128ef31de400947718ee2004a3bfc77f00254cb60329334a6470fdc99652c78e2a4b1a95ec06b25794a7e0da929e8e631c443985287875a4a1a947c713251d4bde2f79280a4f301d493c4149836e0522337c7150cdd09c610182708e8f1c4c3a3474b8e261d2a3a6c7130e9908b6100822c84570804115421d83fe087210dc1ff0435085e0ff8216843307fc10c4229840208a21eac3ad07a90f6e1d683da8c371c5c30d472f8e221cba396c7110e591cae388872a85bf081416f44b1876212c210ac1ff0429076e0da81da8e671c44399484986de21221ebc3ad07ad0f4e1d683d2863301dc18c48618ac2218294dc393253503a638980e8a4770eb491d52198a8a4862894c45107ad434e1a7834906391dd625284dc845f1dd40d490d3045e01a4894520f8862147a89bc40125ed44ce01f92f6a233184431b44598ba21162885c38f241d08be3ba81ab045d427e282935c8fef10b423147ad8852118a23ec61123f10f862ae9282845f11f488c822f0486442a117d12908fa446489983f5213e177c1d38775040201c499190d302721fdc1f09137100a17d443287ad267a0c0c117532383521dd2930c6b70f5f4c8c3d7431984020c6493047f7874e1fda9b1c77710014d8628a84e6905f20bc0c3535f885211d2410c88b10414bde1d285bd25ed13260a1851e898f132426343bf874a0efa118c07704020c6411853158b9e4c529acc5df07bd4d5e083802c90a3177c42852858c26147a430c6572505212e324859710c2221442551358a7e1342892d2e303e921d62a7928489af178c43a447da25244d488c935709ae44cc1f49125226a0f9423e53518852147a23ec5cb0c0511e623c850f08f9218e43b8862a69b0a042e0844326814bbe04a80f68fbf225c3ef834490eb182c35b887510fa22143f3884b0f5e165c007818689af4bbc26b534b82724c6625d803f02b94be62ab857ea5eb198c36c52ef8eea01c4885823b223149ee2e39316a0cb0bac25f815c9fdb16041ef47f786164bd23bad11904a63fb22c1c3a50b05135e98c8fed226a135c0d491290fee105489291332232434c034877520ca1b949a55065a23244a43fb90d30eea44cc0348415224a0e9c83292f88eeb0c0c1838774a0cb4bbc9a485b726b11fde9a69119022201a4049801b0096011c892909f0fee1b948329133221617bc117830325dd1fde0888093008e427c0259125003601a41d3913326a217bc1178605060616dc9a446ab8d920c8226bd3191fda44d426b86aa8eeb442c100927a89af06a43ba44d389a6141426b4583897600fc27a8829105a221441c87f710f60efc2c186b6a6bb140c26e4775a252434c3ba91332232105489280690dca4d74885830726954d763ba912921a644cc20a91250bf601a43728201045e0c0c9a5d2f925df04e425d818709ea20be3d787e7105d1dd686991290eea442c832d119060e17a403483a707c2201443287ad030e04e497c47758bde08041179129208a2c4c86985ef040208bc1818774a08b1b24271477580d20e9c0d5812f0252427c8229065027200dc0c387a90f5a)) (q (ReplayFast.packedGroup 6 0x13ac58b5487965a13ac59e54858762137aa41c5d10b9e1332a40c527242a1c7a3f6c7dd0fd951fe38b86170a3d51f60cd819f005951ee2a7870d035e14a43e85479894a133aa3bc3ad075e1172a3ac6890d3616d2a39c54f276a48f42b654718b4a1664353546f8a5251629dac37f276951b6294945928d7491c2b654698a525164923856ea8cf175489983d928cb03640e4450f8a2a143c270546383a6518692e856ca8bf225490083852862074c32180eb08fd4d862ad936108fd5176252945b8ab64b9c26f86ad02fe4ba2a2cc36b01620702a2bc54f0aa230daa2ac38b07321db2a29c42908c951468d4902b07da4702a27c0ff08f151362a4924aa5db4bb417c544b82d60c02a24c55b08fd511e32b82aea88b0e5c159c6c10aba1d2a157c2b306920abaa21c55b031e1382a19c6c110c1360e36a94329a63360c6a8832d1a61360e19983251b0551060b684cea7c30ccc9f0543f8ab21d5c1cb874ca87b17d4115543b8a4e20b2a1cc4ad029150de28284e0a86b01d4114543383320c7aa18c3850aa61ceaa17c55d251d50b621880a2a8570db41b58bb0a7bf052c9ef539b8b9e4e6c31d53078b4a4c1a968c70d0d620b349688738828319ac0a0526781d6499aa14c0770451509e361874aa84b0b3419482ee842f085ca11c5d70ba61cca9dac54f2769508627584c4906714c441948138f1a204aa0fc75d283b1a44397541b886203ec05154198446476aa0bc671109150561bc8738a827224c9de541186d219f438e540b819a502aa06c2650206195ca06540f84ca50361cb82b0a8170304016540985aa0bf2a03c50f08c550162e883d8a807154c9db540189a24ffe28a8462a7fb1d749fdc53b0e5d4fe60b984d0a7ef087c18753f58baa0f5a9f9c22b0ca211e29f8c5f304554fbe44a873aa7db12a40a448258f7620929f5c28d27d30a242e9821aa7cf05ac17e53e58e460a2a9f1c4a509bd4f8633d86f6a7bf19c417e53dd84420c3a9edc34705f94f6603a802ca7af065c27153d591221f9c2b453d381aa0a329e8c3850e724f3e8ff81d2a79b4a9435353cb814a4f2630e828ca78f1ac471953c59132481441653c3869e0a2a9e0c34905154efe29686770e394ef633b8848a44f489c38e53bb8fa622729dcc38905614ede1bf93b58d621ce29d9c44510221eda9d8c5d7042d223e4478811088d4ebe14493ad84d218da9d5c4cd2753015443c50df8b9e1a8c2d586369ff705fc356831e9fcb173410b47c38f3e1f0a7f1d0df1fca01ac0348fe29fcb437c7fd80671fc9437e02e805f00c2437a9d3c4bb007e48fc1df53a58b9a4e8e0248218a73f17249cf413f80e604fa9d0d2bb0d4d05060a082dea70b01d49c2539f8bd61bfc300539d8ab21d2a434c07510d14e6e2d586a6a7331e540415397809e08628f2c5d923c94e3e33382dea673176402b9394a52f08b4885931aa3ef014c2eb82f7043547ce02883d48c33176402b83da84e3186413851ed8b56166c35351e580ae0f628e9c5cb082246e2899c055226546e60288836a333172437f85fea2db17141de514182e60bf289bc42b0c35441616a831ea06b10fc24647918f220f7a150d1990542094c81a47918f22020a3cbc7970179433e2eb821aa11b0b541c7831e9f73140c270481782e6481a3c0c18f02910a863c0812f05411e0640b921f051a1e048f990cf228201247dc823f22d93ee61a4834f00e208a4116831f0b4e063496147818f02474c8679141054247b47dc83e907de46e48f2849324753ee61509137219e45042e6878123a60a84088812f1f7141860248071272d3ee68308097265a44a48fb48178f02474c867914100920a8408891ed025204d4097908d23ca418403283ef102e47cc441c5cd0431205e2ef83df102e200c8dc87e3110648ea3c0c2a10f0244141508087219e45040248fb91f6e120420c9397271d44de094908ca20b105494b5103894a4ce23c0c13523c9119e25d83be854306a48e982a10f02418402291ed09c6119c89b92f522d9119e1f29103211a018c88291f30bbe0f7c40092492732479420991b9103a119a9ccd08d02362cd2882c3e5211a105c8f2811b08f217ac89b916d00e211e411681ab05264412150c2a1271f45b489bc23b23310a868e9806d10d247dc3c09061008a024c1f2809b22063ee47db80690bca0f7c4009249226e47cc20a93970bde46e48a0822d0b8a01041de82a1086a0a2c0714b1f87de0f7a3c0c781211a2c7c036809300924504867c24723312c7e8f691030f02423403690cf09c62c7c94bd13723e52c7e0528415082e46e48f28461087e2c7a89bc2552331433e1f2811f23ca4e3420b81ab23a646e48f990cf00d200ec2ef9297226d1e069c791030356433c09c80372332022404783e51f723edc123914104aa47cc9cb91d30f0245b29cbc5ef0b9a4e5698d822d0436442c10c53938bb2086a9c8c34905194e3e8cc8247228201240498071047645b29c6c04b0826024a9c5c5d904313fb609c8fed030d4e269ad877d8efa20129b1c139012e00dc1d3936326b5119e0d590ce88c311842838466a70f498c214850308e94e1615385f324bd21a61538868a6b701a41ef480d8d0216d22c1c6ed0b051ade32e93030d6e20343fd52ef907615b2882c06507ba232440188770f364bbc8824817807610fc40b48978ada) (q (ReplayFast.packedGroup 6 0x6cc1a581b50e464ea4a4c812d0746217aa4fc24904a63b9aa4ec1b9036a125c0875499805e171c31d85a310b601941aa834b056208f4129822d1e0d4ea601785c70c76168c301408d8b8e142c28c844f08224ea41e9863b0c7a168c04692e0a92f4cdc72c485b805e171ca4b863d0c72168c42d5497a62e3a1c391932d86a23f94a4b805305f94c5e7778e5480cb00bc03292510b8e4cb498b4e8f806600c474752519d5a524473940659d5a0194928949184a63cd29a6c2531e6149462f58065005e18441aa82890ba607fc289834b0a164944a4894990e964d3497b848f0c6e1cbc34086910b6a007410d54998a32144c26e85eb06aa0a2401785d303fe18441a886ff0cde16d4a4c934d08de4bdc77f8497119152662f5802f06aa0a242e986110ea2216c31b54918bd6174c300534d86aa0d2c32c846f055549462f5802f06aa0a242e986010bd600bc30883550512174c0dc81b724e614740d9834b0a1606d437e86fb07461cbc31b860324a2126c0fa532d8bd6216a032cead005e18441aa82890ba64cb40dc81b724e607fc7308e730bd6399c737934d005a16d40298e4f0c0212ec37280651cb201aca458e6f1cce1df474140658dca39bc733931b10d21af47268e8300ca1df29a6c5eb0ba618049a6948b8dfa3a1a9a6c5130a324cee26e8a46a66f08ec72e532d837206dc939924f1cce39841f48e6ea49f493c1f684031ee5493e7a783f71eb118fe2d5863e9d3f048408e8e9e9dff046408e8e8a9dd7147428984749d8f025c08a932c9d8b092c72a4ead84ae095472e4eab8c224ae2750c21105113a3622783d690bf12540fa485d836e06e499d485b891e180a1e0c51d0a2617ac23a408d8d1e1342017d49906aa0a3428e850b005e3a9c1e084651ec2216c73b804929163bec42e808d10be3e5455bc41704963e9a42fc11f087e2ada42ecf7b10ba3ad442f8f95087e0f9c658485f836604ac6398ab516c202cc658485d9ef6045442e885f18e70fa47ce485f826a2ad242ec0eb26f5216e017865a8f07095c7d3465b84a63ce21e0c05700963bec1248e76805f52641aa828d0a3a142c017865b0f060a041e0804b08ca216c046885d1dd6217c7aa9493023e2ada42fc41704963d7242ec281293d216e28c850b0096011c267851d08ca01243c1828110ba110c65e885f1d8e216c762485f83662d8c1a8885e90bb012c42e43c186aa0a34a4c802f0cb61e0c1e084431dfd0f0632d802f29320d5414687830782399c73782811dfe216e28e850b07660fa42328cb087835264017865b06aa0a343c1885b0a3a142c63983b3088611941e04c739dd63984208824b1ce50f061f29499005e196c1aa828d0f06216c140846f1c9a04541e08c7290b70a041aa828d0a3a142c42d4c7383662d8c1a88eeb1cc2081c02a8e4f079632f442fc15705f2320242dc4631cda110466047838a3a142c725804b0092011c232948b1d1e092c751878310b6524c7468e990a16146475084cf097632f242dc5eb082e466475647839d1a3a3c74c850b06a2146475582ff09aa1e0a32dc65b10af094c74b465b805e526432d885710b6217c12b846f1d65217e12b885f1eba015c4a1c2491ded217e08e83ed0781216e12b8f7690af147428584630cb60a041aa828d1982110412b8f908cb7092432d483990723dbc2048f7290730fcc1fb8f8c8cb7196c3fec253047a3c1a32dc253005e04740db81b910d23b9c93992f707ca3ac479283c18886493a017c3c104a63a5c79e850b0a3a5264289851910720d541a58c73055a0f04124825704a6217c23282b1005e006c00e828d023a196c3fe84431e9d1ff61408103156d196e32d8f5d0b824d3422183ed10b61ff41de465b8bca0e9c140860b0bde3b9c79285cd0b824d3422185b510ae250c32d877290bf015c77343c1a9320f0442f83b31dff3bac777c2471cb9217e1e08e4b293231cc77f860b05264cdc73043c1a932012c77f83c110bb3bac1238f2487830d5463994990092522c285851d00961194023860b052600bc14685130a320f04747934d10ae217c32485e51ddd0f0612383c108863a5a3c1c4bf05da320a1e0c5c10c1606cc5b1862710b621743fe87830782083c0ab8ebe9dff3bfc1238f3ca66f4d3442b885f266e399a77fce7b00923bfa775ceeb00ae012c72a4eeb9cc201247754c73a93a31cca529490a94f1544a3154919caa524412b822d0bde3bdaa52cc73293a5244124824b045a17bc73954a38a3a144c23f4c73a93a31cc747824b04663a8ca508e92a91b06e40da948c98e7142c28e9499009611941aa828d293a522c0258c73293e3baa639c04b049608cc63984431eba52847854c7398e60afc0458ab6a94317bc116549d8a1614740dc81b724e61194a4c804906aa0a34a4e8e4b047a3a4c11685ef04ae3a8aa4ec281293a527e2218cc0a93b398411e8f0b045a17bc12b8f5ca9330d54146949706aa0a34a4581b703725262a45d49d29163a9aa4ec27d05023beaa4dc1b9036a124c087549992aa5262a4bc1b70372525aa4cc9530059525e10c81ff0b3e00b2a4ac377073d524ea498441087a3a62a49ce9f08863d52a48d4910466092472c54919dca08f472a548fa91e092c11f8ee4a91f3bdc1198f18a91b04ac087548b84fe3a3a418c54110611df63be8322a91302ec0e04b1789d2) (ReplayFast.packedGroup 6 0xd54146824911063bea5bbce8d16ee01c432d8e7696ef31cc5bb8f1c98e73c746398e8d06aa144c1a5851900da01bc75a82ab09be0a5c6814e9983563b3a639cc731ef52abe55780bb15b93a4e028845125913a3e1aa81b303720384072804f05153a3601a8f95005e196c73b8e7b8262342e0228092806b3a3473d8ea7006a12041aa828b025e342a746ce77006a092477d4e8b8516342e28e81b30a1606e407280df00a2117201ace7b1d4e120428e81b70a1606e40278e8d1e3a3a3c68592731ec211749648f7b02223a2c0928e77006a4c32685c4810a3a144c23b806d1cee3a346854e8f9ef60fbc7ce4e8d890214742898e8d00ea11da746c4810a3a144c23b8e7b1d4e06e402784810a1614740db927308ba049c9644e7b814a3a3475a8e8f1cf62dde5bb8e769d1f3c7403a803a9cf73a3475a80a51cf50eee0db81b907753a360758e8b89024dea743c55303a539ee036802e9cab4e2c77d4e4f8a6a0dbc38f4e4da4060e7a725c1b3036a07d2687c23d04ae3c62685cf1d16ef090479c49e9807627a4726807300ca144c28c84df01fe2cd24f4c9e91ccd213e427815c93d339bc075851d0a2611dc01d93371cb201dc289851909be392c1aa89e905260a7473d8b77007617cc308865900ee394c02d802506a214649f883031a160f7440292eb267a393c6878e73049639542e991f725721b343374d0f8c220d2c1a885c726e64ae435e831e9a170f941fa8d0e93d300ec99b8e5900ee144c28c84df1c96025c032805b13d2089c68580f70f36200c1f183dd0bbe0f94687c88b1ce5342e725835516ef0a3473b828119a127a601d80770a26146426f8065159a27a473983f5092e340a4f4c1b30a26146401d807709be2ddc0328acd1c960d5424b849325ee342c14480bb18e904ae36084dc80cb019409581150232392a095c065007604ac7258e8b00ea3a4c1208e968257019408e812b1c99160e2f483e2825700ec03a811d292e019601d807100da160c08a8eb104763aba01dc02f007601944a1812a90bf27a442f83eb08023dca4f4cf4f1eba0fd47ac485f90be3dda4f2c59f0b4200b24a1c5d10096104c746412b9286279401d89e9009204ac12a824b1dcd27a6095803b036e06e401682550a26142c28c81ab0352133c75f84df1e4a3cc425d8a2a825700ec4f4841d025527a64a189e583fe0804a47412b92863d740958ea3007601942378eb3022a142c28c813503563e642678ecb09762cb242fc3e91f3104ae095835506960ac442f412b9286019401d802f06aa06dc1a881b90256279401680930b3e16b424786370c760a2410d8fb10e4606ac17e49e58076250c0248ef7048e3cd242fc06500761474289885e9287019401d802f0a3a0d54289834b0b8e105c30185eb0bde0ab442fd48d08fd20e6434847680cb0194775886926f51e4e0cc86c9063d10760db81b9075a012c01643c18ea21cba032c0651dd6523c017835500ca0a2401d85c7078249ec95384150c05019628e851308ee019401d841d0b073a4c11d8e96883b06e40db81ff009200b408f83bd825223521ddc1ff009200b2032cf1104763cb201dc065007639b47b7841d1d3e1474289847508ee0eec98688691e210eee032803b107239b201dc02f1d5a01941dd851d06aa06dc28981b9007610d41de8e9f083a11d423b927b051249cc92788690b0610fc7a7930d1e15160e74e930d1d2510760db81b91d1e49cc42f43bd807610d47568065077600bc28e8355036e144c0dc8e4b087e39849398289083900ee0178ead00ca0eec2e3851d036e144c28581b90b06392c73387931caa49cc22f8e6100760f9c77586110c6e11dc74387231cfe170c1de87f525524af44348e588f273bbc2c1c065047a094c28e851308ea11dc4348f06883b49ec23a43bb8a3a06dc0d9850b03723a8c7398f911eee00c474f83f3074e01842c1894304fa3bdc0ff927308be10747ae8ba513ca27a4054802d00a63b2c3c992490eee053c1dd49439d4639cc7c88f771d3e160c03083f3006214740db81b30a1606e41248ef703fe49cc22f841d1eba2e9465889e9005a014c1088ecb1a9a055c04192b10775160e0db81b9087e160c7ae485b8d0219ba35bc55327a102360cc81ac80cb3ab40468e731d4601940db81b90b063eac7bb85e51ce604740188f5d07da01843c84583a4e6250a046c065005e0d542e3808d0512216c7258d0f1cce39ec2f281b9036e49cc730803b06aa0d2c301860107ca3b1c7378e4d293a0ab498d83030b06522c74145838c021b9430183e50d6e39fc8fb8e5d0b06393a687ce7b037206dc9398355069617bc2f6885d1cb20ab402982991c9e3984289850b0a3239bc26e84cf0976343a42dc85b00ca528a42dc1b9036e0d54046828924e6493c42d485f806200d474c485b837206dc1aa808d051249cc01785c700ca06cc1a58351036a04b408782ad0bde4bdc24a860124d207d437283a30dfa0c7c0d28253269a3c947948ebf1e8a018425d877c811b00bc2e3806506aa0d2c42d885f091e023477f949b055a2c4e2f78602811b0194017808d10b6217c24785c706aa0d2ca4c82ad056217bc2ff8b13025a493c90e8afe9627144c1a5851907461bf4096924f09ba2c4aa4cc06510be526ca5153a9959e2c1c996c2b91575217e42f885b265a527a42fc02f0c7a)))) (q (q (ReplayFast.packedGroup 6 0x3a4a996c48f25394c7624787aca62f193489b530f84d2186a986c3c326dd4c1628a845ca5e705cc26952bf8a6a516295ec3c309a54ac62da86bd044a0c72953c34f051d1af635e86c70b6911ee2ad847a90eb1c3443a4b13882e2c4a939c3632901487629194209e5317547944f0b88523c2a2eec5dd26d547ee160932c9b070e4c6c1516d895a510a58fc4a528811c3e0348b1e8cc31c3c33044a38756128a3e6c1fd0f991e260fe878885a707f4169426383f6098a213c3a9084d1dee0fd877a9eef0dac7bb4f3d8aa63cf2798c5571e613bbe2ab8eee9d670dbc75946bf8ac21afa758c5391d61443e020916c8ffb17c43fe4fed8a5a50427dbc403261d3ed603483229e33158c78c4e598baa39627d8c05727153eae2a4872e9f4f105499a4f9d8e2206cc399862f0c52147c25585b49f2b0e1490088950aa63cf40e886ad02fe13827bdd13328a53dde29994889edf14cc1cf921329113d8691d845905113d762be849c9eb305dc0e44f4f8aa6221c900889503a63d1614e94309e7b0e1439c4f3986de14d43d99205037e4f7c42448858ce21be4424831f110e05fc4424f3582e61a7417e4f318852124423d4f2987a6151ca334f1d8aa6480444a81d106161ce2749c5331d253c661ca810d03b53c562a7856c9e231a5c2684f0ba3f6117a783c2d71d7d3bfea198efb8ede494a77bc1a126b93bbe29c84910afd213e04b8037109d3bae2148545243218d492084630522175402b92710d3a086a60cc37f18313b9e2b68ee5a47a1ce2770c56507321d2a76bc5030a1a3b3e34b93f89d974a542b74ec783220e4418d4ec58d221cb275fc2ad0562026c9ec4ebda7860bea75ac363277d3ace29a81c08d7f194435f87469d6310a424884629d5f0704756c7bb11261c7a753c6c10e053a8e03a92d4898f015426394049d3f14a42b74e9d8c6a1cc274cc64b0b693a5e3c781d29d2702cc0e04e8d8d7e4cba22bc399221d112e22584570a3d39de09392f29cb301549bc4e558a7e10a48814d0f80e217d499c4837836e06e441b4d038b9e4c12639c48f0d492dde347872e95e72bcc7b98f6f07f63d3a579caf31eb20fbc7aa4af387d20f9c7c64ab7835213824f4c025257d279624786368a3b14742898659021611da42bc63701b618e241bc1ff009e00b23fec61125811e0e36a84e68cb7495438f4467889e48ea22ac02f0073119c22a803913d239cc0d38ec488cf115412b949088ab00e428e85130a16171c22a81a7007627a423385ed0ffa01d432d861126e6222c37e86fb0e5e18dc24784768cb711540d3803913d2196c1298f3c8cb700e422a81a713d21ff43c887830cb51e461298f288f070f9497b465b8bca00e422a81a713d2215c018803b00b601943c8446788ce00e422a81a713d200ec03b87fc88cf119c22a81a7007227a42f787fc88cf171c22a81a70076005410d8025007227a40ff835506960d4428c831f263a1ff403a822b056218442da86850cdd069e02781a688ab00e4a4f9316883b343c7398e59048639720d3c5d3050e086201cc1a9035600e40d385130a321074233841509be11540dc81b700e20804523802c88ab144c28c84df0476146428584cf036e06e475e8f1508aa3c2a233c1a7083a144c28c865b25ea137c11d85c7048e3b9410c828700ca2cd220ec467083a4bd4038812f00751076783841d0cb704bc042803a88cf3cc475f81b70a26142c28c81b9082a133c79284df08ab12ec5158a27011200b220eced700ce07e47988ebf0a261464049806d1d62137c79485e9083a250c22c8f2d1d2e0fbc9b1441d9e623afc2858519099e3c9425d83e91bc500e601c81a7802a011401d4039834e3cd401c823b1e31069e01c8255047e3c1a01cc20100e2107401d812f007201fe20c8092807311549644035836e06e44f24033836e06e42d685af005900be01a8f95006600bc77d865b156e39da017c039002a013c0174039834e47dc01983e500fe3e9c01a8f951f3a3dec20b8e7700c2069c76780391ec212ec23385cd1e7216f49aa8fb68b7b1bb43be44678dca1bec3be82a0834f01fc7d38033006a3e547ce84171cee0f9401c8f611f6a4c3c3fd926d09723ce437984f480ff07fc01c8f61006606dc289850b0a3206e412b8e771f3a01fc7da84cd0972119c04481a7005a521451544678066095c73b8f9d00fe00e47b08f7b0bbe16f40ff83e5036e0d440dc8ecf007e119c3fa92a926b63b84037802d0b3e0bf410d407f80663e7401c8f610b7a0f9479c86f523ee4e9c7674039806a3e5401984131cee10443c140339d1a340c0198eb500da3a72019cd031d1a00cc770806f1d3900ce5bb8f611d1a005401a8f9518e600e473b803300623bec75385d9106d00e66398b771ec23a3400a80351f2a0d5403f81311d4e0a3401c8e5480ff31cc5798d0316ee3d8401a8f95022201fc7498e771d4e00dc74c4c73806a3e546398e771d4604d4579ce9f02fe3c74289834b06a2146426f8f3906360c1c5794ea39d1a31cc73b8f7b074e3a7c78e81f916ee3d8402d80351f2a04447498ea7012e06ac79c8ecf060e3fb274fcd031d1a01c474ecf7b1cee0fdc7ce4d0396ee3d84746805b006a3e546398e7700da01c403781351d6a3c747bd8ee11d2606ac0fc85e91d4e4d8c7674c7384ae3e9c5bb8f611d1a005401a8f9523a6) (q (ReplayFast.packedGroup 6 0x8ec7fc4bbf8c8650c2115c2c90a3a08ac1c6949884570b24115949887170dbc905422b8a3a0e1c5df838b045650d4a4085ef0742422a934c4ab0d761a14a5b4df18dfe1d925dfc51d0716530c5df4bff8352138a5dfcbbf057e348a5dfce3d0a3a0e2c1c38d8f06e20e840f5955d057e2ffc5bc8bbf1d0d147628e8c3d8592371a15ac657056930661c285532a0e50c2531d03304963fd228ed4b92aea298c111851d074608043b287131757296caa24a63a97255d428e83a304ca1d94442c65710c217d4a54451daaea0e8c3ac81e52972080471e81eb0a3a088c11288850e2e16b4aa2488585aa53d45d5831f034a0bf434285b5125623fc53183850aa622125d5c2d50d5a554449588ff2aca298a28ed57503d60e8c3ac81e52972099471e9269056217cc28e931a90bf146428984de8a3b0444132958d002a009432789e90e2a0b6434294af0a32019428e92c9296e114424786ad0dfa217c5d58df1187a3064aa75269a97255d4132949b2a8249a25dfd201177d49a6a4d85ef0b32169c43480750402041c9ab82d702c2537cabb85170a22146c34b814908ea49c40d492692b0a02046f755418b461664aa0554787d6407aa5cd5750746551c9188e3d2972562aac6c015003e084c14582890c660382ac5c6570ec954e61c29538a9730e8ca5c875903d6562c71f54b985aa0c74a5c9588ab1748c4321958b177e2254a188c5cab172e2c5aa837d2a7153f61b794fcab130b5418d5547aaea0994aa35553814a554a757c36f0a6a3aba390c8930e413ae674481191d71561ea609374ab0b397c12a8e74ab0755ac3005581885211faabfc51b08fd52e616a86f929712efe29a836f0f62221c9058eb3177e1c7c0a580a505fa18741a7828caafb2224300957b8bda1d3aabcd2a325ae0a32abbc30105fa0844a585575857e347aab9c7fd09c555c635886b6aadf156c23a556d869e0a22a94d529200954562ad9514aad7084c2e482faaaa30b54aa8556986b6146c051422d8bea01d4116508ba9863f64845825920e5559e32184788227044c8255565870a553e2a9954eaac7180444485ed0e915576aae8d1eaac317b436d555daaba45441978e3aa8270dbc90587bb2825557e0368093002e043a74cc5610d7e3a643a6555d8442363aaadc59d0c01556613494b2aaaf052c0d65555a2a240141269112aaa71e2c7595551a9ea1af2aa7c7392a9b3ce444c554b8be24c1c36d53cb86de4f2aaa4c0450511551e08682aa8e7b1ab439e55458222442ca6f81b908aa0194016861d01b63a3aaa1c07325455506108828b10ae0a22a9cc265055648c407586432a723a1aa9fc071270154f615882ab0be654ee038931aa5ab01c496a5539a3fe50c2a8dc3972a3554de25e871caa6b12e48bd5533872a4832a98c34f05f150462a19410aa5f14c4220871eaa5b151c3d6552b90ee137a114d43d045201dc27155299fea08e481952b185aa53d488587152561500629f940083b715941cc81daaa4f0d8c38e55258daa1d3aa91c6ad1e7954860bf84e2a5630b54885838f0e2e4ac2a8fc69702e60c02953d2a705f1044e0899012aa3b1d44929551b8ca61934a5755198852119498e91e4aa2f09b4a595515a956137aa89c42f0c96186aa88d2112511210e43094a90bea0ab20edc84303b65082a87c69d257954361b08e92aa1753fc0fa5509a6d6227a783c347069e3c1aa83d1ff03a13fee79e8ffb03a154168f295038a0a145423244578352115c0fa5501840a52c2a79c37929e5499ea1892671d0d53fe0c98f18a9fb48143d9853524573acc915871ea80f140ca0354fb868e0be29e5d2050f6614d479c8eb30e3e0d3c9e554f982d652b2a7bc71704d20d6aa7ac2130d2a0beaa48c553292153ce443889329e33c749b554ef80da024aa5ec6c32979530ea618d1ea95b0374a5654ed83560c02a75c68505f953a610986950601539e33893e6a9830424a6054e58ce24b8e25292e2a9c714d438f54e18702074a9abc10b26ad537e0db82d72419537629a836f29ae06faa6dc5fd0d2a1c12a6cc21102de0c020bac17528c94fcea1a93f2a9af48b442454d5866e0cac6c854d384224b2aa68c3c328f1533e35082fc82cb05940ba802ca99b064478c54678a7e519aa65c3011f62134aa64c17f0359531e1ba837717fd53161a782f30511530e0788c5ca983041401648438462210c03a8456a97f0b0468f41dba70a210c03b81daa97b15843a554bb869e0d549be54b9834a0bf2a5bc2d90cdd52d617d82fd00a6086252bca5714b616d25dfc6710d2e1c74424852d177d2ee6298853517710f8636083e0a96710bc30d54b185ae00b24d3c32b134d52be906922105b216d2982c53f07864c142664ead86da14d475692bea95b151c0e453df8da64f7aa55c51508e952a6156949b056152961cb87130da61b349bed22126fa0d6aa51c2cb069e0c3c10f82b4a93f0ddc1b98c1ca93701d498d5499857e33eaa4bc2d906b5524607881d2a91f16742cc86dea91b4a9c17f548b86b6488413485b4a91301441ed46698cd216d2a40c0710451519e1e1845ca8870b1c66b54218aca0e643a7541182f207229fcc6530b694f7e36685b4a61b14fc98653d9894e13329e8c269226d4e2e2478460a6f30dcc90a536b8f1a0e7a9b1c849266f052c33884d2a66b0ddc0e9532f8f66) (ReplayFast.packedGroup 6 0x59ee1048cd6acf30b34178567780a60a22b3ac55b1f2959ce0d98e54990f0d741af8c86ace30d8c38f566f887a3772b36c6bb09561372b35c543220559a635686f6accf05b4a5656658cfa4672b31d2330c2258baae5ce3d2b96335a3f6c2cd06e657bc3f6830eacc31a04397565f88de1eb2b2ec5d50d4d596e14486112cb3174c31b42f186ce0bc2b2bc5d527410bc617895a8acab00a4011810ea7bf18ac31893deaca71b0497e56518c3a0a42333c6670d45593e2b085b527be19443a7564d8daa4bf2b25c38d2c931d641d15647a9fa1faa336c66d095a0b7ab22c3252bdd58a631a95eb2431584eaf5872c9b230e24b094d379b223514b148d369b235914b148d90ac8b37241948d76ac870b7418e550986f25422b20d6350e7558feb1e811f02423f2a842d085023240b2b1ed059023a40b2b1dc02700320382b16d201112a499a0c4c35d2c5906160c48009030952f63479218a417482c424814b297958e63d995a8ac6f56a49168feca6eb06449ba563586de226444f936b85464daab19c46f26e92dde2a08b7685e3055c1785631808a0382b17c5990cb158b61bc962b86660e7a968c6b125a158a6192832d1ac936461998d90ac4f01340be472b8a8a1caa9fbc04d008a06b2968c37f06520b340d885531e7a1adc968889b01d6096c3ee93f70555589633186da8e5718bc346872aaa4b0e4ca92480d8a8a1cc439786290c5e2032afac66328e21b6aa5ec671240d0bbe1c994bc84f309e417742a386de57d2138c2a304e1588e3ac9252ac43190c3568736a457079491556178ba6585ab0fc2230555587616d835aa45748ac71e561b84ca487c145804f258f173410d522f8d064b1a915d5a32c3655d4915838704ca58743898759245d503e32b940ea45f08ac6b18bd11c760da419a92170cf2223444887d90f163acc0528065245d5876aba922b070e2f4462e96131c7d586e9159619870e0e8ab0bc0490435585690088951ff60d3c933561384ca53f444c87bf24cd5846364960f8332138ab06c04f0435582e30085c909a558262e68290ac0f1eec4499216ac0b06642ad92fcac07172435456018bde526aae3c6930e1156a61b3852f02ae06fa915d22b022207d4aba95a92b8d57f63f595ef86e60e7a915d22b1c7956c61c495fca4cf0e14933522baaea57bc0f28bd12b460da41c4922b2b6257f613295fcabff221c41655fd910a195c918522b86de14d43d88887245557ee7ca87b0abf314d49e29402ab5309941ca95a88dc717b437155f78f6606fa9c9c057272557d63d99205241657ce1758848abe31724351523987120e8a178d23905e157be1158d62abdb1a4c2da47218a6a0dbc3908eb2abd70a34145804f219d57a6014801b01c1579e1258249201d57961d883ad099938b6027804d05f1362e6c58e310d6238b2ac8d5910fd14fe632693f89e0f56bc78355e38c2611faaf0d5950e65577e0e19396abbb1d5492955db8056007406f4f1d86fe3c743d855d98aa60e140e855d78d3a150439955d5870a3c72ae9c1ab2b9d3a1e1c28e86aba314fc232851509a9573ead9804905f1443e1f2910eab9b090c80255cb8c4a382a2b2c565021a195cac055c98b9a1724180552b8ab654aaae3c2c9058a329aae2c64301d60aba2d5c5ab0b461b7aae1c4a52b830f0c92b55bf8bea1b7aa84d5090e7556f6135942cab77080c10082acab7310bc88155b78aba1d3aadad41102f24e5a9e7d431070a154c9e755b385f2566410c55b19b1e38fcad58c5ca6231c5c98855af8c9e19542da55ad894a14fc1e184ccab5722545df870d06fa06c490088951d0e0c3407587df04b60ac2ad4c10d1e32568403b82aa861b0dfc2a98f3d061a0742ad3c1e518b9525e38a9496ab4b01340278300845708acad1c2c519ad568615882ab0be64c6a1e0c691078109c604f827082eb151c0ba559f8f665162acec6630c121a82acdc4ad0a3d565e34b85432b2d4e5eacc939705f13fee2a98385240222547fd54278726509aaccc2f90bae0bf2acbc179240d565617d85d32969564e07886b6ab23225479e46c38d860c7a96fd2d7002a4b7aac7d2091091563629f845cab171b5488255838bea1b6aabdc7a102b955de16a8d82a9af535c95f47218f761c82ab2c503099d557628b8509099d556e3d8838324025242aa8c5652421553e2f5957aa987484c1cf54998c96530aa0cd2d7002a4b2a9f2c48108314f060368071055506560ca941884570b241158dc697570d3c17a828a90bb4f041d1441d87b618640288288845708acaba826507120e8c9f2875f0e22537c088885d22161154032861d1d1e0a2c0ff8213083a088c5d5441daa9e107242ec22b2aea09941c483a327ca07ac0f287550ebe1c44a6f811110ba526410282d92aa217cc98d801f004a5634755921f0516038417a9218aaa309941c492d32952169c9ab53e584224f94a6c549998ba54e471f485da9be0994088835b08aa019430e8e8f0516036c0ff821310ba1074a4c9250883b48c4444841c90bb553c038885d2635553e22a861d0a1606e41329231055611bc0369477005955162f98658aa831d541d155078ac21d343a5864b27bd530e3289474a9731a6c318872ca95f53dc32c54998bde560aa40c5ed2ab61b6a28ec36f1d2508ae164851d04560e246e352c984a6095c11e914ca117))) (q (ReplayFast.packedGroup 6 0x5dce24484871bb95dae6f28b2d0912149c711976b1b0d5dc62e586fb2edf06ac2694d0bae46342abb6c2ed035642cabb5c37f2ed3153c77257678a7e1332bb2d127049a45eabb0d1932ec244eabb1c6fd0b9a464c123913aaec30934818575f81aa0a42baec3b509d246d2898d13107d2449abadc537240d5d6629a8569248a2122942d4830c6e1c5c9425757a6260742374c3631e2a3b9c41e8847240a1e34a9386e9073d5d5616a91409e0f0b6478357538d221ccab48c7512d215d463af8b768e930e5c3a4574f8ca2158423a574d8a522a3289bc629226d5d2e31786990e655d261ae962aae8f0d9c0df54a180ea52829aec22d26b956f61c18ee6aa1f05cca8754418a86510296cc6f925b14c5e13693169773149c5dc55bb820e56f2a8bc64f2a2d4f261aa93c908a93e762a48f9c9d7f56ec75f545f8aa6517a9a4c3a52691196e293865a99d30dfc67454c386c2530a7a7c3751e9d4fbe2a793ef0ad95d16b7a949320320ff4817574385f644cc17c5741972251cc5f0573f86da1c72b9ec5270a52242a502c5250a462812b9dc36b03815ce6a79883293e35cd44f8573784220be202cc21100b15cd62748a2aa987530c0e0478182c21e02b99c14303595bfe2e596fea117422c8a2823d200d422e129908aae63153c2a88c5aae5f144423b572d8baa0f6ab4fc0f12d3d5cae2a7855115595ca69168832a3fb1ecc79c8eb3069e47f243fc37710fd5c9e14e8e86a9c303c4a704fc78232045408d8fc6ae4b156c26f4fbd8242047c7de569d8a1a5a72b91c01f002a037a92ed25d0add5c862a887b10f66480441e971f83a6046c2b7571b80a20f5a81fd71b1fae047481f548988b65222b8ec31909b909be137861aad7f5afc1ea56f7adea4064b7b902eae37045408c8fc8ae33145428384d0ae2f0dac0df5715ad622272772cee50add4fbe9f7883aae27153ca0a57119b4e13a46dd537587224dd29aec31926ba50f2b87c34705f54d169a2847eae1b08cc1248ffcadf707fcb7d54d38516534c14648a98a921cca15bc8a9056e22aab85c37910e94e0603a9380ae13144428d8474ae0f0d3c16a94a882cf006416b81672b654f0e0708211278638b27b7c36b1edd5c1602884d2ab0b561412982571e6d5c0e1d885b10b4e1b6c26e57018f1e3a1ab7fc05107b12eae10894d917560be2b7ec36103815bd6b7a91b107da471ab7dc20305155be6b7a90192def0fac81056f587f210148d056f38a4a148c6d44d098a4a148c6844be597ca0b24b6956f18a4e148c51d56ef953e518c57f4781895a1e02484c8f309de24229c0d43527024412b76c5250a462c72ac4c1992b1152aea5584e6add748ec1e992870baa0c02b74d6e904a6095481756e9a01a095c8c756e78b92173417d56e58a4e148c6dc4bb58a5214942918bb4ad7f015cb5f56e38d622e22b70cc5909d631327e0cfc1023e402ab56c5250a46282271cce3909d6386a964d4750e65400628196ac9dcf153c7734ff7a592400411f82551fed400696490010476403a31fc59d0c7d5b76b6e96df9ffe08cc7f756dd849208f488656db83661da437085490a3d5b661a382feadaf15443c781ce819f033c01656d58ba64e8a3c0c2d70f0151862a89461039d2ef629385290a4a2ef2b69ca9505862f929f9c07527e55b462938525164d5b3e00b8015021d5b3629385290a462f12a49d1bf23ae0fe481453f38ac24fcc9c083930e9d00bea49802ead4b17441e954898ba252229eed6a527b901660b78058a4ab154492a56cb86c20d7c1b18b6aa4bb49740e856c98aa251840e856c7954202ec54056c5809253bab61cc8f15d651b45c256c182de0584a6056bf80a20154a464ebd869e0bfa6e0c2130b923af26d9cdc109d636cab5ec16102de4d5ab5cc2d72d715aee2e98300ad7305840a456b78326137ab5ac07300ea5622b59c5272a4d37862448de0a9634884a58835aad631f9c2b74b17962e2cbc2778b10ad5f15442b756ad8a0e11d2b55c07300da06b2b54ceb506c64852b53c55106ee3a5a6cecd9d1b6e13a46d156a5866e0cac6104be597ca0b1454e56a386562fd2b50ce4d03a55a7e1c094a6a7bb30cc1978c169c07248448888331271367627784eb1b390dee1bd93dc9897149c29285231c05311662284eb1895518e2a8837728c55a7628a847ead3741bc08c900ca99f0bf43319599299d5a663f384faad2f16c42d386dea4cf22549008265071e499ab4ac021002a05f2af6c6832bd95a4e21480d5092649d2b48c6bf1019318e1bc837718c559462499262a5b722242f592daa9c70dbc3d992051d66538c052965085e319ec178568f8fba0c3ab46cc3d166d5a2e61e81ef166d5a260b681c8acab0e341d14b1f8a862c7a4f4d65513d216d2abac49d08f10c562a184ce828b0c540a24113822641ca61ecc3d24a655d2ab1c5cd2ac519a690886690a3d5a1e19883351b9127a64f4802b021d5a16318868d0e5905160a296838cd60b7ab40c1af03622d52b3fc5410999569e2e786a8ab471a5c8a04c3d9c7e08ac61e8d62a45706940e44c3da45630f2a48c17f0d5a03ac32193609eb3150c06b8f58a5a30d9c968522ba45607ac5e8522bab4648ac74e8e0b06ce3a4c3d89201292209941c4962d2b4d524668f8383292148ae0f5922aa9235244ad3567d87065242b0ac38f2c29) (q (ReplayFast.packedGroup 6 0xd5c09845c18b9a144428485171cca17046b78e8110a218042f684cd1ce2137474284b90dce385a428cde310a23a126f1ce811cca17343cc87170e2a1444284851703fe1ab42668e7109ba12e46f18a2b0bf616d26b7ce650b9a1e6438a871123ee3944aae8e710d421b949d3486d8e2e1c4431b47998f320f9443691e5247d21c628d850908be069c22e486d90e221b40298173258d21c643683e50c0e1e644389393247d21c628485171e2121b643687991cea3de41fb926e90db1e6443683f9267121b66b78e6a826304c414647998f3201b428880250e2e146c38a81ff10da21c47bc85cd1f1e16d2438c79900e23c3c12191d290db1e64038886d07ea474c1218f1690db1e64036851100e2146c43688711f1f17ac23f48719e3608ec79b486d8f32009438b871503fe46142da85cd1ebe0fa47cd479980920f94049813507ca0124049851b0a12145c3b98fb1272648ec8f280d51d9e118c303861d0f3221b47b883f51f2521b620383ef1ef11e667ba8f9b07e23e7a3b9c7730f323dd41f38f8e8f330fec1f48f708ee73d4c7ab83ef1eb502f643688710ee61e6400680bca37346e41465339881a3dd2980c49713ed35be1fa8e709a7b34c46b78d3d0652368a744c57d1f1d214637e8e8880bf0fe402f8850a4df3e6c1fc8e70a47f48fc7388f7507da3d6a91fd23f1cca0fdc7a9523f87d2100c73551d39e660fd479546eb8dd61bd47a351bd99b2349415c8dcea33b3cac0358f08a30b1c5c38a81ff075a17642da4f9f9f3e250c7c750eda3ca126430c507380e2012404950398baa5d6a81acb3f0c4a2c8a804cabb05862c1a7facf15252a57ba374c3790a4e1ba27a4c7132a3521be2a885271d2d00c60188606905314eca0f48098fd61fbc401c7b3240a1f9c3fcc84510911f8e19695ee8f2b10a49374627a712162427a83b98cfe21bc414405d80ba0ee4813458f80aa012c0d6458787ca00c6105803087bb555412082351fe9010602091c5234a0fec8e643b9a34a100c8e6405d80ba40c41f691b480bb0fa41fb901c808301048da83e723b901061f791308007082c2f6800307ca180a001c6fd0082000c809820b082a00c62f6860280071bf41dc90ed00ba000c825803107ba047404143dd8dfa0ee4876918500ba4c02001c6fd077243b48c2805d0b0e163c83983dd10062014404879b25d61e540418003000a03dc0c3823d05260c0ca1e91508b1f1bf40208f491e9617b411e915100ea4ce412491208b0f1bf402091d3024246321dcc6fd063208f48a840418df61bf48ce91930dca45ec81c90090082404c91f8fb68083402437d86fd233a45ec2e19193207246f48c68041209610fc1dc87f90fc6047c81a40418dfa402437d917b232601142c3919b233a069c890804126061fec3d2858f0466454418c81ab21da4d2c859458fa33a069cbb691208b0f1bf48de918d20121bec8ce917b0b86464c81c86e5087a0ee43fc87fb10b221cca7686270b1e19fc1708587258e44822c3c6fd0df6464c81c919d22f6170c80491bd231a10f41dc87f910b253b431385870fea4aa41199151063243b43879184a9db09cc13f93a5224146f610585ed082e180a898d1af07d24712893d1f1097e432a38dc4e923b90c9e88f91150972446a105c3270bfa082c38d8da1065636043648dea8e371bf410582472261082e38d86fd0df6172c2fe91930416379481cd53523391c6e37e85cb2379082e2e6951f064e082c6a3871b0b9617f41058d4f20131bf48de471b865634e43648d5e84171bf437d85fd0b9a171c2e583270e5a402481c8da10662082cb328de484170cc48ce977109660cc48c9912729da1c6cb37912104164c0c3fd926d0d5a1b94bc084f10a9e5c54a0a54ed8662466a81cc6fd0df617342e594ed2071449e8bd82e9224d53b626994f529da06acbb254f589a606acbb054ed89a6100c0d5977aa37b464c8de917aa263172c2e69131227540e637e86fb0b8e172c193872d201240e46da8331232645ec37e91bd87d2461281cc67d2071448eb3d8d62a0130c9c2e585cd0bfa1bec6e891bd29da53d4710951f1ad20cc46fa9123201153d66fa84e91c7a38d43648d970656404404081f1167d404680384b9202153b68de86fb0bfa172c1938dd11bea5dbc71084e91c7a07c41648b3ea37b1bf41938dd123260cc41958d691b2e0b54a7a8dd10586336a193c3270df6171c37e85cd03de1cb459f885d058a336a8a1c5370999402680383e92011411e2a8856f247a3cf2193c1ef064e1bf4823976309d25de281cd1f1237a0fa48ea43278dfa1bec2fe85cd0b96411c81c832729da19f46a743278dfa1bec2fe85cd0b96411c81c94ed1a9e37ac8ce86c9064e360281cd7612eca12e481c9143049a4672823c5cb0b8e17342fe86fb0dfa411c0f7976aacdf1204ac683fb2cdd5d96bb2901caed75d84bb584d32ee2052ca8f81eb03e65a34293977d1a9e2eb41b481bf0f6620f4bbf856f0a9e5e066fb86c11bd55dfe240958d2ee55df6bbd912388060fdc8b8824d22455dee80e83e9204d5dae35681f32d1a385436486c12ed55de60f9968ca08f07bc82357718a2a141c26650478b8e17342fe86fb0dfa53b40f597711ab221745e08b2d198e342c10480b1208d5dde2aa93e2aeeb14342bf51e3a3b2478c25c91aaaee75dcc58a84831645) (ReplayFast.packedGroup 6 0x106a428c85106de1ecc90287f890a3120421fc899087d20e64528487124110fe1d783b125ce5884ab7443d887e10f4757481da45a393a25fc7b3240a0e2c25f88488f330eb41d885370f32133c3e5c671029653723ccc3ad0762450a3bec3af075a51dc22f861d0e43029475746eb897212eca6e4615875a3dac7b68575242117761d783ad076214fc266958d08be19c430e80a50e4117061d6840907ee467a27cc6110c2a0ac2233c4a52aca4f8a098c69d2ea904b626793f509a101fe123918880c31844b17863680bf38ec2fb8dee801301fc02f8f2f001209547c9400980be1704004405f801217647d88357025a0024030886d230a104c20886eb0012104403086e500be21b438887130eca21c2030c13108ce01844368009272620748fb91850bb2015c3cc84f924e116f636284dc89f30b842598259048639447358e5b0f9617d4742413180124e4c7d880570f32144428485170826250c098809323ca3b3c03793e31bd9119e00485d91f620d5c2338413128646e2233c009230a119c73588511ef1119e0048fb106ae119c41c861888cf01844368009272620748fb918505c21e64259846708223b3473a87cb1bc5119e00485d91f620d5c096c467237101864368009230a1e640968e5f00c23cdc2f685ef082221447a3919d23ca12cc3be412d90da00248c285db1f62015c3cc8413128604c404991e51e5601bc25993891db1018679580091cbe21b42ec83ad0f321c5c38a8061025a3d1c991877d100e12cc42a8619048a113c7848d6f2572177479f412d801246142fa823f1e11017e4368009272620748fb91850f3243b425984912476104c208812d162613e479d8f371cbe3cac030877d00be3d1a27cc4b30ace0b842de82591ca239ac73c87cb09f23a1440c85f110aa177473e45bd9cea3de403085bd1bc73ebc2fa82411e352c4e004886d092248ec2088413230a1bac2be88708dd73cdc72f86eb0bea091478448718dea3eca436c0091f6221b40048f332476104c2088e7104b23e6a436c35710731144227828c903b002440e80570bb249c202fc5f10bea3cfc784805f0bb92076004939306a645020c5c36f242a393a03fc481001217641d687170e2a062c03f8323847e095478443098cba0c8c962867e80ff01fc0048309082a12042ec83ad0e2e1c5479b823b03163c6a184c009230a4e4c3cc834d06a6479440e8f791e5617b42f78f83063a3c3c1848d80903b05cc25982e106a60bf434b86071e6e3b347cd823b1e3617d47d786ed0f9517062e091848ff7121c707407f80124614ac285eb09025c22004c07f090221c400481ff103a17347a987fb1efa10f4b8487170e2a17ac50c85b4903b00247bc883900fe1204b84807f0902207241cc23f1e1d1fee03f848110e204b23fac1a9029101fe004807f0fea18743fd886d1ef217347358417274a44a409888391efd21b600482531e55214679585ef04823c3a3fdc0090ff520e602486430a361444a77847e8feb00247be87f51ef21fee12a8f2a8feb174c43687f51cd608f4787848f25ed1fd65898f0f04763caa03fcf7100130024b84807f0012146c288847710d23c4c11d8f2e80ff1fd400488710e2e146c38a85110e2607fc3fd807f0b9a17ac2da801d110621b432c847710d2043441c8f1f04763cea41cc34d0e2610f45129539124101fe3fa8839087a10fc03f8fa9034e3a9203fc7fb0fea20e421f807e9073002443887990832377203fc0090a36144423b800910d220e4027823f04ae396c036812500fd20e611f8e94903b146c28888388feb1fd43fdc0092e111fd63fa88691e1a08ec79347f58012146cb9745c18bd65c220c5d2b92e1104b638b87112cb1002609695850b8204b43cc818b0bae47dc4288de30fea002412a8ec08feb1e6409685c1031647dc2eb88511c36378a004c799025a1704024818b23ee175c42890cf05c2378c40e87f525521fec3d2931900124d626f1c6e51ebe3b3425d81a91dbe4e242c093a68f971f2c2de418b8b8204b43cc818b1ebe3eb479b86f30b864e9c0d58ecc8317062c12a8f428317062c6f185c10f32177c377823f1e1a12e49c44de3831606a476a82431db113c625c800180021df20c5c5c10a2e1424266818b0dde04b438282550a22145c26e8e171e4d062e2ef87990632062c9ad84f0831717d4a9d83030a2e14442e0831909be1ab437784810f321c443898801100a4924975926d1bc601a470d84b9260600140c54e1b84aa3c9a6f1c31909e3095476c418b9c3613c470c818b0a4e411a2e0c5c104aa3cca6b7cf3b04b239e22e0cf9b025b170409682531e6504b66b785c1264620049248253025a3edc793412d8b8235bc0968de30b9a21441298f429c2f12e470b4de38b9a1c5c38a81ff0bf616d428885170d5a4cea6b7c12d0b8217343cc87170e2a07fc6b785fb0b6a00749638de304a63c9a6f1c2e10dca378c37d8e650632094c11e8f089ccb094c7a18f331db2170c25c86269bc7094c7a34d6f8b9a4d542e685c10c0217bc11e8f2090a31c5438891f72aba1a82096c12d0b9a44a43cc8357069a4bdc1568d05057e2c52096c12d10a117062e081350b82105cb6288508b8317342e0886d091e4bdc72d823b1cbd17066b785c11cf135be2e6851b0a22105c9d2912902625b1423f48518a221734894957e8263))))) (q (q (q (ReplayFast.packedGroup 6 0x180c8eb4565887610f42b283e5035206ac2d3859f0c0a0fec20083e90c064702302c3ad00820f942d3859f0f32467c1fa91a90c0a1bfc2c384d309c65cd4521479987ca169c2cf83ad07de101c30191a28acb10ec21e83ad0aca1e6440ec7cb202a0fbc80b47cb87f60fa480f4799a0521e641f390208f330eb480c4565887610f41d687990aca20f42e084fb0bbb0ffc1f991a08b83100c2e04565887a0dbc1d687b3240a17747598e4f014a187423080811182078c0f78921138215442b2880914951e6621d843d06de0eb404088cd03c607bc49589cf0aca1fac3d992051d66393c30e85dd014a118450945dd887a0eb45898de30b82469a2b2c2532929152e40e838a887710ec4c944bfae523dda21dc481087615942a5883d0f663acc05292051c9e18741c5814b075a212433884be8a9710f429a84fb0ade13bc2a6854f0a9628dc515812b147d15962b2843d07ca12722b2c43b075a159441e887114651596240843d0a6a13ec2b784ef0a9a15442a781e313ca24d225fd5d1146512de41e84fa88af07ec0fe87ce8877120421e899309d213ec41e87b3240a0e2c42484b708ae078c24992051c9e1ecc7598535035e1c2c50c8931087615443e84457890210f44c984e909f620f49028e4f0c3a1ecc75980a506de4efc41d84bf2c6e0f941d6849d28a6140c22b856529fa177495f88d48bbb0ebc4ac81e51222517cb25895c8acb265c2d685a7004a0ebc01581e5021e3ce423f83470cb217742b288db0eb20acc46445dd93021d6415989748acb0eb453389310eb203c483c4457887a0f9424e8481132613a427d883d240a393c42487b31d660e2c25f963703761c640fa856508ae22bc4b082c11311115e38c83e5093a07d422b8565875a3c642b281a90ed6017222bc61d075a0f9424e80a528a6140c338814b05fa1c642d38025075a0d1c16a925f236a0eb43b7876b22a645d42ee846f08ae090480c45dd875a1d3c2c38243236112feb1b8481087a0ed425f86eb107a13ec4288493142510f64fb85dd0f320ef4517963710da21421dec799077a10f43e58ded0dd628ca6f6c5790af647723e5c3bd087a1f2c3758a5314ba155c9084a5d9f1a15f47d04a539d123e923e5ca330f331e642ee89928a970eb41d892570f96152a095c3b1025521b61d6886c8bbb0ef421e89f70a6a294c52e8ded09f615bc375854d0aa237bc24785dc9bdf0ec449296b7145537b65298a5d13ee0eb441e87b3240a3acc72780a50c3a4e2a529c3bd14a620f46f1c7b3240a3acc2218e4e94a710f429a856f0a9a15446f148399072294a6f1c3b1148e5adc49849e58762279252ec43d0a6a378c1de83ad107a12fc525c87114110ef621e89f70c2a0ef424b848f1326286429a88d50a3a02cc3db87b3102220f422284ff0add283e05993b28a9714fcaf243bd877a10f430a89f7075a0ec48d7854b08321bf43bed2e71485152e21e83ad1eaa3d5c1de86150a6a06ec0d787190e161df42b7883b107a1ecc902838b1d66212472780a50c3a1184438854b2422156c5078a2b087612dc3ea477d876215342a8854f0efa2796494812b12791df61d7847703aa521452343bd887a18541b78535075e0eb43be89e5077a3acc3db87b30f76204441e88930ade393c27f854d0aa218742228de32b1a292c9df892514ba28aa525c3af126a292c52ec47703aa52121deca67014a10f41d689e50c2a1df44fb8535075e37bc52e80b3017637b442488910fce15bc2a6841b077a11da6f6c43d075a27946f686f322e537b633c843d0c2a1df427d8ded1079297621e83ad0c2a1df429a81bb0e32378c52e883d10e2152a6f7c3ad0e32167c1d785b1253a1a848d68677146537b69028e4f0c3a25548fe899693cb27dc6f6849713c937b621e86150efa27dc29a8eb30f6e1ecc408883d0ade13fc222848f1bc715bc2a68de293cb279446a4a1d8cee5d624f2c0a513ca02cc50e49e593ee1c642d6859f13c928764fb848f087a18543be8a1d0a0614d40dd8719075a152c6f188711079378e1d8856f0aa2283cb5b8920943b0ebc1d68465143a297652e814b28260e2c50487bb1126212433895e494bb0eb41d88a5d11221f9c27d84eb099e282252ec36f075a0ec442493bf0ce21354504461594ba15f42bc861494bb0eb48d78f571eaa35ba3bec9f7075a1df4436c49710d91df652e85350e32167c2d883ad119a21441159637105a1a8c517889109a61e2c0a5838a887b00bc4fb41cf86f20e7a017c481075a073c20d8091005e1df429c88512c6e1774517402f83761c642d6859f003a00ac31b80e1143210f44c98557005d264e2d685a70b3e16c452b4851919a08ac4c9402f875a12040178de3088246ec7b188509bc70eb48298e9b10a135be2bb88518af648420e7c481075a21440e7883d0f6648145898eb31c9e029430e84611431214624083ad0836153452381a9290920e6a429703034224f20e7c1cf148d10fe2758a4a839f14d42b68481075a10642d3859f076210fc0e7877d0a0613744288600839f20e41d881cf14122894275855d025628720e7c1cf16270dbc3d992052a5e3aca428c6c114e920e624083ad0bba21c40e7c7bf09020eb420d83af0762156cb92847702fe03ac0e7855b01220ec4b5b8838887f12041d68851146610fc438c7b3240a4d8c1c5486d8122) (q (ReplayFast.packedGroup 6 0x125c2b7833911c24cbc41e4743914a071408686430e86243a452c7991149239647289068cb7196c452c8a511cb010453648a5838a241a32dc65b0f330e34aa0465b838a0ef452d88f7021a120432185ad0b4e009400e802b0cb211b423788a50e2207944b0865b092e24f4472890f01c215442b7883b107a1ecc3cc946f11ce22bc01d9296914b04340e28643038e1d0e0f2865b877a296c2408961092e22920e3c9c114fd07160f581b3021a071423689212422150c1de8a5b1486190c2ba85ad0e8639e42cf863709020eb43b5896f13ae0d8c0e388cd23de271c8dd84bb147e153c32d41c7821a07142368a430aea16b42d386590e8606cc4909211038e167c31b921e92430ef452d810d038a11b452186430aea16b43a18e790b3e18dc2408357001224843b58fbb12de0a2c466496f93be5c2c53f49219cf2078447f89210ade25762a785511279248641d883d112a48147019431132629fa47fc00906ae0a2a473c3af12ba517c4884743891e27da0e2c1eb077a296c0958713036604342cf85b1075a1d0c23686572422290c2a181c50d4207a447391b5224e25ba473ca6709d628ca3a1c12b0e86290c3b7410d821a15d475289f690e30ebc1d6854701ba117a086c6430b5a169c0958659021a29d44989431113a1f141c283bd14b623fc2b1c3b103a205fc438410d875e158c0868476914b23dc2a788750ade0ce41c2883d114a239c9978920943323542438a189cb7151c72d4ecd890204ac75248db91b62352752c5a70b3e0eb430084189317262c4ff8fed13d904ae0958a469d37120474d48f98a52148c47c4e9b8ac200941d7802b255611d274ac8d5091227da744c3f9202d3a1640888409d034a541cf47838aba0ec40cc87829cd706d47354e7d87320aca03fc24b00fd24e649c88e69cf3149c2928a209273010449c48f78a52149447b4e75a9f60e8a738c009272939ae3899550862b05b418a4e658762297226ac17309a92096ad488250989396e069845e9ca3074498995a89c370b546f14e17a41252526f7c54701a6072218ac3ad07620c526f6c549026607226f1c69105f91b0e16a83930d8513561d683b10d3a150426a4d6f8ce259a2579c76d187929e6888823d1fe529762af96b694a7134c3518a4f875a0ec4525c541099d290e38881b30a92484251dd213037d271e0e290d092df23144b782c1138d110e8d7844320b128be16a8387063528961bc8ee693cb05fc4d3c6ad09c5214642889d7008207ac48348c9a40a3fb2428c851008223f442881e90592232247fc54d0a9e15444f248b383d2241a428c0412c22214447782c903d222ca428d61102560d8c020859f003a0eb41d888510a4e28ec4879441147e0cacaf787eb0fde48143f395271fda19c44ce816b2896077410c893d295a07a42a88a250b822392428c36300820ef41d683b111fe51044d38a2f2bde1fac9028fed03d2214251dc32b0a9e0d8c52149b38ed61c0a2e0c4870add119e2b389df08ce28ec2758a79149e04acb0889b30656292c485816b0b821dac85945c189d629e4527961113660cac1d684bb097a45e48bd86f90b81292e2758a79149e04ac53f854f2c2226cc1958361148757bc3f48895282a28de35685c088cf0eb42338a7914271a5c97949cf8d5a5c4a233c3ad149e2c7c0b9846703260664485817f127226cc1b0857124061f8a4c4d23d0ad114f60f3810e877b258424a8557131215fc29e853b0aea0ef453649c18082243a1dec3bd120d26264c485a70b3e27043ae86009383169c4c4859f03da180437e85c111fa010452749978a7615643a9857e93272894419895c93130eb44b08981892a10624bace8723fe1cea4b0c57513ed25664ff804111e524ae354870891b724c4078897c919b286431289549183155426f48af87124aba433c38924611e76433879d01ed15d62ba83b1035221c6b928a4690db08ec8ad457587ca169c2cf83ad0aea180c3be481dad3222423ccc99d121e055cba3477dadea0fdc2068403234518562ae851e8bff0fa41fa901a8bbb1a3c30a457587ca169c1d685ff0aea5be42ee902e8aeb0eb42ff85a707ca15d41f484010bba408a30ac3ad076259fa2ffca470c2a0eb4b7c902f0b3e169c1f285ff0762156c3be4615948e167c2d383e50aea0fa420090230bfe40941d683b10c2a1334281877d8b0e137230ac575097228ca2eed19900b917061d892e68aeb0eb480c83e50aea01742cf85a7202a0fd480d85ff0b0e46642e084e9148e28cc27181a509a517061d8877c825715840954575875a48fc2ee85c10c2a0fa41fb8e610ae91dce20090228c2b17742e083ad247e185473385748c2b17742e083ad247e493c2ba45dd875a48fc30a85dd0aeb0ebc1d885748bbb0eb42ee901920420f9c81445dd875a17741d691a707da46fa30ac3ad249e39ba302c3b10a9e0dfc2b7883b112a1ce447e86ad25c910f62a8837d24b9010621e843b0c0a0eb430a804115e612042be8a5d07d23e1a30ac605075a1dcc240857d14a60fa47c54041875e0eb41d88d6f008215d62bc85750a3d18161d783ad0762185424080410af615dc3b98af30a3d17062e083ad103915962029546887710ec21e83e50b4e167c1d685650c0a469c8d083f10c0646c2302c3e50b4e167c30283e707fa180c8e3460587ca169c2cf91bf07d6) (ReplayFast.packedGroup 6 0xec4000893509d624a4492855d163e137c49c81a5149d00061de8a5b075e04ac0e2843f00020c5447e4001877a296c1d7812b038a10fc2a8874306ee043429480410002052c2b987b10f66480441e81d30ade03ac4284001877a296c1d7812b00020a845278466838b0ef452d8551075e04ac3a183b10f06157426f817f0ae248043f4883b06220a6c2ba8ea5090215bc0e2973d2a1e23e22bac575077a296c1d7812b0e8627ec4d088db12110a6e1d7855d077a296c1d68b1f14865bc414d856e86230ef452d874307620ebc2ae84df02fe15c4900883b0f821f743df920509ba1ab43c185510aea0eb42ee8311163e290cb78898b1d9a15ba2eec3bd14b61d0c1d883af0aba137c0bf8571240220ec3f487830aa20ddc2ba812b0a520d842b7839f09023a9469843118e8623b418888ee875f0ef452d88e50e860eb44ae8a75075e177452388710aea27ec48e84eb0b4e27b43d88b1f118a2424150814b0ae521c65238a3710e1231652385dd075a2c7c0b98575149e2562438c8c514ea1adc075887091e70d741928ff4918b17744728575123921c653a83bd14b61d0c472895d282a22743f3810d09f6214624084788bbb17740e283af091e3a920e2c3bd14b60eb41d881c48bbb0ef452d874314ea23944ae85dd090215bc485883a8bbb3a941d7c3bd14b61d0c472895d021a0eb448887b1107617741d7852906c207042b780a50902106c048938714310ebe2ee83bd14b623cc2918851075e5ab447c88c5120e252c247887090a321441d683b1288223da479c91110760ef452d88e512ba24822eec911107615d41de8a5b11ca25742ee88f3062a27b429189218ade0a6c52345dd922220ec2ba83bd14b623944ae8529008215b42b789ff0bba0a6c4f849118e860ef452d8a7512172254b8986ad2402242c2b8817f09c6291a487c6912895242e4728930920f0b1c3a148f78bba242a474c4812d6123967328a4691b70d843f148d585aa3fea3a1c00113ad1b663f494948b631db441845ad8a523c5494a802e8b4f480444a857113ca50522cfd463053a4fba236c5590e8d0ebeb5688f909361d0a14dc10d075e1204ab7402f86c2073a000c1ef0001009608683af053500060f281eb004a000491c875f11c900064be85a70b5a16c42cf89e9077a296c000846d090200bc50c446d83d60ef452d8025025624c41c0895d11b6074c900883b1d3e241a012ca6703d6009214dc56108fd0a0e1c39104804b009435682830d5a29d435889af2c1e291a141c10d071a4ca2012c6e50b4e009446a81e511d2497c1c383a308da25f41de8a5b05060ef452d895d0b4e16b42d8859f13d204341d7847908fe12042ad856f0db220ec44a88db021a423c14d873914e923a646a810d00024b4c075838903ca1b941d188e908da0c642d385b107625c9436c48e990c224c435b8a7491ab0794086800110ce25f41de8a5b120e24c446d85290aa20e040e9920110760ef452d89310aa21adc2b78e9b14e9034606882888b83153c2e0486b93124ed2128c755251d039ea94823704a245aa000c3bd14b607bc0f580010a525d3416288e8800307bc46a800101cd1176acf883c81cf07941628910800307ac0008481077a296c2a8856f107a1ecc0738954888721ac123824b04664532150c59f0b620eb452942838a52241a073d459120d00aeb169264803b1544a36400183de04341d6800103d6576c9c3400192c20eb420c85ad0b3e18ec47b83e5075a106c9d2822f1d4a1b9400e845d121e470c8d591d90dfe1bf42e291e300020a8200ec8f71d4a0eb420d93a5045e16b42cf863b0ebe00741d6802b289a479c073844305064162487c5ad0b3e18ec22e91e691ef07bc1de8a1914b5239e0048ef51dda12e478048e18f0a1c7a141c283128d2336b86822e838b149429181c511ed1cde2a7873691771204321970a914b0dfc43a44d5a03a1354813483981d64f3a3a1c3af075a396a302c127007513561f5903288db1d54472445d919a29b221dc0eb014a04da017c871120e0ebc1d6884d08ee117c22e855701aa18d452d8a6d005e3a520e3c38527dd0716a208a08821b190c2d685a70aea0ef452d810d0902071426a843b0cb211b40e387110c0a125c2498a03137623dcb854605877a296c0fa81b5299a484429089d70c0a0de41b989b68c0b21d453a41c78902296c0e38959092e123c0fa88f711c21814a6688ee88770ef409581c50e8613543b7810d0aea10ec2378497107110ee4ff843b11e520e609581f507324dd4770929f2d2d1d0e1de8a5b025613540e2810d090211bc3a181f51cd60e649ba854113ae4a7c48383611072211c3c68a670fc626ba41cc4fb087f10fc5154743821a15d4980465b86d60a040e044d5838a04342ba84d50cb6123c479465b89aa04342ba80410cb6123c4ff465b877a296c29484d5021a15d438885450cb61d54735846d08de195c2478493242225a445d891d01e23ada32dc5450e22043424083bd14b615d4321846d091e484450181b510ea0e1448e44d5838a043424083bd14b615d432188f70cb62294236874311c220e42b7883b107a22543d984d5037e052c52789ed1412125c47344d586720d9c39d899d09aa28fa41cc3bd14b6153c2a88a3f0bba20e2473c1bf1d26052c52788c491c3010447b8481038e27fc510854f10ea))) (q (ReplayFast.packedGroup 6 0x18d4b7d4b63849208cc8014a7f87ae133a307c2c712a5098e307826294db0c94a7195fc94cf12642bf4a1d803600a406f8e9d2bd11aae0cc86aa92c31a3c90349398eba14ec97c48718aba594a42bc76d249520de36a8860902f0b144a947918da2275a313c3252cf1179e34e88168b873f1c7de8fd5023a40f2278c0b501662db20e1d0351575016e0e193c914ce0e24a6f826506a238b446283a300b60bf417c939f14fd0bde2758a1c8387299c1c48265244248340e182f707120e8c02d81c3050e0c0413294970b9e299c906830909e2537c46280db0b9e0e241d187230c6e168cb8344f181360a1c18085cf0e46099430888572d5624e2184c2b110e20aaa17bc28b0426013c4ae42f3803e56820e1ca6722160e249068265051208440e1894b020e56820e1c26505120e24533921f0ba6525c910892125a601d4433405b84ca299c1c4805b298a4f241ad405b94ce0e24a6f826507460b8402688c514da0a2c10982f305ee0d6c28c8513106e016c9e081c301aa2d8c89483e511121b9437e84dd034a0c2422884f11cba3cb40908b3489e3094c73f8e671ca6170c741430989e24d3418482531e810c2622a85bf0f220c2425c8f671e4a3b6c2e1c5e70cba0c2c4b043098c4e0c2477144f19cfe39bc7338e611d06170c2784b6387120994536828b14ce0bcc1ad8a7f906e4f0492841c387120994536828b14ce0bcc1ad81b903864f0c73b813326f529b6533861d08aa442c1c481c304ca29b42cc86331cee0aac98d81ef003d1f2e3be97450f9629d62ff9014848f091c53a825504a63fc253ac247223a095c7f44247848e579a536c38914ce187422a920d244201344ae4a6783e60d4c00482fb05f21c443898389074637c40d59584803f007c00a80e094b7156c6394a539c9a0742527ca132476547a523c1732eb5290e29980b3298528fe385852d0fa109b613691369477124c3d64a33946607ac1648d78946f15240af81c8946707a457b4a2baa5611e40bf86431831288632b92d2943320543a54a098da21b2c2884a038aa253820bbc54902ee51924ffc4290a9218d490c80dd263a3ca492047858a9e148c3c28fec93f71b0434089af13ad04ae13292590556487c095828893ef0994062810728591e763ce864893e30d8451d802e93db1ecc902920a93bf48042b849d78aba1d1a4e3c49525f1270624a899693771d4c39749b78ab214ec3a588150e9920962978157104926be328864b0a212686047808900591ffe43b92e689170fc424587ff26b1000604d804d000126761808fb12ba1264eb309685249618ac28848158be2492c30885628c1b17ac445442782760c1416987a9030d02663068099023610dc24684271029262e291856c909f0e2c4278eb29313154c4b4496f8f62221c4b7497d878e036422f496f9d66393c052861d1d6125a61c29201112a3a1c39d80eb0c863cc236fc3530e22002417c86a88cc7198c37c86de92c34c7c7da413f80a252241ed85d50e650006000813e92bb000478349598002522a4aac0012591252e0009500928f0004b60493d80025af249cc001296105960008164926b0004b484931800257b2494c00127bd2496000964e901b00044064921800256ba48ec00127f1244600094989217000474c49098002561a483c0012a0d23f6000935691f30004a6048f780023d22477c00126f923b600094ba91cb000495848e180025292462c0011d7d22ce0008e8c906f000441b487180023aaa428c0011f391af600086bc877700041dd47c1800251f23c1c00124b51d0e00094748d470004a0545dd80024b0a2dac001257115d600092988ac700049444511800216d2016c0010059119e2ae86c10e8d0eb63b28c3c817b02f433f43158a4e153c470424b862a092c00482551dd10cee38a85090e22145c35186410baa133a18ac3150637002418d8e5f048e395a18dc0090492094c7744315875a0c540048715069a1c441a981a903560be42338045025e4bd418d833b0a22177437f95f08a23145c28884e100120d4c17c856300120ebc7744563869a0d4c18d80090ac60ebc76945638012158c1d78f028ac70c2c69a446780120d4c17c83150e2e0d5c28d85090e221c4c28b82890aea09f423385631f4e133c3a185c90bba31fc64183b51eb63d9425e8ec28bbb00242ee8ee91e020bac75d47438e221c54004835305f2145c28484cf0d52331c4738c890bbb3b4417482ed1d8115d62e386388ac7142428b851b03920d5c004828906a60be418a87110e2609f42338fa7198632045b184cf2c6e32f2233c46508c6172c02583d90afa37c4268443f9bfa2ecc6a996371bd10ef66218b4f181658dc61c43b18bde54ea1d7c24704663c2219dc6fd06750eb60048ef9048e3cda13fc24b04663c6a13ec00904fa0eb477e427d84fe09f475443ad85023a4219dc7150e26558218ac0091e0a091c7a5431186ee0d84294972103810a86000838f04ca0b5488594df03724f24716802d2d6a587a14dc38d2b6d033e10586028197000406180ce817f000406580be838b5224b2e8732825700042e98eaa821b000441b803a804b125c211400191ca24c400083bd14b60ebc472874306ee15440128e9b09f620ec9008562804b22cc3a183bd14b60004294946301d600941d7404186760e7a000c3bd14b60ebc09588e5075a) (q (ReplayFast.packedGroup 6 0x3b562a9852f06c225a43d887e92b5207040df88db1abe02940a58d8d1d621c8ca04486589222192769c53f29ba21240a588912aa64a32768c53b2496113cb524ecd8a4e4f149da4ec386f20d8c3748527073e1bb437992272e253b062a7855118a53afe27d856f0a9e154463684eb18a53aee29285c084a30e342a282509d6f4e4c34b91e49d5748643b54ea99d52403411b911a9d5308d41208fee9d4b0d1c911446d8eae11b274fc55709224d7a43dc4f7103221ea74dc2352275370630895e294db173c30985108037006c6e04a578036295a504c01b14d9094600d82508b43006c2d045a9803616a22d7c01b0b5d205e00d88168003006c00049a1803626824d7c01b135d27ee00d8a08902b006c40a49938036264a4e9c01b13f500a600d80288543006c15040bf803602fa065c01b0195257600d895c92ab006c4aa4669803619a24a3c01b128d24f600d893c82cb006c0b24935803624d2498c01b126124a600d892891cf006c473480d80362032490c01b1241247600d891c9223006c488490b8036242a484c01b121122ae00d88aa91fb006c47e48f9803623e2472c01b11c9249600d89249167006c45948518036214235ec01b0d791f0600d87c08f07006c3c1474380361d0a351c01b0d4520d600d88348aeb006c2ba45638036158a288c01b0a2100b600d802c88e74cac39740df803618442f884730cd1006e06f89d30586006a06fc0df04e6006a74cc34b0a261d3274ac49301a654b21eec3dd22a2448411b90129d2708d48b54e91a32e454411c912081cf039ca949113048a44fa746c55128d13a0e29393d51fd90a661cb82989d033ec473cc05309a539c62528e5d8ab616f2621cb4f29ae310a6e0c75f1019343e2a287328e8f4fc4a1e8746997b01c402485d71ce11dc609c80630ee11de603180970ef12eae3918d02971b0b6ca1c4795894e1e52538c20b2b8d11360d9855d094a113458f45878e06161c3844a6d836e1a8c9e44a6986f2153cb20422f85224e4c230407f80fe08ba095c8ff0e2e0e3c92c826505561c542da85c7025604bcac24a57871e099415582230e22295c35181b72c39295e388838f04ca4f2493b812a946703ac0bf952a944f15743608751072e1d2a50ec15713e1284e2ae8a1294331b24b0247ed86ba1fb236fc7150dbd25f62a3897c942b06d4a9945ff87ee17fa2b2c3fd0ac9284e0cc964c941700246874a058a6e32f24dbc537138d25862a0896090570e1c41549ab8a8a5d2a1abc34906ad25e6004906092a728cc5c6492d8c5a4f42492c7112a21241e1a394a28fdb0c943f64885872e2212481c16f175523b6b5296be91cf0e4c49248d18b8e3702455c393120d0d5e1ab88ec9073124c9bd8e54902f1574941826d141116be2ae8a090e9516a62ae85a1871a094216ec2dd0cdd116e252972484a31d5450c8250875f1c44b3942978ea22dda13fd6150fd109f6347816d25224af42698459064508161c687590565080ea8f8fb114250806740856c83ff0b6c0c691da80531d4c4db40238c6a4f4a00dc9530b5e16a41008203040a07fc014827f2df60a2430e845508b60ebc00d82330cb20e842d0827d024e008a13ec27d21220a5c8b745a183de22aa1d7c1eb075d116e10182050e260e341ad43af94d2080c0ff8289014a5bec30e8eaf120509fe01489d3057a25e2119c71106b503460598eae805303444e989530b5e1684100820303fe00a428b87110a1223fc144863708b608cc73c827f0dfe1bf41d788e7099a4b9c51340d181a2254a2d9c127051104061b08a6c81a30b24468820303fe0344080836112050406080892d281a29c410085b3102e0e3c19589aa902f3974a4a45b38402080c15682ab0c8620e21cacf451d0d043e29994c280731a9c3994029871200e200dc711102e00e4088801b07423a0c0f58a1c8037006c1ca810e8037006c2d785a90b4216cc087838f14ae006c08881f5125a205c0148a151d1a3a4440b80290a4a2814505816d094a152474685a90b66258436d92e69d231544100856f1076480444a8dfd14e13a363cc801b02221c4410182051c960d6c1cb810f93a60b044bc4029840607fc31a80dd051d008e011802903b2043a605c3671d25006e0f681110036287474642998ab21d3200dc1110ec2006c0148e8d0532302c0704e8d840607fc741828905313a0e10181ff0512037a50ac487142939fe1b08533037d39e6100886707125bec01c937304fd39de1b7832b073d39ae3608e678326138a63fc67118fd3996a1b857e9cc31d5c1594e5f829657da72ec7e9240222546fe4e5b864a395e1b193790e39394e2938e1786c60ccc70b882c9c9b1874b384e2dab1e0e7a701c3611a6137f674395c5286137c6275898a9a631544294839f29861fa43f780a524021f9c0e9856f01d6120409b4cc3a40a50ea65ec5550afd320e293856c98ff052cbad4c3983a603ac09b41018402080c1ca810096c7153c39d460f8e263952191c54903910adeac8802e8533274c30788d081bf037c1c481ef102e0ada13ec29d053241a206fcb6312a607bc0f585a10e2216bc00d802901be18e413e4233840207fc79182331e0909fe10081ff064609fc77c4b63840608141ad81ef187129e65b18a78820304041554c398036008c01481b301be00ea01cc203040a5bec01c835a9817) (ReplayFast.packedGroup 6 0x24145308f0d02b60cf42a88f0882b70cb4170890503ba05ac0ad9577122d056e008800b000e0eac1d481b10aa20ddcb648897030e1ea43d1815b1d913c3619b833d0aa23c62530ca61067a154449781dd12092986199899494830cb419989a5026226424eeca591e1a3c224e6ce55123d232e4c78e55131907863b7874a83bf241414c8f1714c2077c46581e1148208144e641e18e16149c4ee89c91e4607824eec20513a9232e526820513b9077e53582991e4e077c0f488ca9e5703ac52d41df9e1a24bc0ef88d29e4f291436088611e4b0b044bd4a61920a3c5c5308a7c9e470eac1d481b10aa2225a530c29914c23c3478cc1dd12753c5e78c8a73148a3eac78b944c9e43281c51489c51e3f15741284f1b8ebe1d444f14f198ea229ca78bc5cf13a53c4e08188389e1b15447864a2d87324a7a508c2991e2228b42958a109e23148c2928a069e1f077449b4f0d83620ea41d5870b0a4e1f4441e8c8294b30a6452c4f0983ba24ba1a0c3ab075206c444b433d87560ea42b6834110760cfc19e87d486830eac1d4820106820d0c44b4f078a821682781c56104a13bd62b085a09cb31dac61e413f8a9204fc19180551cb20f6c2e888a89da710548e34c7f809650120f0c1e1124d0a660f9829913a927061c5853526cd26260f2891e921b48143d9838b18fe212214cc29913ea24344e0495f8aaa4bf2486c90d142e0a641258eef092214e42ab8ef512be29144b4c429220612940dc81b712d2065c9f149698f0600b41e784ce92bf257c3728a3109da3b4c4cb896914e525be4c4896e9df3092c302ce55107203fc302496580a21fc24afca6512be29cc386890d142e0eac1d489650eba29ac0f38ef5125e06bc29a85530faa25ba4b2c90d1dde285a4afc90d142e1d5c777490d83da0a644fa8905121a12144b248ad915a257c07889149da729945188f0314d5291e97d818680530d2c0144a3f872e00a2507c6c9122d209633d88248e430f0c7698671260a5dc430e872125390a6614c89c183ce24ba450c6710e3e18749824299853227044504965874a0ea4a868533141d2286539849511422912486c1f111a523d620d85cb084123ae0d883ab075214043e381d09143154c1c2887b945603ac0e986b70f8a1ab444e8bbf092a15ee9a9956e8a5b0d8ca4a449988521874a3342998a5a29ac52381f103da15ec43d82990eae24141bb870b03620eac1d485350faa1f4447d87b10f7e259446c42998ab21c2c0d883ab075212643ea87d10f621efc14c88d30a3a5384777925312d50a6645094e111d6195c14c44998a4214d4298857f093223d243dca6b0af607b40f88a4706ee1c2c0d883ab075221ec471890d0a6a1f543e887b10f7e2596b7e811503a521ee2968a6b0af6291c1f285671df20d8c38581b107560ea43e88a3f10f623c22bdc55314e607c452383770af625944e392530a0a25fc46382c112e525fe36092e692cb3c1c4bf96a9065a494c4b282c111a525964b9929b12c925fe46c9253058225fa783c9b724a6230c160896c8af71d5c0f88a4706ee15ec5228a3111a60b04532897b2d5220dc19689ac8af715f42bd854d148a129497387cd27c610bc0d289fb09a21754a3c4f05a4021f143f4889d292a1bb4a0a4a678a72299a523c1f313a928fe38581b107560ea43ea87d1110e2264a9386e71e7923ee1b1870b03620eac1d487d50fd2221ca4a86f32a4d23c61bb85930b1622643df87eb1e7a07449a394948f9b55bc39f92e68f4f1b54271452d8a5a29aa3bdc1b107560ea428087c70f76074c08b81c08a5b3bd41d283a70a5a14dc2ab8a451eea4f8c7b991a12206065c0c783cb086200b2296c52d0f4e1dec0f989c88ef712541d391cd03e627644e287570ef6278a3d3c495074a0e9c5189637148a46848e6877b0f4e03ac3e684e32a2a43c439f8a7b2c224e144da917d060e455a3e6c3a7074a46841bb817f03520734810920112de1864124912a8f4f1ffc52d952b08f218640cc81a50e7e4b64180899a8ef706c41d583a90aa628ac51f80eb0f7e3a1a296c52d1e061dec51847a582961e8604881ac8ef714dc523854d0aa61dec0f683a5074e243447d8713094a3dcc8d084dd0a3e0f2421789fa8ef714b4781877b0ce219e4478477b86ee0d8c38581b10b260044006800b000e164442494dd1c5a221c4488893065a0ccc900878b02ba3acc3d087a50f4e1f340c387e5039a09d414a877a948f14b40d88ef90e160eac1d487d31122549c416867111e3291452389948a5b14b4782870b03620eac1d481f103e623c445b85350a021f543dd896f0a3a26fa782c1cb074a0e9c2a68553092a26dc0f881f31392278c25292e727c6468439f8197031e0f2c23c88fd014114b629681f3138914b61d283ab0cee14b42608823111a21244784f03874a0eac33b852d255a3ad2780c0eb14553bf62ac87570afd3be653585351de923c60f681f311e13bd60f689049ddb19c4b9f4ee9a32e40cc120916a9dc73b8c8db83ed23a13b8e20283f9234937866f08e0c9357480444a839482ef10a44d5817703661504388851f0f2a24842548ee191fa560276fcebb1db7491c6054ed98a62170276ac55b0ee925d61d483ab0fa125a62978ed506c20ddc2aa85530a761c44248842912d21ec40e080a51d62187422a851f10ee11d4075864312e9)))) (q (q (ReplayFast.packedGroup 6 0x51ec44c833906ce0dbc39c89990d5a3b5c3ba8a4c92331a5cad647af86fe15ea05ec2eb0cb602f20bcc9dd123224bc52c83ab075202fca3d88992e2614a438681af0a9e225c1bc87eb06c20e7c3768a610f5e05e248cca590a9e02fc29483ab075251ec41e856f09021efc44c891928623a1caec8f3d0c8627244fac0eb02fe1ab423d49dd83c6275452c854f017e14a41d583a928f620f42b788df0f765bf408f88d293b3192c2d749cf89d628f246cca59118613ac46c48df817e296429481af07560ea4386854f0a01208e0f788de85df0bbc4d647b594522644261ca59017e56a40ab87b51046130a4e0c6c50d7614424d8c493268525f6252967492e702fc0d783ab075227024b6c429265925a625594b6924b1c4c74c89250a3e184c92542f1859a0ca4178494f8da227ec3a186310426523249dc6310e65245e373871c920b14fc4b448138852123cab747f38ede30f205fc0bf14b107862b081e08fa3151c24d81b30852156c52d897d0a3e03ec07f84ad00591686247946682ef1b0427140bf817e24120adc4830add00062528a5b08525704000929c817f29140ad8f0902ee02fc3f987d10b42148c50881eb13ba27122d0c15b02ee02fc3f9854f0e1a204c0ee8917124606c42d04923924613a448d4917891227d2478c0eb116f120423dc50f08f5204e0ad8177017e204c0ee85630a9e1c340d8838511d625d40bf88992a46138a409c15b02ee02fc78487d110260774b0880bf0a9e1c341d583a912a624bc1bf81b1277615ea409c54f0e1a0e941d38481091e04fc7a685a08fa328e429184eb14ee29343e884810a9e1cd438685a105320e9c0d88f85126e07943b547d18a9e1c341d583a92c2226c41bf857b1132204c3e8457b8e761ce432186ad0af5204e0d88f0e8fe71fcc0f588b68fe702fc0bb87f303d2231a3f9c3790a9e1c340f481dd1186228c29181b111d625d40bf8899139e138a05fca7302b63c240bb80bf14d516862b7897510790d061918a3702d200b20efc3411e52077c19143af832e232c06cc1a5064502fe2a487110366158407189cd017e10a428f84ab095a036424783af2ade183c27140d98ac2038c4e680bf0e2206cc2a484290a3e12b42d0814303ba158c1bb85510fe6034c06c88cb162e065c27186d10c1e2144b4e8f2911fa204c160852312d91fce1d283a7064606941a084e3234a490436887f310a1232e06380d9005902fe07189cd03ba158c2a485610b42050c1bb85511e2204fc05f8813874a0eac1d383a91e9a3d443e887bf03a603acb4e860f2a4223aa307c73f1029158e50d89228287276427589c4817f050c09f80e3139a15842a487110366147c218842f017e4b9c4d089fb083e12c62e485c7115102fe07189cd0ac2137407189cd02861c440d985610a92147c258842f0da2158c39f80be89630c8c0d29724817f273414c80bf093a23c426f40bf8962513c05f44b1827e0e941d39773233d050e07189cd024f12b40c7972481c715842a4871103661d4449a8fab289a1afc4c986810d1a29b44d789d30a3e12c4013801902860c8c0718ded024e11e21d7c5470852123c52d897d2ade01cc01689af01363c2a0bbcf0902ee0ebc535829714e50ebe0bb8f090a9e0ebc0b681e904fa0c8c4698a17014a204a1d7cf0f28ba29320bbcf0902b60ebc0bb860f03ba232a307c15b1e1205dc1d789170e22153c0d9816d03d20c8c46c80a51026183a48bc15b1e1205dc1d7854f0a8613bc0b681e903ba0c8c052945d1236228ca688813123d0ebe1d78177949a29240b68323014a07740f484ef13de231c493855110262834ae094ad0a1a253c15d817712e5204e1d283a90a4a121c2228e850add0ebe4fe81dd163e0f2c2a1816d29a2204c22d817f032e063c0cc802d122e288c4da81e90a4a0ebc21e4917894a05b42a181b30e26157428f809d064629aa409c16d03d6150c1d283a9123e24dc48c893b126614940f485e70646284c4518915014a245c243835d0fc6204c22249fd963e4b8c2ea816d13fa13bc53b8f0d14f527f658f92e30baa05b44fe8a011e1b0c8c226971a92f7494c4bd4f0983d207ac78489d50aa21c2c29381b112ea1efc1d483ab0faa20ec4698ec98aa2149c1bb971e94c3004400583ab075206c41bb87d511d61fa40c3830b073d286e2758932939b29242758a2891e3065c05f417987560ea40d887d111e1056e482815b14b205e4293870d1e463c22261c3a50756148c261434180aa44cca0288a882f305e40ad8a59120a1c340f581dd13922464791852328ba27120bcca5902b61c3448281dd03d20d044e6817902da28e449188c31e4628444eec2c713fe25224e6c927118e28a47918525141a599c163894e82f3286c0bc88cba8ba24da0bcca1b0a9e06cc388817912c2277419e8525139a153c19e8525094a232c1ae94952cea1fa250dc70d1246286c79149dd8e221c340d989dd1e46149450d817911960ccc3074a1b91862844a5682c712912776491893302f20ccc48a43418a9e1c342918341125d077ea4488a882b729640ef815b14c9183e72a8a1a875f121c471415b82b6148c518815b0a4a285c522890502b627741d7860e889b1c44226816d0645183e2918525036629f450f860f1471056e48281eb02b6275245bc1e9116d05e62a484a50d3a05e4268415b948a) (q (ReplayFast.packedGroup 6 0x108437e85cb022e27ec39f91f88983296405f8529053206ec0e58179063e050c1ce833d03ea02442609557037d130652c8551017e14a407b8179063e050c19e86e70ade12043d8920103a603aca95408381ee29642a880830f624804a9081d08107296405f8529053206ec0e58179063e050c1ce833d03ea02440df814b1a620a6405f81bb039605e418f8143073a07d419e80912992020a19ec4c1001a296450089eb0ea213ac4fc408382f20c7c26081cb017e06ec14c8143073a07d408880f714b2154400685290b260e9400580070b1615c447587bf24021ecc41d81c10ade020c7b48edd0dda1ad40d4887d2732398a041c481014a044404181a900960244287940507aa151423140838106479419e44c1801a296427484ef147a1d4451a433d874e39a41248ef0810700342c9800b000e162c1d383e51f0239a43768083264a1ad20a1c00d14b23c6c0a18755022d0c7e05f8a590a5215442b6883d0f6606fc0a581c1108e1e34b64817f294e05e407b831f0f361d44532833d138a1f8cb1589a3131e0e4cac5433d94b2154405f852909820cf44ea44c194b2154405f85290ada20f441083ab074a130433884c30f6606fc0a58337065e261ca04899e8dcf20f43d9883b24021b9a3cdca59017e14a42b6883d104200341d283ab13c628f419e84c30982266c3389409065626d218fc00d0eaa07bc08a88e282f3296405f852902f23e8c791417981ee29642a880bf0a5206bc1d283ab074e0ea418f850112ea1f1c3dd883d0ade12048d281790dce27540f7879b0f4a0ce44758a3303a51e9652c8551017e14a40d78975107a15bc1d483ab0a021eec08f81c08f37003446c820511c51b9e0e58a59017e06ec14c839d0ae215cc0fa82ef82fe1e920bcc0bf14b214a42a883a9075606bc18f85010f761e343e387d301ee164c00582ef02f20dac7bb81bf0dce5cec1bb839f0ae209d41a282e3084d1b9e0068a590dce13a47908a3c8dcf003450089b91e3e279a177ce9d07a65a942ea872c853f17541e9417994b225242748940822f003452c89cf14f503de52c83a702f203dc4e6829f0ea23e24373811702f2296407b89cd0aa202fc29481af07560ea4280878d05de0ddc1cf83310656265470d89ac85df29642a880bf0a5206bc4ba883d0ade1b9c0bc80f7139a0a7c3a889c903de231c3bd837d05dd1b9e0bc8a5901ee273414f87510aa202fc29481af07560ea419f83610a0227243e381ef118e280c4bd411782f2296407b89cd053e1d442a880bf0a5206bc1d583a902961b9c19c833f06c214044ba89c90f8e1eec41e81ef03a606f42b78117118d1b9e0a58a590aa202fc29481af07560ea40df87b10faa0c7e1d38f8881ef0c7c07b8a648ac71584783431f801a0a5c528417981ee296400680bf0a523c8c5288a490ea23e8a07bca590aa202fc29483a507561b9407b89cd1e4615b419f883d108e1ecc410878d037e052c0bc87b5139228a43f184c1134a19c4a04429f801a29420bcca590dca03dc05f8529139a3c8c0bc800d0eaa29420bcca59139a3e8a07bca590aa202fc29480f713920d841bb8a41073e530c19e87e90fde13bc90087e713de074c2b78117118e024469840f78a82003477a8a50801b02fc52c8529035e0044006800b07560ea4386854f28f6237c44c87bf107a15bc0bc88230ac61b9c44b9431070a3a1caec8f3d02fe1ab44518a49276a26940c3838702620c7c3d5899105961e6c1b387e50ef60a7c07b48a387560ea452c80bf28f6226444b8f3d0d5a1efcaec817f2862153c294883d0ade3a1c0758643116d225e2b186e70a82208c0bc80bf14b214a41d583a90e1a06bc2a7889711be1eeca3d883d117207942f38933122a13bcba3891b029653440f7891f1d76228a45cc17903ca249a373c1790dce079445c46e7904629642a780bf0a520eac1d4947b107a15bc240870d035e225c3e988910f7e2264a188e872bb23cf432180eb02fe1ab423d8a4d0dce292245cc563104629642a780bf0a520eac1d4947b107a15bc0d7870d0fa6224446f87bb112e24cc49b84ef06de25cc75988492a5e246c0a58671257a247a373c6e71091158e411817914b2153c05f852907560ea4a3d883d0ade120438681af112e1efc44c89cd03ca158c456d4311d0e576479e864313e9208e411817914b2153c05f852907560ea4a3d883d0ade1c340d7889703ca22b44c48923070a1dec0f788b909d2230a4c4c179131207944ee81ef131927761d583a914b202fca3d88990a9e1ab479e8739124e0dfc507498d82f21d7c41180bf14b20eac1d488df0f7651ec41e87030e0e1a442fd801b131a3aec46948ad82f226240f2875f017e29641d583a90a9e51ec3df889906720d9c39c86ad0e061a4448a8e87247207bc456498d817e2634ad48a069313208c05f81af07520eac52c85290a9e1c343e9889111be1eeca3d883d146229ac1b787f8904705e452c854f017e14a41d583a928f620f42b784810e1a06bc3e9889111be1eecba889dd037e07040a580a51046212438f952f0ce21874b8c89fd24ea26224fec0bf07520eac52c85290a9e1c344ee817928f620f42b783850ef607bc469482393fa24dc1c2882293fb07940bc4823817e296429481790a9e0eac1d4947b107a15bc386877b104527760bc9751017e29641d583a90a9e) (ReplayFast.packedGroup 6 0xeae715973118ae23ac41d83ab0ade120498688de922b235431a8e2b2bae315c5e485291a3238cc70a890b870203c447dc4eb294d0eae475883b0ada38e468c83ab2b2523ae90088951406346c68e93b519d923567159731099622dc62b856f1792381c41d883d240222543d98a031816346c68e8ce5276a235467648e38c865a7246fc4891bd523665018e871a39132e2658e2a91a7089447748c7ad0a22ca3a4c8b30e91064616a8a1526ea06441c893811d8d230e06b802c917f04e445cc18700274bac009433f8ea20cfa35cc6b9123922de2948525176d213e318862b0a2112661c297208307060c71a4465ab22236a0c1c18303e621f21d5ce37278e36320c1ce2b10fa2cd41d584650f4a07ac5e488b7030638cc24c8677109d22de0f58bc92c46315c4518e368fc30b1466847a583ca21f2232cd19057633421d5ce2b114221f459a87a503ca016c3f084650756047c5e48d5f1c66581c75947a5914221f459a81e51792315c4518e372c96346462b852707021e94b90851d1c0d228e2a88527070a5c84759811f022a5c02450c1eb10f90a8e1b182a3292919ae993866b2b7d225e28e92471db121f659a8873859236fa431d4fd107921661b381c0909f535c668484b8baa4bb2411c70300621c223e1c6330d41060e59a81e50306154462b41838a4e315c2b78bc9107a0dbc71994690f66481438e8343105a25341c58671190a052ca048c9706fa10f40c081830dce21ba1d5c527075653f441e856f09f61544b708c59096613bc61d848f0f850eae2938b5324aa0eaa3f0c52709962f24a7e8c57107a5aba232d23903ca07ac3ac8c5708ca38da3e3c5270ade491441947c3989a1c8461d47b597965b8c5e747ab891251a23d2c5271a3238cc62b838101e2529c27584ef1c2a37ac0f5848f0e422f223cdd4e1262651ba12cc2592b991e3e1b683428eff556c28e477b8ef602d40598b668ef732fc0588bb68ef315443c78a028cbb1734abe46498bc6197432446b58766103a324c64910c61ad233fc3c526dd165e33f88730b2d1dde38a92768ee3084c288474b90b21ad2003c0070ee11bb600387788dcf001c4274013800e004a26bc00709ad1ad600387e08c43001c9904597800e165a2cac0070efd164e00387768b173ac42c5926a8b233a1c3e181228b175b3ca024585a3b25a948d345018afa46d226dc6432a11126624084870912334470a8e071bd6126475643ab87562f2a265c4871c0d130e450871c8983001c1b683850a4e15bc43a883b107a22549028f3d2e7e1c7c32e85e30b7e188442543118622045408f96a688cb36445e443ab905a2e021d4c2d51e710e962b083a4874f1d44b4283a58e961ae44854343a77e49146f8433f8d7e264a19ec7e91076221c1cf833999061bccb59431f8a9218d490c842913fe0374a5684cb08c90c361c2870d0362480444a830d0fbd0a6644e80eb0f8a3a1a10ac21527623a020bcc363276e1ee43f1415d8a6a1ec4443865b1c9d050e2998385021e3c74b7e4117800e19e4031921729ba224409c81530f16061c75992350f51002e3df88991e7a5764356817f0505001e003800b148a078ca7f8f2511a503de05294c28017002c4ea40bf894a297205ec7b11076221c759952f0add020e1c986d503c1001e003892e8017001c0f2892e800f02fc52c8529000e002c791400794b2154405f8529035e0eac1d4800701061c2c1b785010fa625d43dd8891107a21244228a30801b172c4d74007800e002e3858082800f002c05f81af07520eac52c85290aa21f4c448800d000e19c44248a6a801b02fc0d78a590aa214a41d483ab0a021eec005814b12e65d1c0b98998800f02fc52c85290aa20034005800706720dbc475817f149a12942ae84de800f001c05f81af07520eac52c85290aa21f4c448861d1c9e020e0058a6a800f02fc52c85290aa20ea41d581af0a021eec0e080a52e3225d441e856f09021f4c44884b3001649d40038e4f14d5001e05f8a590a5215441d483ab035e14043dd81c1014a25d441e856f0016110450f8007137e02f41c0896b243e251495f8082817b02fc52c85290aa206bc4ba883d0ade1dec041c1ef117d001e05f81af07520eac52c85290aa21f4c448884912ea20f42b785010f76070422081bf0f1a1f1c2ca8593000e162c2c2859106ee3b241cf88fb017900360058a590aa2003405f8529035e0eac1d48a7d0e160dbc4b985010fa625d40a587bb112220f40e088490e3e15bc052952f0ce2211430e84811446500451e400b81ee020c25285410016050c2ae811713ae1e444924117902a1372008c5412495002e0068a7302f20ddc07b8083022e0a6400592010fd258ac3f18a130021002e52c8551017e14a414c800b0ade120407b855d06ee020c2b881d302fe03ac97e873f08f100462a085e71305002e1bb8083096602fc52c85290022002c003883b107a211c90087b30f1a15c40df962b0fc6291c0ae42998ea229920bcc0f7010615040a185a913a9050e0068a72822f150400680bf06c20d9c08b87550bce266a08bc5410bce261a041c0bf14b214a40bc814301060cfc1b08116828705e405f8a590a520d0c1bb811782863c8a041c17901ee29642a881cb017e14a40dd8299074a0e9c18f8143073a07d419e80910dce15bc2408083098205fc26d88eb1ea2))) (q (ReplayFast.packedGroup 6 0x17045a045a78cce17040a081dd13462c1c1bc87d315562b9c1ae85a7073e0c94b088afa8b4f153c2d387e88fa75844b6883e5160e1f4c48a952113dd24565518a9b12662a623e9c6ad0d922454b89889f0f1a1f4c573899115f51f4e2a79713113a1f9c2b7889f0f1a226490283790e1a0d8cb599671073e283c0d886b701321f4c25a8adf064a2bc2507caa31fda2a624d1c6670b8205044748a0f02d653a42a796d10d5a2704b8982691132227490287e70ade12044d18aab14373c0435b49a38f0205acb5996710ce21874a6c89a3051923a62e081412da2170454e8a1b0a9e1adc79e80eb113a23a451549ef8ace57643df92052d66265633889b292eb2c0c5858fed15b124567738a2506fe2baa333c1410cce284448a4667922a150c7ac8b1f02da4b8c2ea81c9018a246c4ba91df0cce4f5ca1c88c292eb3d642a1816d039203144ba49158b8205040ee89ef13f228a45118915132928c62758b031662394c56f49959452269c4ca4915945205fc0cc89152bb1285e50b8b4294532d142758b32944727bc2e0814103ba265450dc6ad141f4f5c84f898e932b27e4b68899525d127be2e0814103ba5cac2b387692da215b441d883d240222549028a0f14363cf4aec86ad02fe4f5c50f898f0c8227ba4c7c16b0f02263a50fc5051f71286e5868b47168a3ad45994a1795ca3fb45974a15968619f457249ef93de47c2508cb1f1eb24fd49714a0f95462a745548eb51555245648a87bf09d648145a18fed15c927e655184eb155125d63c0897493df4acc5a18ae50f0a2cba0a0c31f01ba27bca56856703ba05a40af89cd034a06aca7c84e300f217d44fc96110d762834507921f0ed617d435d8a0d29f252b40a080dd0a8e06cc1cd94f70a22082c7bd8708941f52b40d284e30bea1aec50681ab02d20374503826513ea0a3a506c6330c5a1442503d6110451280641a841e93f352b42b381dd034a138c35685c12cce27dca7c972b0ed219044fc8b170ada47c441d92b3112a2d1479e8aa8939b273401649fd9586062456849f993de296a4fbc5270a462cc24f7c31f0ace52b40d294f901d617044f781dd2cce06ac27186ad13f21dac4fb91e500ba2c6c35b8a9e93ef5844a5681a509c627dc75194ad03560f724fcc5670ed22c5c32091f125662c245a18aa90a4e518a4f7d4ad034a53e40ee81690356138c4f789f513ef099406e828893eb4b1c9c9841e93df03742a3848f10264c7478593070be218b44f4425984b23ba24f5c6912431131e22f84c708c5279e16a86d712b1279668884eb1a49278e79488ec8acb51442b28e89233d27761c18ce893ab23e44e2c4ad2e491f062fd85fd0a21075e35d86f91389066e7ac8ed50336116a0cfc4ab09c1066e0d9819b033e075c0ea87c1028a17740629568939f13a427d44d59dc613524e6c5dd1de522eeb92969d117621da4e4c0470645271642788a8937f1b1427149a3818a25d64d0891b035917062e089a292e75a74b9245c18b820b244b994f912e926e690088952bb2279479e440f84aa103a4dac199211926b60b58323018a035c4d2c91b09c517062e089a38592374a4cfc2c11a51266e25592e69333246cb92499582fe25aa4c8c35d2c8923ce60888f3184125c62a1816d1eb20724062845b1237065c48d45c1859225c42e0945d1322149c29196f3063e36e24c8c9710b82516c4b58505095a065c0d2898f8392230e06288c28b8307740d9898f163e150cb33816d25c60ecc61481c90676121c29285c1014a20f44078445084a440a4c7c1dd181230cc2b38c2b126e148c3c29473186a305c0cc898d17ee269cade498d836609941c787770eda3eaca2689838c621a9a4b8c97328ba25c44b98983070a2626b64817f1dce1ab428793ef0c86529c07594489307148c6da4971930652b40af81a502d203742a381dd12e2261e6da84e91b41260e4b989758ab625d441d9201112a3e5474394310a2a25ee0758643289125d675d8daa92e7077461849718ab6204c52d848f263a138cb3688fd1e16184436289e8868345b44fb88c306810a6651582990af525ae2ad81cb09c65c9435685150d6e517c075883b2a56120475f494d9c4613a46fb49498eda3eaa4a2d4731af925061328288926f30ac2758c3292670c9433e8e56925f0cbc1bd4927a7e250f414d49258daa06641414923894a14fc767491f89064a4a48dc18f005924565978b3316622b7c7668af091d7268420f48d9865259a245bc2890522171c9d644cb91420eac0c18e9d10fa2cd43d287b5247222dc2b384cb2e6215bc41d920118ae23565018d188f6b21f4b2a83ab830621f43b08e2b0756060c43e88a1166a1d545e4852903ca334471b8c57093251621d5c18310fa1d543b088a1166a0e841d5826500b607943da8d5d18aa38c45e3962d0f62302cb148e048f6b016c132875f0eaa1d843da8bc92c5214a4b9884cb0ade20ec41e87b311aa58546068edf188d23567048c0b1ac11ed63da8c571c6e357c71992d11b191ed65a98bcb17122f3c3da8b8106fa4ed419482cd2a72226c10f968e875721f41d081830ebe1d543b088a1166a0794715973111aa151431a8915179214a41d58c57060623642b7848111be4dbc71983c31be2385246cc529107620f490087b311b2280c07780ed12e2347467295d92e8e04e40c381530025) (q (ReplayFast.packedGroup 6 0x47740fa8d9d29fe199a4b8c567063e1db424e80c503ea064c4b5c4e312931cfca8a49338cce367218fc0c52ee6159c24e831f03ea39f4a7f819323ba2ed427195150d5a4b744a483d3226122a63468510863f159c06281f50326411406297730ace12740fa8933032605dca7f8bb5115242fc0d592872052469c27186ad0dfa0c7c4a448a9832605dca7f9773018a2ed473386ad115225264a48da70582341a499c193208a052c0c994ff1266399c37e9187035a475c96a824322b524ce0c9817729fe269c5da8933115313a44548dbb05823452499c9331293153c91b8ee49267354c5d981571bd123d62fd86ff11e924562ad966d2e4a138c28286f90d8a23d642787329153153c2b7883b112a1ce4a0a89dc8fdb2a0454c8aa32c6e2aaa0a0c9cd019200b2062c971028203143a2c1990f4d183e8ad8307230d169e57683b515dd103e210841b02d3172c1ed411384d20a3206ec3772e91035e01688c302d1031606b80c502d60374b9285050b4e263a006d56f0836003421040dd82262844a438a34818b035c508814103ba15740d9856701ba5c942718505095a5a0c207848f0e8a04fc3f6860f115227ec062896a8e8b044c06b81b30282077406e9725095a138cb41840f091e5bb424085150a0a1c4c2b38eff122a15442b7883d240a25d4b5380eb28921d141ad826713421594a1e80788acb230c2ee816982d20722207d7250956138c389952b2a2a1d144d7835b256a23d206eca1103ba044c06c8a3513ee24543e98a3116122cbc57289331685035e5088141022615742b38b17146a035ca7c849d0aca1b2c36880dd0a92103c42791f912a915962b3814129f212742ae80dd081e52aa06ed4f90226284458b89e281af044c5088b170ace035c240849d09f627fc41e876f0c82481450b91f081af044c5088b17146a05042ae87130ace0374bb980d709f620f49028a37027e1fb44a480c51329037606e94ac81af0504430811314222c5c0ee855d0ace5bb4bb984fb107a481451b813f0fda252406280d7033e28e401684e70a2a21dcba780eb13d201b425885652ddd28e62ae84ad09cd28de3b7864123d2285e9598a16946b28440a081dd0226159c0bf80d913ee3bfc5198aa3153a2aa45558a9b0cee0cb472b4a33ad920ddc1c08ac6922b2a7448a8aaa94530cc41958ad69447402c11e914894230504507c6c122da4f5c271897f131b230c4c649fd909e55644aa49e38ace1dbc4d1c49d2ee64772089c14102261b044d184e2935b154474b49a38282044c360916d032e230c973898d8a0a48aa18fc40523ad057e43b84e681bb06cc2a380dd0852131a089c1410aba044c06c93e30226036427185670282044c0af87ed1292031418f813f01b215242ae898c932b0c7c06c85490aba159c4c6c60f13f625ae25888ebaa2a137c24e84ad11d5252606c84e311531b2c36889fb109e22a42eb894881b3065c0c788c301b1057e0a081130a9205ac4c78197081e5aac0af49498d961b44479c84f05211fb631591ed1151103e2a489110ca222a4427860f12d1057e2ae936108fe1b2c368842f109e2552089c1410aba044c2a18f5902da0724062891b27c5044e20781410ace1dbc0ee8eff0226312c0af86678582199c2758d1082bf24dc0cd85510ade20ec9008a0319fe13ac67b411382824a6c2ae87130366151c06e94ad29f210a40b4815f034a06ac28f84ab11e61944506965f263a044c4e68d9d1a7a138c03c84ef09d21ab410f8d890fda356a479c55d0e9a0d244eb87910d962834146466785823492207c5670282103c3b78eff253615743a385c184764592207c5670ede464a0cdc4871b5505062e08b41033605047ac84a50a921c440d99103086226620a0c19b0a9205040eb916d27ae230c91584e283af152436281d713250b7e16f85a5263505060cd8141027e1704b7685671292103c58b866703ba27e4479819912d523ce58b95f50fa6516c27184ab02fe1a9c21e84b127c91f4e57c84eb15e1199e2a4816b131e065c2d3c0890359103e2e081412dda103c0cd85671e2a20ec423878d03ba199c3e985a7131a27f447989ab155123ceb768f15108e1e3441d818913562a623e9ca251e2a0c0c35888f315ca0d744744667881e17040a096ed144a1ab44d6819a8b4f2be40c48ad6881f1704583419b828217042d3840f03362ca458d848314222ba45a38b3309d20774b958e828337103c2d386670b8205040cd81dd1422153cb6887d316622c9c5558ae716320d7448f883b11d226ac57d961515a51f4eb0889150fa626544d183630a9e53cc474856f09062c447f68ada91d30de441d94f1108d1f4e1b183790a9e3c5410088e915e21e1456b419b8a9e103c2d385c102825b442b38b0b15fe2b645808369090615bc41e920512ea1c742528671224a1704207854f02825b4458085a715fe120c2b7883d240a066c4ba440f8b4e199c2e081412b2e1f4c5868b4716522ccc58d8363076a13a424184fb1082211c405878d03ba2ab4a4a8253081d1f4e33396110b82050433385a72b2e278c0ee854f0fa62cc45938aab16322bec1da84e9123e45d4474d5d510751f4e33385c102825b442d395970fa623a44f7cb1509d22cb24d1caf109d22bb24cacb1d09d22c3a474c5671e2a289441e86ad240a2654a9347d383ba23a22d3c9710b4e) (ReplayFast.packedGroup 6 0x200e44c8803113923b6274896b2e21179e2a085e68b4f25d42b380c5013e1db40fa8a2d28aa1dbc4a385a69177199447e45b586920d5413489e70b6a434a2afc1732b850e664278ec481cf03142b381f529fe039a0edc39913821a54105870881cf0b240ed88ed122a1ab42b380c5013e039c0fa974d0342157c3b68e9d2b3a22ec58b954b102522ee51291f116662d1433b8b468abf23b42b380c5013e07d416481db122a064c3c0855f2e9a49a436284df07a223e445d49158ace031473381f491db159c06281f5013e076c0738a6b0321076e27281da8e3717b4210460f87a6175447641db922a159c06281f5013e183ca7f81da8c1f07d40c9849d01d25c943b7876d28aa138c28284ab2c661b444fe45a783261e04484821129b254c434d89110e4652cc4fd942083b72454062856703ea027c0ed80e903ea064c3b689491ccd076e48a8567018a07d40c982c9013e2c5cbb991dd21ee13ec3b688472aee076c3c6871b2dd6183c2d391a6922b159c062809f14d607d40c9878105925d3448a849d14c222ee45d8b40922b0b242b380c5013e29ac0fa81930f022454536952b14c304144d08a6094db27bc49d49158326159c48a876a94d739ac0fa4a6986f20dcc6124a6589d230fa1c8c4fd1be1068677b894705aa0e440d094392e6e24220c8c19114591f0e5ef84eb1789064608281090f02251c016821101b6536417c92a705b218d43e140e9832629740748517032129860ea8947035929665ad8a0316f929465ab8a0316f529362a289549493121c5dd4a47948e13a42778bc2948f2e9c2758bae948b2f7c2778bb09483247440b4a3d89d6080240ed3bd09d6207251cc6d506410c462948310946f30ac60495a9169928d65a884e9169d28ce25285410d1e25849489219275528c62938529174128a62948523172d285e6dd8d4b2b522e8a37bc3290ded2856a82829094231414255872f1306492a500c1d509c527fe2438de093ef58dc6fc49e9809e4b2a3a0d2b30e81278e41d815a93ab121c3bc4971907a211c3c682a292d736a46dc8897172d24ce6cd8b93112e3692370c6e1166508be06d822e91d7012c43c409f813e1396062856701cf02fc0fa409f818a159c27288eb013e039c0fa4741942a2cba073c19314ba138c25584ad01ce204c52d85f107a223e2073c19301ce03a204fc567018a139447589d50eda027ca43893309022cf44b8896b290e5d342b6817f03321d04356886114662a9a4b8c4fd0aa22a0454c8825154524ce062809f09ca159ca43876d09f625c449984e293ab1dbc3b681b50326515452e8a2d09c6141425584ad020a1b4436a9683109e2684a7b873313f6172450048eb818a027c27288eb139b2c5c49d8e9d0c8247c49598a8f165e2b944d1d637168524ee2b389a292671ab436a874091d7159c06281f509ca159c3b6809f162e03140c984e30d5a1cfc36a874109f620d624095148e8320f441f88470f661e1c3c6871b0e822a24ad48ad88e831d04ad48ae511b62b5a3a0ca8527c22a3a38dcb0315162cbc46d8af08df326fcb928505132513962b380c509ca07d2370ca9315d258dc5a344e58dc258442ad8975013e0314a7f819309ca297427189cd0a2a12b42408477160e04144d084211452000a370c975013e159c3708e9d2ee6127458a871b16591b8604f80c509ab2b8c5968a8d2c6e2cfa21fc733063f1414b92409f818a159c0fa89710ab6137c25584e30dc2027c21f89d507a20c7c2f88812887f156c51695811dee48a218fd4ff12e2156c26f84ab09c61ab437080c5013e0c7c74e83d10da217c42f685f5087e545437c844f09aa012422146f981b61414a8c8290887f5b3421f923712663b9a370c971063e027c062856703ea13962ad84df095a138c360966d137e031474e96cd29fe0f444ea890914b65604a9583710c864b7424088750d52161c21f43d18a0a283406d84e52a06597c1e844e5a7224a7a1e8c92d07a2144218fc09f0852156c062856712e21394370876d0ede1514332831f09c61d0448481f48ccb06dcacd44e589c60e6636086f91d550c7e90c91ed28e218d406d924107a220d4353866509b9061621484751e1626ba04fc0c50ace0c7c04f839903ea039e0cc84e30dae5c94256904506060f940e594ff07223bdc4848105011e23aca8a935d1fc6039c97086010b9a171c2db8291266613940c28fe70492436a272d1cd217a43d49a491a4830b061403484e491d7023c1c8963325fe106a1ccc09f063e03142b388eb127607d4074d7250956138c074958324521b6cb4e85ed13aa041404780e681d35c94255851501d228b41cc963313aa023c00648eb818a159c0fa94ff013e25c44df831f2e4a14144c984e30d8203144758643139a121c0cd8d55177638445348e12939b26fcb928505132623ac27186c1095a156cb3689cc91d75c94271969d1d46275404781ad00a60f72073c55b11d6186407349cda5ba196403086a904d250f43848003132a105c0d696270519265611d915e931f0f3420f409f8ace027c0cc904524fe138a04fc55b0ace25d43b6876f12e25c9427185050a2a146425584ad0da21d04b41873f08fe53dc427823313f61ccc04f85c9106a23aa4bac56712e2138c48a86c10ed525c6062893b8ace064c0fa46678d1a24ea18fc0c50ace5dcc24e831f12e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8145398481093a395411484b9019e4b9c38184ab0b9244a430186a9137e06a40d293451cea03ac8f296cd135a251c375908a897358641d1837103ca0814383870911021ab43628671141a217425c892d0c865b3415f8875145a28946978c0716fa13a42a8975894e7156c026809f07460d341a48347070607945398e71120a568c53f8ac70e1224c4af5861108f129ce026809f07460d245398a7f0e0e22043628a0d10ba0a348f2804f01924dbc48d831e94e7013404f96192ee608a453f8a72958f5064b6793ea95871c5450688fe954710641b4842094ff033c53f45d7938224c438144b98e0e175c384432794b64b9c40185052639093612684b9097606ac860424da35a06ac25e90b4846f08dc12696df064e08d47fc84b920050c9e7f984b91fd5093612682412222443425c9106846f0c9c5518ea9046e4042551d14f229612e48a24a7b94f62a8cb6f8ac3046a3f7425d8ff895873fac25d8fda95470934120910d2132441a53dca7714f63aa411b900709763f7a53dd14b14f6429253bca772135033e36280ce94ff1c0c97385c90a2a180c2f5956e94fb105403692d708c129ee25d914494ef446c25d911486d3012cb9642599d220da4121824f222509167748259202609148a84a73a31a457c12191e094db45948c9824323d525ae8b28e9b23250da6749913e83430da45c1404d813e0e0c026896b0b7a068250ac26527d2487a2dec55b1026123cb36864f12421f041e28418834328541c4805b04ca041cb0885bd25964ccc02780510516187422a96310342107a2dec55b2cda099403284e503b624842de94a8942b296c3af84f9003e0e2413296112b4125ae04f875f0706081450a80eb146a156cb36896b00da55e43de8a0d035226fa3dec61d177a113c03080a1090215bc41d82bf24021ef47438c0092d7013450a8a35013e08144b58813091e1084535c6fd0bf6200c089496b809a285451a80eb013e1d7c1c18205177a113ca0c961104523fdc37e85fd27ae4b9c271896b2af212940bf86190c3a106c240856f2dae20f49028a6198ce393c5ab49f59fee091c9c089f4946b079404f47bd98d239246948bdd14061ef472741a18dfe1bf42fe85fb060206849734a15809a027c3af8383040a296c15f8d0d16f634a444b8d26940301441e6896a889f153c2a88c68854f2ef40848d1080ff16649bb404d813e0e0c2b3824b00fe099402d8389103a113c02682a708de156ca5485bd119b14640ed404d84ca1b240cc916d035a23f40269676854f027c03f85670706092c1c4881d089e03ac0f2875f040a156c535966d119a0a9ca4d956f0a2a16f2466c867119a3fdc2e6892093bb1694301481d84ca4f0404980492a91113e1c4805b04ca113c24e855b2c222414ad09695032e06b2227d6110712099450095a080ff092c04f875f070608142b3807f01d60794b0896cf2abe08a42ad8a6b14c2127448296cd1fee1bf440184dd09c628540bf844f2dae422c3758c3f01022072375d6cd13ba28d460286eb17f529ae2ad824b09125dcc6fb8df5175a30fc482854f1d0e0dbc6f287f98f7e48043d9920510761fe2530d611045229847fb891b12ea10c4ab74a619fee297637e84e280ff027c102856700fe12742ad8a5d12ea560252ec09f040a0e0c3af81e52c2201fc240824b0ace156c24e89052d9a08a47fb84430092024cac081970c86138c35682bf144a28b427484fb107622546008f3d1a5128b667588a51a2928965fc90471a0d01fe04f8205134e01fc4ba847880ff5dccb0882291fee01fc02480931403065ca9549fd97f610f467549dd82121de453249a78ab61a924bad2dd225113e61c48265243e139427c863692d74ebc14846938d2629fa495c881125525264a48fd9023a41024acd031023242224a4c119022a3f2a4a3d031047a4592499c23b1ff9175e2eb89c0921313941468dc10c6d240ea3f865891f308ec80248ed857e300240ecfff04764032401d2d70f2301cc27145a793821c1a28dc7c10841139614685d3051112de952960287a31ddc5064113a60e19645068112870707ac04f41db8a2e19b41ad41d98a3655ba0eac02d1186028a0d0c4ab0cda53dc2884193890e34320c8c9c12d0653da084cec10ade20ec9008a03189d04163288790813f139404f40e98cee2e7a04fc947013d039e67e8a03186103166e784eb1b69027e06285a701d23a74b668567013e07d408281910342039c08481d513ba21d43218193102636720c9c193134e3b9a0eacdbb1746375c40e8dd881d3159c06281f5020a169c073809f01d2367449d4105928e04120dac36f100504162b380c501ce169c4768a6b1d3a042408281f4821312045ce8cfd1b6a37446e9838306de153c401857a820b06d4476809f24d2169c0ed848f14b6204c7cb81050212075450081d925ba17c4b92895907a2252a0edc0c50b4e23b474e96cd013e49a407385670f02064c73389bf03b65c941e8892d1212190c1a3837110ea2e8c6ec97111e7212da476c0e7160e027c93485a711da50741cc85050a0616f2476c0c50ace07d404f80c501ce169c4a48781176a23b452e88f900c22984b4e48f981ce066c04f878103262974481890911f20dc4b4e864310ea374a476c93b11da24ca4a4c0c50ace29aa499c9331b4d251e06285672a1524566dd84eb1bad) (q (ReplayFast.packedGroup 6 0x27f630885eb0cb1256695192d70511251e04f803907460e344fe804d25b504260bf810912b121be437894709d629c24fec09f007258644fe804d260e48a45ff804d13fa4c1c91492dd0072027c2b38885093a4b9c20f84a5083a0d241d149fd813e00e4b2a49d9aa96138a457c38d13b12216842812102363f622cac0ef01da165201cc567013e013401c88af00b627f443382650ab658a43b29525110927f62b3809f009a00e4457805b04ca27f447644718ab611c445d49fd8cae00e2476d6290ec922be04f803907120994026856710ba23b40cc81eb0eee1ef445782a7109e20dc3b248af8072027c4768265115e06643de885d07121ddc02d804d0ace28843b28711109e4c9caf589f5943e1cca4f3c55d0e7e139a476c09f007207ac4f382a711da21741c48265009a159c3b2871104661c9c16fc1eb00b609941c481db0ab6147c238886705be4b2c00c968309b90b7e085805b05be28524f3c09f00720e24132885d0ace0134476876503d6016c0ed855b05e61c4496988af0be6487c393953b0a3e11a42e148ed813e56c401c47bd844a1ef216fc01905bd0a9e13282a690bb1154032865d8c3a3a3a30ac1972a8652741ad4109976a3afc084883b09d6480442e42318e2208c212ac55b09c6137c4b983130bea1464a5742318a82440a0b4c7130c2900e60b48255009a159c32e87650072129422d92e7034a06a41188a2d08223fda01cc09f03d609540f2865d02d2123c1d08481009a2ed475f883b108248043cf803901d65b3ca0c88ed00f60d340cc84e313ea1b5c511434d813e07940f5804d176a3afc41d920110821e7c07588ed00f65064114834d144a3fda476c123057e29440598d0c869b027c0f581e501d62ed40bf96d711d900e62b387650e220d340cc972512e6138c282851909561ff496e89e700710d362408ebf107648041a6817f0352217408484eb057e5a6c1978cee821304244fe485d90ba57646324a71857e3492525c4e312e61ab432187368cbb05a412a804d0e8a08a432e84a508b64b9c0d281a90da23fdc208960a8cbb05a412a8745013e07ac0f28755091e0e84240804d08d6197443784eb09f620ec41e9201240a0afc52893bd1a4d21be5de8d110ef2313a32ecbbd1c3e292c32e80eb057e300c695837d10dd19762ad8229069a06940d48a7b0cba3fda52cc37d1359292e6788779184128d63fe85dd25ba4e843994a2d894a292a512c9e914471804500c5c72c1127a62f684e2932b0d3c0a485dc90db21b48c346a78842106c2e5888882d3027c0b4855b064e01b40f281a9014255ccabc41698d4e0c9c04f8255009a159c3b2899513d2121c70981e52d9e3124210841b28ba05a24f4c933294210824cac81324324e7c21046a7813e0e8412a804d0c13156c210841b2a9e4cfa235c61914024da49664255813e095443c824b009a159c2ad860908d61a9c303849d1dd6151404d80db0cca00b403a8ff68d4f01342b38765013e0954304846f0ab621e402695250c0e08a47fb46098ab6092c30486a72ee618d477592190a8a4dbc06d89050fe11a9e12a855b146a1a9c04f8879126518262b3804d0c121d92353c86900ea0282304c09f04aa21e412a8609009a181c7fb460990d24fca142c59d0c11095635382550352027c1d0855b049601342b386071eba10a4482885f0eca48647758e7b00e25124b9284e308864c1c96e851926120a149d0485f8ab611fc39f84e28d4f09542dac1a92a55095604f83a10ab6092c0268567132a1d9412a8f5d08523bac90c854501b603244828665123605041149449260e4b7435385b510be4aea4cac04d0c0e3fdc484c7450451050606d80c90282220648d807884ab156c12a86a52ee50956026860711020954471d06d0232402a440d02b0232420a43cc1e52abd217663687791a591ef636b83208baf12ac36d44cf90f244cc39940478096011c267406f80de4f8a25cc55b1209113e252839983325c921c1c6cf0a210b7625582dc86e3516c4718c18869b138cb9293092d3906760ce8b8c864f156c23c847726a610bc19342dd8d9e0b72193c5f1258106f625685dd03b5013604f804d247206f2153d21f13d20a2a0dec04d013e0e8c1a481bd1d3a159c2ad82a7064e17ecb368399109e584a193c49d14fd0a9e04f81bd009a0e8c1a487070e1222043628691109e57aa0dec04d013e0e8c1a68349068e0e0c0f2855b037a129473889052b464b9c53885d7158e24246e0960d10b906f62ad84b92cda013404f83a306e20e0c0f29619040a08a41938481091e1ef420884170f8206f407596cd135a23b20dec42f07460dc41a4890908fe029432196cd089e0a9c4ac88750ade422c41d883d097648043d981bd14b11ef625c8327091e013404f83830ab60e8c1a481e5040a1c244ca80eb28320a3414491f72d561ef24cac04d0e1212e4193848f0902027cb0c822907065b342ad83a3069207941028909089e09142b78259011e0afc41e90cf050e2dec8fe8d26864f013404f9619097208a42ad966d07460d240f2820500c2296c49685fb141a0c9c53e89949267288c1298932932b000c4ca812111f124b638384210d8a0224506957880c3156cb3686eb0bfa1f0420e842f23f2106c23b8061011255e2375caa30e1112e62ad804d013e0e8c1b8834d0696159c1c181e52c32) (ReplayFast.packedGroup 6 0x10cc1374145a3f60b1c63b409f82ca0c8a029c21d00a6013c191405b808a272201cc55b04624f3201ac09f006a0e241d1809f006a05140de805b04ca159c41b88ed037a027c01a814503321ef4561855b120a00e40f5805b0ebe13520dec145045a06f42b3855b046e1d9401a8265013e06643de805b07121ddc42795eb087d08de04f8035028a07ac0cc805b00721d7c36492fd09a906f601a8837028b06f411b809f006a016c132856711da156c01c809f037a07ac01a805b0ebe16f41258144837b027c0f58237006a016c0f28567047a1d9412b92d30caa193c0de84a50a8215d426881c7834a116a0dec0392e9a071c0de42578e2207ac1c48265054e1874393845505be08ca0e3c0350072027c9698643038e27e43e98a2b04ab120445241c7838e018211ec55b013e07ac01a805b0712099401c875f09aa1294738823d054e187412a845506b6142494242558216041c3c182a700b60954b1d92cb271e5c1212ac38904ca139431b864f295108f63af838904ca0bcc27c4237813e56c401a422d88aa19749e441dba79620f20decb4516662ba454982f115f9044e1b7834280c32aa4a398a9a806b00d42ad8061045206649f1406180c200d422d81a9021101860de809f0742044c03082288227027c0f581bd006a00e4ba6811308b610440d48ff6822700d42ad81130dfa1dd20dec09f040a00d4484838d0892044e5108ff6806b076c01a8747013e08a41c38061833208a412a822d09c500d60ed803500c200e404f81eb2e9a044c208824504b206a4047972509c60f7496e954b145e086a089c607162e29b2030c1db00c204240d486f8821308dc8a8823d2025018604f81eb03b600d40f2855b021259b41d18349037a120403086a5102624b42f5811313fa200c53e8003046f094c47c41bd8072027c0f2972b2e9a2a9c12b856f01d620ec44a834d1681042601c81db13de17048c94035813e076c1c6855d0e9a22bc94d820503d600e411b8109011206a40d5808f006a5c940de82132b92096211bcb17139a084c4b541db813e0e8401c81eb2e9a076c1148199046e5c9412a886907b908de0ed8229013e07ac01c8755124a13520edc09f074207ac2b380392e9a076c11b87650e220dc42088ff7088602240d4808f07765c942718505095612b41ee8a35261110462ad92db07ba5c9426e819929010f7604f81e500721454b4e956f01d6120412b43718072027c0f281eb2e9a076c11b972b0c0e2c5c7fb856d10f206a441d897309c622543218b410d5a1cda11bc1db0ab6027c1d080390eaa0dc41ee8ff70c12104411b43dd8e26027c1d0803903d65d340f280890352023cb9284e30a2a146425686ad0e7e1b542ee956f2d3a0d6c24080eb05960f7427d883b0fb611ac22989ac88d72aa454d892f152d0f763e98a5913f108de7fb954f0c0223442e485cd14f208dc9598b2e86e3027c0ed80390c0e0dc42148ff710f206a442f4371962e159cbb9849d10d9076e04f81e5040a0dc40ed8a5b10260f747fb808903524b5c4df811287bb204c5358a5a84af2a9c12b838507022b520edc3712c22027c3af83a103d611ac0ed878107ba120420c841b0dfa2ffa1eec09f007208140f2972b0ab65d342b78aa7107619b44d0843107b919b62ad8ff70dfa4d4c1eed45f1681076e2ad966d013e08140f280390dc21fb4a2d8519095a19b40ed94f704ce1f044d08ff686e300e404f81e5040a5cac2ad81eb2e9a21bc44284810ade2a9c4f7883b112a240c1b888792b010dc61b883dd01d605fcb6b49038c8650c45a04885885208142ad88851fee25d423a488590f2269a437c5672ee612745968b1509d221b23a3c55d25361d1a30ac04b07b511be8618243214d114e1be8381158911262ae86072a9e18042e68a010b8e0f242e4828b09a656b4133933287bb3fdcb6e89bf25010dc62ad8ff712ea1bf49a2434d86e205fc5254257935a2a9a124c7172b71051648284d481c34dec0704141a4763d8414540e18ab611e442688771205013612b8249227d00e604f804d007248e2026c03901c23a74026809f028207940a2887900da4ad42148813091e2564abc92d709ca4a74b0b88af260e0e8c35081ab27b5051604f803901c205042ad804d2c3206a41d1838d13b256020a0c0e1009a0504409848f0d4d05060a0804d013e00e4b0c8607286a09120a0c03901c2027c4a488851d72112422996190ab608a4332814082134a6c49382452ac60f72070c0e1013e00e4b0c81e508de50bc5088481021206a422d834c821300e4237809f03ca03840848a1103d601344378ac70c2a0d24aa1845b028921be01c846f013e50bc0f280e1021228442409619045209141a68411094a05cc269937125cd185601c846f013e07940708a110902586411481eb009a2b1caa1845b10dd042604f80e10072013443c861481c3027c01c961903d60794237942f009a512428a85070862288cb1880e12666221402884812e4a51e40844a23929206a4b924a15a062047482e4a118ab655bc050851500e65c9230ac567093a5dcc303902d04ae47822ebc5d709c50516388855b14225c9426e81450c29251e4f4860088df251c026809f08de0794b678a1510f201b495a92d72af213949b9841907b628860d4845a942b027c0268039128e0794b67846f03d61a9c96597732c79))) (q (ReplayFast.packedGroup 6 0x1bb2535cad518f651b45be4a698a8a21e2058c0b301623202529c1e303ca288e511814489f336d46df84f91ba1267690287b306de3acc1c5871f014a052c30e899c8ad712242b54a51890e51a2526ce5504960006247800108b5239e3d9920511cd292e15c8b68946b126c3904a2f8572336a516c32b1b3120e6125883891cf196c4734a258a8a18d442b4a23806a21f2510c4ef09d637a250eccc909d232e2508cbe119c651bc5a346e38d2e568cbaa87090e060b6437144f98a7e13e2504d6930b8228324f7c38f1ff526c62a389b093db006400a81a28b5f40aca4983f5203d09a61a482690b5d275e3888a57221603f450446818d02371a147d6a5051d20ae24b80e0808320ac35781ef00811e5e00387968d5f035431a854514750b4e09d83850aa61ce40c386af05a61ea21cac8990f7e0e5216dc2db02c64fb24d6c52f143920ae4d681ef1b8d184616a96e70c024cc42f6882a84db09b430895169363034c6f749ad8586335a22fc3cf08bd215eba9885692d304e40aa86ec929f156c48848b9917218a43178a4113f61a244b448b98a8a1ccc98b8a4d0d36194c40b464b829e22e202ac55d0a8a1c442148493129e199407d80ff019600b43d6845f1e16015431480570c9627ec4eb874f0e465b624a7c55d1223124c35247d1873a1f42462c561020623123a4c7510e5620342d186530e911f46b4383371ac9131e397924b0b9e22aa069c55b01a606cc21484930fa2131a47bc62f1499231632b89b080a71524a11805286130d1c1a782d9061109fe13f839e913f1c340d888950fbe3cf4357842680830104705486b81fe00b2380c7232b290e9e3b68700808301046e3430fa5ee5c3a020c1e903c60e9c3408c5d17a20d841618cd70082363c19595ef10d638aa020c041110a0c3c1988d62808338ec0208337061e363a020c553008238ea44dd20109b71bb40e9404180820cb426d486b93721fa2285c2650516487c1cb871329be084c46286530c9a23dc2858954867f1d4419f46998a821ccc34c87dd84d2544a396c085005919be24b80910e5a1a9c368866e8e5b125c048935313591ca60b0816f00591c06a26939b1f55038e3a880e28d9705fcaab45cd8ea23b14348862b0b9a1c0a35fc4a510d50e9e6e381e9074e1afc5e8889f1c7e3bfc66784bf1c790e9e6e383a70d7f1afc71f464b8c9624444d789fb12d11afea068681857a347a133c267283519be365894f109e55621d3c7dd1c560e9c44d8e3f1b1e078ca4f875119ae38ec1968f6e85bf1b0423382df0e0249ec39643a79b8e0e9c94d8e3e874f1f74b0881e30eda284cabb8e3b18ba38746b183332b52484c43f433fad0a1afc1d3833f068e19bc94586810e5919be282862b109e1ca42e6866e9137335c71f9253113507f60fd81fd0fbd227e66b889b9a3e0ae46e347dd83d22f4236cd6470a590c3e93386d8854b2254900962d1bfa0a9423c40418aa60ddc358832d0d6e5054075889b113e0abc3ee878d043e010418749d993561ec24e9c7b11d650d7e1af9738939b03acab340e396ee038a4e4d5d91d0e3cf409c80f50d6222e24d6c6a72add269e24a841a92d715f48c444658d6211924acc92108f10a3e30c828e92631c8c9ec884e925f5bdc3be8a748dcf04e4373492d8cf20ccc27349298eae5112236c6c108d9249e1bc963528620a8c3df9726924b05fc4af491783262b2a473c5272ce11a66343869911cd24269028eec920b2bbc0588c92920709ac01648f985862fb2476c2b917d905160a293a891cb18c4391862b12524dfc47348c784d62052457c34f05f922b65598f771511219e1128866810f03fc0438136914b159c77f488f82ba0d8ca79830d04ee393a442c8e506b20a82374c36306f2153c3748ec3067a1fac44a9205122e5c4a208c4110fc521e63af941c90db21b4a34486f964651646604117a42e221c90095d9022e3a1a436c4810f660dc222ec45d09f521ae2a094830021217e738893090b712ac42d4153ae8e054c0a686ec90bb121c3e34815871e4aea404c0f901fa00b23f6d26701790bce1798ba284df040c13747d38206295a05ec36f0a4a02f23dcd62d2bfd1e562748e8282bf0e040e981d101d605fc23c884d102a057a3bbc17f2ead1d1e44e857a84af149412b473d967e20cc55d473798ce20cc5f64727892e54aa0d0c36f03411be609b80790d451a0634085108d2b254c7bb8c988d1b120c6fb466d951a3ddc55d45dd890e2d02278c4f1152602ec56044cf80aa133a0eac5dd03a919763fd8b3c846300fc8324145846204440a240cf819e181a304c1b32cd517363a888c6874f15841d343af831e0eba2e0c7150f2916f61bb8a68899700d4265457582222172284c55b268913e61b789ec89cf0d8471644d586ee294a235c36f1011114e1b98e7685bf1d4416f40e188f203842f887fe88930dd41bc8377180d10fe1ba8377180110ce0bf845a88231ee49da43dd8a4e0d8c10043bb8a520d8410043a196261faa1b8c8990f7e22b21a6c3850699057e2ad815e869b156c900889503a60744075817f08f221dc321873d09cd0c9e3a1872e85e73ddc65742df8d1a274a153c5290a4a2dca0c8c6c9032109be24b847884b348ec73c42578f8e20cc31284ff111d08f624b8326846f153c435423199fa087615d8ca8837b49a434a851082cb) (q (ReplayFast.packedGroup 6 0x1cdc654405793d632a402b873681a730c448b8dd101a61c2cacb8db50a460e042a881b1006a2c1c65494e104ba0db43df87cf240a0b2ca73871c922f1a44687862f0c52270448b49198b9a293a48bc54702ea05ac0e480c71349038624b80e10122106c07f80fb0c321ca418044e78926139a02bc78109261a442a2894f01fe03ec39480cb005a0c0402b92629227246477c40d3a4d237bc74a89b101a6283428b8e5c91eb529c075894e91e3221c44892010f160744365838a867325fc24b8515067123b63a88ea68e6f1544583879b1739176e5cf84eb172d0156001805504d30af46df40558006015451181e904d20af42ed41db83b615ba361c55f0d67092c25c46978aa213ac2778e211bca0cf490081d30ae219be075817f0e4d186e2778bc10b9a2eb22edc0030aa237446e78b9d06de0d0c6da85db09de17346d045db86de149c4e8838107531544b6494a70ada0ea441e45cd894a156c24b809108360f2c4cc843101f611da1acca4d06b21812273c09114b6106c07f80fb0b9909a600182bd04d111065ec84eb0bce2f021e4c5290a462f02134c0550006288c0f48dcf173a09a427585e71b6909a629483810aa25b24a53856d02fe03ac41d883d0f66253c6d585e70e4e3ddc6da8da119520ed430782691356374a134cda11b9e55dc6bc82290c0e08842fb915480ab294c62b8a530006288c0f4856700aa1dbc618837518ca2d5c63385290dd231a494d8c1f065a236c27396a924e6530c3f587ef0ce2313c05287b3240a1f9c252838b0296110427784d3226a30fc1e483cb18921cdc134941b13311106052861d09f61104624853f147516b652681d986b212e202aca530006288c0f485e703b20dd42cb8c65189e2d5c27580551892176c2d68c688bb731942f38c4f09d6148cabb8c1f065a236ca6187eb0fde02943d987e70ae613ec0a584830cde30fa02ac56700a907665298c3080ab015451240d38926151c0698e950e26598c0ec459791da30c22b5cdb51be2373a001c00319cd0ea63d986e6850715440a18df0839f51ccaec8e8700c6192a05dc7b30c95000e1418a53000602ec0e7838783de132a18ac4e90ad5073e18a8c0103de0ea40e78d2918ee12fc1c38481122e2b3c68884890e4234121d4c1cf03de0ea21c3c36f03761544293856f107620f41c387b3240a33bc7598e4f04f60c321d4c5511a5231dc25f83a9122e51a459143a98aa206d4a1886430e3229ac27481830752204c56443a98aa221b495f431583de30040e78acf1a4e14a42a8887914d2140c283819328d215bc63d945f1075073e0f58b7a8177000cb25828280070a0c52980bb062a0ea436181cf0006165c38c85670ed6176cb088cee80070ea469480bb14a60a0c18a83a90d86073c2b387190ed60d8ca7996b30ce21c0c384832b0005176e3718d108b2f23d467796111a31073e1d48a53050602ec18a86c308920d8c29386e51226301c2a788f117f605cc34b95a32e3253a4baa834f05b22fd4b5192731cae073ca84861d0c1616fc3f486430c36225428897130bb61acc2cb48f18a9e0d8c26581e9169611ac0e78bfd2c225a8a361cbf728ae34043618cf71dae33e4acb8923094a2dc467a8f9501791b0e68084cb03d22dc40da94310c863cf4356852719f24f2c3df883d2bb23a1c2b7817f11e10ea668c82830176294c18a8c0119fa0ea4360855d0eea34421d4c4cb03d20ea447a8cee87531b0c0bf85710f7e0ea45bd48f5899607a42a88b7b08d6114a18accfd058631da153c5510a4e0c542b6883b107a0c343d9827b1d6502ee1418a53144602ec1538d26828714a41bb8551107620f490087b3028517361e3802c8673024400642a793d60a9c0b995a3106215040988a4f05b223d404887a128523fda153cc0119fa34642a885cd03d227ac153869129b258445bd83611a5234446868cef11d215bc48f8481067234120a1c57103a6050c2b943398122103a05dca530506258c60080bb1a4d050e4b496fc817733f419c8d1916f629e4b088c771a1a33bc69480bb028529e63488d0f0c5e18a493489c10a2229d4271817f0ae248043f48cef16f629c6195887e86731a443a88ea71a310a0e692833903de132c1414a6b86da15440d885270e1615b4a36883d0f66481479c81c10e3e0b2c16a827b158a0df43e7428394a60a0c19c8c010aa229ac0f58c770e322dec25f8a7109de060c686855f1a0929c6a368ace94d731dc1b683431a210ce619c8d2493cb154429381db0ad90ce6529828318021544293896312ee33f45bd837706c60cf41a192010ae2074c37387b30f761fac41e8893067214b2373c0630dce06fa4b1c1e914450a0e5298a711802349c14181ef13ca179c1d58830850707bc14181eb16f6132c2a88acd28da31d2141c7991a4a07ac2f381ef14f215442b6883d0f6620ec900803514d60e14a398ee71d0e5764356806302fe0a0c5b78ceb12c6192c6384a6d8aa24804aea857103a6530c4f8818114d929e6294852316e9192e1b5973b015206fc01b864a94e334645298c011a4e179c4f28a7094eb0664539c6d709c529c65398a7103d233f46928d2916f616b619b85ac94e7179c4f285e714e63424abb85510ada211c3c68a7103d233f46928cef11b62dea539c05514e300d40a24387907a20ec1c382d507523fec5be4a6d806e) (ReplayFast.packedGroup 6 0x7d41c483a300ee01343888271034a05841d581091fee27a4300859d0d36171c36d89f48213070c11384e30bae560cb12850305b2578203bc04d02c2159c0d681a303d60c8c2a4876d2bbe215c08482d5034e01dc12941a38ace24140fa83890746159c482804d03ea18441c481ad02fe05840d187810bce065c33182471fee181cae4888910260abc31f8bb501d65b5c10e82c513f1091e2ad817f263617bcb8e82d70be6091cb4e84811f6203ac20f85ff148e2c5c27c85290a9e5b5ca348be68cc7159c48281f5009a18440d681a30bce05fc0b096e90c0e57249988889055e204c0758bb528c21b42308c3890e220b540ca940927061844acc86891fee0434469463f89020abc15688fd069e54c4457804f0e023ec439287ad08365dca16bc31926364d4c2f9956e809b159c0b0804d0712275210ccfb110960c020e1c8f7263501360e18567120a05840fa876902d606b40d1819702124c6c2cc85f30bde01347d88219009e107c0ba81c9093a4002129d31b0bde01320d1c9ed2b660d1c16b81a28387070c1c7856702c227520e1c2d5071e159c48281611c9607d43b4816b27ce577cada95992b661b7c35094cf02ea2054b21863f24f225240e1903704a6466a138c2d5032a231c3944161920a159c47081612bba0e5c0fa816b06461524aef834f05b21d0a0b0c8e1072e117c138816102de0694929865710c224f49dc8903055e0d3c1138973291e198ca5a427188be23844828397035a195c430831912260ab41a783552b3256cc13889ec834727b40d195b32d5601dc9a748e185aa065438988c70e525664470938292ab24741cb8713021a234c15748e190c2043447047439086194c326891d0e865aec4aa49d58eca0e8a17bcaf905ee2bc2463c1b9118d0a9e58482a7161524160f189048763464c89d824f046a47ac1d89164920b0794a7f887c85e70bcc6d848ad915a2c0233bc0b3120910b633b8b8e81f35cc4462887c818709ac07c842d0186028a497d53b11ef17d427148bb99ba3264a398cd88da331a460f947318c90a6e32986d105351fe60818a5a8b4316642cd88f686b710a42d04271872e1c4c3fc931106b627ec138829a8efb1df452d409f820e042c04f477d8ab610a445d4773abee20f22ffd6f7125e1df42ff877293631d4476249a587e6471a4b4c50527fd01360268a629207240cad0491786d614a40df468b8d3e1a2c490491390c20c64a23409f813e252caef47f9869e0b6448e82ac8f373accb9d8abe8baf175c26f474784ca3a8222fc5671df5032e29f842901fe03ec065845f00590e1e389856126a1021e24b8086806b01541c3800300aa00d466882bb03de2cd221eccdf087a51cc64e411399c62db40898ce08cdb1bec25f8f7716861fe459840bba8d63dda01ac0030f36015405d87470cda07bc01a466d83d607bc29289d50cda2d04485c9b90f611d1e00180bb0a4a1e6c4ea80550f321d1c0f78883806a1cf4916866c90df10d40e187b3240a2a347bb8e4f157d1e6e02a800314a607bc01a8aa705762fb23a3c1eb00a9044e0898ccc8df72a444418a8a817701540f780ba8d87110470f84ef1bc9110627584e91be50b4e2778cb281771bec02a800303d602ec1698bbd0bce2ed2169c035164603d62a894e10ef21efc52487b310dd02ee00180550df607ac48582d30d8600d42a884412d9a00d41c085510e8e1e6c59f8abb119e2d0439b81d303a203ac07a8a5b017613a458a479b87021544a7087790f8a1cdc240889d0af639223a3c3810aa22a345ee94e10ef21f14240874685a7015437d800303d6242c53485e7079200d42a882d308832cb43cd8bc085a700d41c08551036211044898b3d15762d042758df104ba0dac3869473294e5b2441d87df01ea225416949138aa25384b4f87bf09d61ecca378cd888831104b4f8a8c921700d42a880030e2608142ae825109725b34489890b122e2cb43cdc79b198d245e1b785510e6e0d0c5018b3c9217388459f890b1c89244eb668bdb17821544441969f09d62f62441ca830f1e2a3a37dc0550006294c48b81ef0df51cb6045872c8df731240f5892314d200d41028c6912261bec5328c4e8df7296c409848f2d9e4b7cb31965f0a0a5c9497381a50352108437d88830601245e0f78917189200d40f586c31226258e63284eb189d245e01a891715420aec5f4491798d21574128871303d600d463384b917da2d5c55394d718ca19dc62749138a9e2a9c5f6946d16ad23d6389860491db23b427584e91bbd23b670084ef1bb521165938b2506862c721d4c36f07511fe69238df0854f2acc3c78b02817715441b785270ada0a9c05d883c8e6f0dbc3fc44f99442389c2748dfa887b332c2758cde884f2ae42758abc84d3026c016421d97de13ac5f541db8a52148c5a840558006015413440e1884e1f7a02bcbc109d22eb202aca530006015415e805681a7153c6344057986215441c080571b56149406981e9173a03846e884bf017a32a490081d303a203ac0bf87271b42120c0ed40e19b56034c29283810d2258442f388ed1af236d46e980e11b425bac24184e9076a5da421e830b22e9034e01a821d160d015e61883810aa2034c5ce852900ae1cdc27c81d301d6296c4898da11b6a13a447a44f99ba20dbc29487bf24021ecc90284f91076211438e4737806a)))) (q (q (ReplayFast.packedGroup 6 0xb0c584411385862a22084c5510ada211c3c6883d0f660a4c7bb810928e6236c58688b9160104265758af111620a0a054cab315062ae455e88a70505027e02389052da5011e02680070e220bd402d8047009a027c2a881090f02058408980a928d2122410e8df282c3013402381090f02042427584ef043a3792089c21d048d042671984eb1c2902a63c0821d148d027e0548047809a001c38882f5008e016e0b58323272e0d1c1a7953d00b6027a023c1130aa20584a368bd9022615440b0946d008e001c084883b112a013438882f502ce4ed40d1d5dd17b9059e2a8946d12a5058666c8047000e013438882f502c22d945ae852328e657745b64161808e001c026871105ea14a4aee88ba808f044c2a8816128da011c1648b9e808f044c2a8816128da1f843c0804d000e1c4417a8567008e068c51496c306fa51cca538ba301d622e410e86572ae905861648ca882270b1415a4109879215b2023c337065e5b0a003c04d000e06a422d8182800f001c0238161120a07ac0894007808e001c02681830f0204245a184ef043a2c62084c04d021205cc00380470306573c1a994cb0ce224140b382190aa21e04ba6973f11221f9c2b784b9043a5dca10ccaab15022aa425f84ef1542157c54f41678212011c003804d157a13bc0b38183043a2ad2084c047000e013458b82a70305011e02680e902e6094c0748173000e01342b38047021215440b394cb2b9e19c41a98183043212e410e8a4513fe51a210cc52710ba5cfca6b88910fce15bc24484b9043a2e92084c04701d205cc003804d120a059ca658671021213bc0c1821d1885042663594d716b1011e0748173000e0134084821902ce532cae7835104aa1a2c0c184a5149a08742ad80e500de56ec01680470a0e11fc075829b09de122452c8c9a853709546588cbb16c2324428e837d2e410956293852916d504260748007009a24145f784ef02ce060c10e8be681d3001c0b0804d01d20a6c0f58db32dca36740848781011e268422f855b11fa10c448a847f08ee190c12a40e9800e013407482d31c4a13a40c182a71bf10b4e27584ef03060a9c6f340e9809a001c07482d30aa221740c187810ab608746858a4711da3ab4a3794690c3a1ecc240837108c213e402586571dc10b4e0c18247054f1e0410e4247943a13ac169421d8ab6023c4d088fd2b7631cc072421985ae0132074c00701532414162821c800f058448280e9000e05ac0f58b0b153a2acc08985270aa215b441e89092995001e074804d120a0b84ba68219096605cc12385510ada20f43d995cf05aa0a9c46e8abf15222bec3cd891706fa02a405b96c9294e0604003957a854f0b840b995cf05aa5d342a8856d107a481425984272e9a2a0c55888a706fa0ea2123c17315562a0454a84bf1542573c1a98520843303a4ba6804d0526091c2a886fb0ada20f442387b30f36086446e8abf1662245c05b814f0296573c16a8afb06fa09eeb6486ed294d08662a886fb2e9a1ecc3cd80a5240a06c4385836f1e720e2c72782cb05aa052c30e8219054e19b413d88450fca11841be848105ed0a9e55c93bd1579091e48280e9154d044e1538551153903a602680e902e6094c074817302c2013448281132b9e0d4c16a83b10aa2091c21e946d17be2e44197842d177a148625c8182885b2e441be85510ada10b4ba0443d8aa22dac66f8c9d0a5251cc197837d0ada338c216d4a7107603ac3ed88610cae1ab448342478aa205cc293856d107a48141238427834e5cfa123c5510a4e15b441e81732b9e0b541a78389048e0df4a5380eb2a79091e90287b316ba3acc42482470ced0ec648283b1058a2fc21d8c90501d205cc15a94cb0ce2535c5ab42b5920a2fb2089c17300f628c45f28551022615b441e8841240a202c15a836d10ba51b4b9f871f172a2e7c338861d257a342c5c995d10bee122435a42b58aa215b441e92050f662d7c28e88491942091e338899c81d3058402680e9053607acb7282471afa3754a39845f1bb1091e12385510a4e15b441e92051076225402680e90536058422f82b52e7e19c44508781053605acae7944b115e0d1c02488fd2a790ad66478cab280632ba14dc16b05aa573a074c2470aa203a414d946d17b50a6e02695d302c2091c2a880e902260e2402696cd0ada20f43d98183069e0b5464e843d06fa2844a53829b01d60ad217ac2d504e2573a089cba128da32b2074c2470aa25b342b6883d240a058402680e90226574cb66837d294e03ac1818389069e54f215ad53b0569044e1c485512d9a15b441e92051076044ca36973f0ce20bd416a940905f6002413842f5885a2e1a089c55105ea0b547fd95cf02261c4c13842f5992a2d749de8c9a81d30bd4a36973f01d22e5a17acca316be4ef465542d785aa574a123c04d030624145f28389074606a40d595cf069e0b5416c93c103860ab496784e282c30134123816b04a60b240b082c3084d094ea65869f2822577c022895c82c30584123816b073a01342b382530a420724aef82d729960b5417a876f07610b5e2918527073a159c712845f066e1da48c94253a8c603acae78347069e0b54a9e4247873a089e482927c834f19c4a654161873a05820d1c3770aa20eec16482c3150505864828be4821335cc2758d7a80ef4c6c2f78420809b24142b3807702d6) (q (ReplayFast.packedGroup 6 0x7bc6e7409f8a5202b40f78dd3070a51cc04f40ad8aa214a42b6883d0f6620ec900946d1682233c0e7409f8aa214a42b6883d0f660dac0d894a72d92018c32580e113c10186161805b2bba027c5cb805b120a159c03081112bba07d2030c09f00b6087403085db09d607bc54740618a4615442b6883d0f6601840f78b9c813f0b0c02d821d0aa2027c0da80ad28d908761cb87510d220f043a489b10a061d3493d8708836b06d40f78db4836b5774581409f8aa2016c04f946d2a3a02b6aee80c4813f016ca8e805b013e07bc2a8856b00b6027c056811383de36fa056c529107a1eccb8b814f2e7602dc7bb883b2402027c0f78551052655dc45c8d71137a0df426d81d0813f14a42a880610f6620f42b78df1166a289c45c865c80c3577445688b91669016e02d82b500b62da410e809f00b60184b66829305c2044c0de8abb198e0ddc1ce836f0aa2159c0da834309d2336466e8cb71e7a1ab40564227829e042210ec05b022633441ce88a484330dbc3d992052a6e06fa0dec37706de1c2c2a881b10ada518cb64883d0f66115c0a186e68227016c0308abb03de32a204fccdb00b7241404f8b57013e016cb668905037a0864089883d1e2a31a210cc905013e06f40308aa7120a12fc4628c48837b027c4828c6681c31c3422b409f81c22f6c070805b2d9a018459f8e2103de15442b6883d0f665cec05b971710764804149814f037a0b0c04f8218837b15442b6883d0f665cec1b5883b037a09d47249615061a365a10ccdd913b604220dec5510ada20f43d99717029638d40b3d2690d820f84329864d123a06f4ae4870481c3016cb6685510ada20f4902883b240206c403082e10e160db4b9f871f02ce2a345e081ef0ce62e741bb946307ba15c413b806301c1059e2a8856d107a044e902836d0e3e1ecc32d405b920a016c5ab805b120a319c02d8905189e2414030805b097e13ac2748aa70226315c61f809124d209bc24b821882275b8462287f9188102a624087ae814f2314623405b80b6029c03080a917c22a445e284e9179a059c5d840a98226016c0538061151a07bc5ce805717ba2f24054895306be1fe45dd4113814e15443e1836d0225016e053821d00ae016c5e4421d814e1544030809f0df5044e5ec8343178102b604889b311e2505a053c061014e02b411381131c4213a459f8e351c9237d40b3c10302cd044e05380ad043a044a123c6e72bb1044e6da8e230226057210ec21d0aa211ac39b84e905c20dac0d882531bd636fc71b809106ee05742b8839f1d0e23c4031824684a7040c25f80a904a615c40bf8727129a223c6c042539ba636ac2498a2a8227223c0898d86848f1c2c1b588491c9e19cc13b80e0844f018405380ad03de2cfc0f78b2d043b12fc2a884e9036a2cd45918b41162a123c1c2857a815b159cb1180ad1dfe38d2056d6230ace12fc0568eff118a381a056cb2d09d22cd402d8b14814f029ca4380ad0206391427584ef1c52379c0b38e18815b02b425f85670eca48e41b58781020608741bb86971c3e383c2738440843b367448a8167892e28aa056c36b0aa238cc1a18e14814f521c04fc1ef08bd01860b380610aa25b3404f856d1076044400380a7015a2db4074c9b9030502b6088890501d2060a053c1110306087403081670aa25b3404f856d1076044400386e5052602a405389b919c5029e2a8856d107a48143d9883b24021c2c4248e4f06de3acc79c85bf015a029c1658227193e32541c28ee727de3a1caec867301de135a113c5510ada20f441d81b106fa5b24a5384570fbe06042ca8262843b044410e800682cf04440c18227013e01842a8946d0222001c05481670aa251b4b66895317b60e242a8946d0ada20ec1b695ab17b9089e1cb80610aa2027c163946d0222001cb248b9c81d3159c10281f4813f04440748061013e2da4088821d0222060c66d8551198e33742748737112e32dc7438f2b1981027e088809f043b060c10288a4813f04440c18061013e49a43c08bdb0aa20444149885d00ae2f744808bbb0982120410e88130433106c21085cb1241059e1638b9c813f018404f96230222060c030855128d21204b6694590f6249a43c08167069a39220b3c55128d21204a2c87b302223ab430e83712a2e25343e0821d0841027eb6694590f661544a3481670222027a0b3c3110222060c0b0c48106e2374a089c2d513dd01864828bed120a2d5c4828c672d9a51643dd88930222001c030890510663ab46278c490c3a13a4a8b8183187e49a43c0821d091e146a054c6c91369027ea19818280b749a4360805b07c101864828b57000e241411382b528da153cb118c6880b7536c48e404d8aa215b441e81b10e160dbc1a184570751011e22f8bf2800f0134003804702e6575c34e96d50601011e0038047009a016c0308b17054e2cd202dc71105ea016a030c047009a001c38882f5120a0a4cba6809f00c215442b6883d0f662cd40548b2f151e235c55e8af9122e5cec1be814f02aa09ea054d74d0e220bd40898a87065e51cc0548a9282271c4417a85510ada2aec41e87b3107648047bb89172e7602dc0899473065e02a45a0411385262bc44588aef029e22e457e8109abb21bb4743406195522a6c030832f155a02a63aa9192813f011cba6804d000e1c4417a8293013e2cd405481130212) (ReplayFast.packedGroup 6 0x106a0b3cb2d058e331a098d5a90f6620f427583911049044e0038c8881f32a34ad48ae28187078c3d294ff14a5029e5258b7a813f06dc254838680b70b8401a400785c2001c01a40478ac22442003c05b0406027c4828007008e07a45ab404780b6001c04f89050226065462c805b000e044c0ca8047018614a407c809f120a319c25f86e9014e316a089c09f120a319402380c3000e03e404f89050a5207a460f88db0fd61ecc902865b14c1011e06180f90a520e7404f890517e22fbc3748046818703e402d81310bce575c418869d0a821c44003839d02e6159c06140f9813e2414003811101f1027e02d8203013d03f64918918815b221c44892010f1605d204fc05b015a027c08981e902ce04c41618b6904aa5b2c1bb855105c205cc25994cb0ce2334c38e81a703b6221a056c1130586044c170805b013e07a407e96cb06ee059c2a884b304aa336c056857103a6069c5b383770aa205ac373833d12ad03f60b3805b013e07bc0b985670e22150434e88312bae030e3b6839709a613447d885d10a1a14642538ebd05fe24743a785ab0cd618ec75280c302f603f44a5411382ce044c04f416785c2016c04f81e90bce06540b382c3039d076e0b589de834f05cc3dd8893034e5aca0e7d6cb06ee15442598255015a15c40e98cdb16d232644a886e72426114a0cac78102e60b541c78195033226d43de94cb035a1b3c34f812f011604a41ab8511005a0ac430b80a282cf0b8402d809f03d207bc2f38a31094a15440b984b3195237441b68167110e2244900878b1af22e741be817583a205ae900870b0362074c0fe86e682cf5cfc4198671226a36aa056d2010fd25b2c056833d19b102b65b58cdf11b6327204fc05b0406001a02dc05b03d2241404f80ad17da0b1c55340ad920a027c02d81eb1861027e02d81e900b622840ed839d0ace016c04f81cf02d607a493481670ed602b40ba8c4b03f505d63c0816b02e907ee2a881fb0ade20f416392050e7a2c8a056c1db073a159c02d809f039e05ac0b3876b24d207a43c08551015a33744dc883b0ade05d40fdc4810c7a5dcca8b87c10dd5076e02d81e900b6027c0b581db02ce22820edc05b013e073c0fd81db114107ee0f596e483b71e0402d816b03f6076c0bac1750a8e56cc0e48347069e031c465891b278206b20fdc1eb00b5076e5838551033615bc41d9201112a374c1c295d90e765da4a488e86839f05ac2a483230d22243c6f197532b4a174c4ae4161928a3752056c5270a46332a04fc05b03d2001a030c9b91075016e482806117da016c056821d00c22da402d80ad02c201840708ca919ba32641b08293013e1fa453840ad815a018466c84eb198d02b60308b690aa2016c294856d107620f490087b3015a1a440b081cf28c615c42b980eb02fe052c6f188af068e0ac415585f32a7606b20e7c05b015a058410e85510a5215b441d8061039e326466a8ca52baa07bc3af8a6901ca2cd43bd904a839f016c0568161043a1544294856d107601840e78caf191e0df44c441cf83de21e43af8a6901ca1414281905d1f2a13c466240ad8aa214a42b6883d0f66018402d80ad28c615cc075814b039e076c16a819528124e0cacc868912a9076e18880610526076c49f8c950506326a0edc311108e1e3446d8cc912ae050a0e7c3610aa214a42b688470f1a525441e87b30ae65bf401b9463012e20ec90085710272018c1bb82e1039e061c3d4859303f6256c44f8956839f0d84423878d11b623a467040ad80b6018405685510a5215b441d88bb0e220b541c782711ff6573c3088cae815b018402d95dd19510186482806116ae241403088f900c22414618805b01c202b207ccc3103de2a9a056c90500c2258c056839d120a01840ed805b0e22159c07c876d0da20b541c782712812231c9c195990d12073c0ff82251f4223ba0ffc2d5032a0e3c18e81ff254200b40248244839f1c4413882d52b324e0c0cc93a3035903e6056890500c2016c07c8c1f2aee315a07cc90518ca0dcc1ce832d07763dbc0e780f9188d073e45c8c48815b241403081cf015a24da0e7c90500c2076c02d81cf04a6098c2a7856d107a1ecc7bb8905071e159c00381ef0eda30a439885450c520c9c11295891859098e4828c6884a7016c030890503b61b440e7c9052bba30c20dac83d08ae050a0b0c71104e2386a04fc52906220ddc53681fb06190186161809f1782027c02d8061173a03863af923880c3148c04f8061015a2e8c2ed8b9f070a3b9ca3996c90d5a2e140bf908c813f154402d809f01c236d40f78a69165a29446ff40e1815a36d204fc52900c2154402d809f01c213a40b081b503de374c6df8da1039e36ac7bb87b10f66480444a883d2bb250c42b7817f0c8620d20e7d2690d221684687862913821f0438241618a521544a2c94690f621ecc24381cf02c236fa0e7c87914d214142818e131f2a381a0dacb41160e06d459a88791eee141428195fa81c30dac294855128da15b441e87b32e765c5c7bb80b70296053c70d80e0836b2c1c5348b2281c315442b6883b240220f40d8829301c207bc0da870d070a115c08441b58aa215b441e87b30d220bcc6bf85a11a1e0df431496c91b8a2704a9040e181c229a458688b50211038659488bd0211027e04f80c5015b07bc003409f80c21544a36809f167a))) (q (ReplayFast.packedGroup 6 0x15aa101c83b2402066c14b80c30ace09c413d82031dfe039a101c27b04e220fc3c3883b2402066c14b80470186001c22683af02ee351c0738db51b9e031443088370cf61ab437b8d7883370a5c65480c3052e515c0ba80470366001c0cd826d1b9e351c6e883650686080c6da426d808e159c0cd876d289a18bc7d581750a8e06cc14d419b8546030c14b945702ea011c0d98007033609b46a38dd11ba6149c2b7848110fa29341b888c91b6909b60cd82a304f6030c14b9457000e20ec41e9201240a53846e98d4713a2374426083650a4e3fb424084891b6a130c6d0419b84f6030c14b945702ea011c13e819b1b6a148c18a8da110fa0ebc2ad89bf0852204cb0884e3101a4b64428419b808e0a8c13d80c3052e515c0ba883b2402538467e887d04da066a151c0c3052e30c214dc00710fa10a401c429785920b0c0ba8aba84f705d48044277a40209d63f4899084e305d443e423d864a1352101ca4d10f9066e38884290a8e06cc2ad83af137e147c42884ab115105d60f48046821f36e40988dd481f737646dd96371a95029e6a08d4b1a920e1447d40478406029c02380eb018603ec0cd81031862154467e838103a61efc3d9823c81f7080c05380470186001c0878ca91862351c6e885512c6e36d407d8b0728d2120424487211b4103ee07d8174821f080c053804701d6030c00387111862351c138810f1b6909c6ad481310f62373c90089351d0e374a065c493019509be1c283811a01089600195a919ed03ee24980fb01fe032c3c183c30952495a101cb9d014f030c2b381f5014e011c07582250406040c2a8837703a61efc90087e904de1ecc29496a702260a8cad4974904e2331c66c85410f6615cc0a585292dfa1a3c14b84d1093e330466e843928f509be3d98f7705723432101c55101d60ddc0e987bf24021fa43e2810304de040c1bb855101d6074c90087e90f7e044c151974904e2080c66c4271945e31e2101c55101d60ddc0e987bf0f6614a4b5381132b5215cc0a58481198e032c254820284df14a43d996fd06ee0d8443f8573035e09bc15c8275000656a4ba482e3068a1c348de8d271a220a5c694418d831a0b6a137c52911cd089602380c302060892053c0c324fa011c08180a6833732a46188551160e066ca3440478186159c02381f484c704c44d1425f866628f212ad6a7053a5c2a0c0cd5709de35320a4c5290ae65bf40a580a5026e021404581a9005a0b6c2548149068e0d3cad041758496043e25c8dbe816f03cc3cb4047821e154402380b7030214a465481751b563ddc3d9883d0ade120c6d082538b9a36fa0bacdbf02ea20e211ecca91eee36aa101c68f226906060238b9c829f065cb92410f818630c4023c0b7000e094c2a8810f014e14a40238c89029e33740c08cc119a2284c2e68c99196e26442418eca830323d4668414f98ee14a42a889d92dfa02940a78cc119a217344be89e3196d053e4b68202808f02dc129810f014e0ddc0a7804704aa0ae46868d191ede284c1928cee829f053c15c8d291a1a3ddc3d8897d1a31053e0ba883905723462087c25306ee154405b8111000e0a4c0a7826306c20b0c64489511982334411e8cdd14263264192899109aa043c3f481810172226a11ec00719120cc443f897d0fd108766ee84bf1be9053e05b814f058607fc66d8a350407092c3028cd083ff1c440fdc4b919a1055671984ef1bd5053e05b8359179104261e1841a816f07ec6da81fb016e04240a784e904de36ac6548dbf018a368425f823d10560b7c6e8414f821207ec51480c3029d04260fd80c31b6a04242748dbf14b63682084ca29000e07fc6da85510ada20f43d98007173a56a46a340b783f6030c05b81551b6a28a40038b9d02121ecc41e8c310aa215bc2408dbf018a0dc4a198dd282ab02dc0fd8a290186001c61885510ada20f43d98155172e080c651415583f628a406180b7029f30c42a8856d107a1ecc0038b9d0213080c10e40b783f636d405b81fb0222030c2748109029e15442758293000e351c65480c506ca56a4b1b87b11ba248043a48dd3070a3a1c12f95d8829f309c3fc8c2c821313a45c987f9173102de14981fb14520444061800704de07fc2a8856d107620f490087b3029e35044e18ca310b25d1c05b814d0211053e0fd8a29000e030c0ff85510ada20f43d9883b240209bc14981112b5231f44c289172e76053c0aa81098212231450b41ff985628dc0ff87b328ae20f44c5426f83f62e72130c52902ae0cc44f8425f912a018c0d8870d0e761ce42f1825f0fbe09bc18682d124c1097e12f82610f3909be0d8870d061a1f7c167818683f7094c2a881fb04c609541618cc1198e56a43d887b3240220f42b8891f02fe33443938cb684c70b0c5b441fb84a607ec13182c3198e0d84ad487b30fd60cc4a4a4263800e356413184e9000e353c52d8d5e84ab001c12a426386ee154400383bb066209561618c8883f7094c0fd82c316ca13a45b38a5b16c107ee0fd819484a7030c47c424586620e7a112c59718010876ad48c7c84073ddc48b8da902ae34fa0ffcb4d181230acb1b8131186a24d461941fb87920ddc2a8835d066208020bec17d036e13220edcac1090e33120e7c529000e2b046628c8d1db615ba0d3ce1319ba1774a344195800e2e0a0bdc7eb132105d604883c30936) (q (ReplayFast.packedGroup 6 0x15445468901091209ec070856f17ba20f4b118cc317b102ee02381eb175a011c00d81eb000e02ec0738607042a2f64074c2090bee0cd488e40e7808e006c0f5975117b502ee02381eb03290076023801b03d6030c0ba801d01762d5c5538c671d5a12fc30e835b189102ee0ba8047003607ac06197510a822d5c5538c6528de1ec477a889518d24ed460f844f18ad00760ba8047003607ac061824b003a2d5c63384bf0a42312200ec01d015f011c2b1801a803b05d402381eb018630fc5ab8aa718d212242a794688037006c00e8cc681532cd45b38edf197d010e5b681db039d0076057801d0036010c00d811280872da40988cd8803b02bc00d8047003a0814668401d803600740898cdd16d2148c1c285512b52038c3d887b302fe480444a883d03a61ce45b1856f01d61ab4321848108f6334200ec0c317da006e02381eb000e006c054801d1ab2010cb668bc128de1eec7108e1f112620b2021c01b003a030c0238c4f0aa2010c5e09469090e15841288dfe8087030c00d8c4f003a388c5e0946f00861ec2054c04703d602a2057c1eb008d02a600d8175008e030c5968c4f178251bc3d892010086280c71196231a21010e4dc8e14803b006c0ba8b2c8037011c0f5801b003a154402180a9015e02ecb1b81311c8902ee00d801d0aa2010c05480af06ca2f6c1a18bd8815f001c5c1946d09d6359a054c01b000e010c00e855102ea02a413186fa81532b9c3c78ae48087006c0ba80470152011c0ba801b003a010c057852301765164b1b87b101d2392205dc04702ea006c00e8043015e2f7405d8fed01d2221a05dc01b17b502be2918007170651643d88183040a26e46b54043803605d40238043015308140c14043800e05d400d801d15c61b8454695a90f6226e459a401d800e030c00d8c0f01862d5cb1b8c668037011c0f580430036011c29180c3000e00740548551015e13ac0988df12d3e20ec5bd81a313722f22057c5510a462f64a2c94690f6612043fd8e3306e2151477a8e46815331940988b56803b2e0c6b38c0f09d60072021c04703d6006c0ba8043167a04c45464043800e2b8a00dc0430a4605d402381eb017602a405780e1090e039c00d80f50325039e2918bc928b21ec490088d481c315443bc946916f5006e3af801b0e561cc431485fb0b4d02a60ba804703d602ec29180c316ae51643d8889518ae081463496110a9e307c05494688177011c0618007154e2b8c59a8205151a2d0448595a8815f03840234043808e07ac12b844104ae030c0038043015e02ec073942b077a1544a368343176102ee05780430a46122422e80c3000e03e42a88b831d062f6a057c04304ae05d40618007015e0dac05d855100fa2b941a18ae68177098c54c40af81862a042a886fa8087095c02180070186353c1b28bad0262319403ec52302ae031a021c175008e02ec13885230912117412b80c3000e09f40d885510ad220ec41e88412402208414b836505361c341c28e872bb2115c07680ef17b2054411b81870f52164c106815900fa0edc057804285371224291845d17b90a5e244845d170509f629180f9891211745ab40bb808e148c0ba80c3000e159c59a80f90eaa16a42a2849d2ee6039482c96c70aa215a441e87b304fa02ec54240f98a465cac2b6883d0f6603e213ed5a9151909c63aa8f031275095e02381eb0186095c0238175000e13a46a78b1504da081461f894d0aa22eb443695a884db2ea446f8e8d1875095e02381eb04ad02ee54c80bb15b9095e02380c304ae09b4138820506ca09f45ee878517b509f629181572c6e031c633427184da05d40c1426d84ae011c0ba80070ebe464c49d801b04da1b143838fe52276138c17381a5219509b6023852301861e64b98856d107a1eccad48bc884af05d402380c3000e095c0c1820515c62e0c6078d6b114635a212bc175008e001c3af83a30712000c15d8ae282eb07bc02340e79aa227dc5d740e38aa2394203ac07500ed031e2a887730ad90316b1692ee8177154429280ba808f0a5c6548007008e0a5c0718175018a0a8c13685250aa205b443e92e3163e0cec1d98b07016a121c2b7883d101e11142128608818b038c14b80c5052e031c071856704da095c003804704e209b414b80c72de605d407180c30ace0e9c6e78c31160e36d400382970aa215b441e8d47107e1e1c3d9883b2402030c33d80e7106e218446c869482a319ec2508151243909e66db83b51b45095e31e876f04f247ba071c29719520a5c061826d02ea038c12b8487160d095e3e382570aa202d454e40e381c60a5c6e842798c4a3742071c00701860a5c1368175008e038c61894570a92149458384870ade20ec41e87d704fa18743998d471ba60a6c3388365059a0c34aea827884fb030c14b804702ea038ca2b826d0a4a21f413e8c31160e121c2b7883d101e20ec44a9201088e10946e98e8712f650c214dd201052e030c5838d791ba65854073427d816a2c1a13dc5510ef21302136c297018e36aa12fc5250ade121c55d42038aba59b419c419b8906273a0c2c3770aa2097a063c047036609c452680c3008e05d414b819b04e209b4583855d04061c4c2a381b308520e1c255827b0cca123c0068185018e268213dd6e5186215446da83151b4109b60cd827104060a5c02380c3089a0ebc0bb8c310aa2) (ReplayFast.packedGroup 6 0xe0419496c91b7e1584357817f094a4bf46b7818082ab14a42a8856d108e1e341b0949511b60ccc69c40e98156078c02b80e9108e1e340aa8c3081d313bc00384fb090603a20aac8db183d02ae03180ab02aa351c02b8007026203fc6da415580ae14a427785510ada211c3c68361015f0cdca4a40ab83c6303c0318057000e04c407f8c4e80c707bc0558df7015637cc2b3876d015602bc00381e300ae14a46d08c3f06c2104437483791b0237d44eb8062815f07bc0558df7015637cc05592370ace1db402b800702aa016c031c9f31b42353c05780631bea3a746ee4155815605360f18c3e815707bc0558e470156078c02b84ef1ba631a42a88377066e0eea055c1ef015500ae2a78529005503162a78529018902ae055814d00ae001c0f1854f049614a46e78c6506c205842b6856f02aa1b0c789819482c320ec47492671b29053605584ef0a9e001c0f180570a5251cc2b6883b107a211c902878d029a05840c2838524ce01346cb418598621ba4633414d80ae14a42a7800703c615b4423878d107a1ecc41d920128e60a4c0888185070a499caec8e87135235e40a68d8d050634e42f38d86830b30c4368818913ae303a055c1ef015506062a084d1099e1332074c6af189102ae0558e470156061402b84ef03c6374c294844901d2069c0268e4881d3112419981590776154463340ab830a015c05581e31b9e092c2948c65030203a4001804702aa12e436140e98302092c2948d2504c2011c0748e1e830306040ca81a28157153c02b852909de15b441d81db03c6000c4d580aa83b713bc294854f0ada211c3c6883d240a06240e7d2171ba106160c28e47000e159c3b68e9d030a039c27784fb108e1e340f18dd300ae0d8422481b1866e0e7a0c2c0070ace1db474e8057030a078c0ca852918ca373c12a8d24832b120c70741858a9e001c2b3876d1d3a015c294811109de078c2b6883b107a1ecc05580e12d92529c02d814d0302351a0a6c89524021c3429481af06ce2164ba381fd012e00dc0a681948157153c2b688470f1a30c40c28035806a303a031c4650a520d842a7870d035e0ccc0c494c313e21354b5087e9015602e40a68063267a07f400941a780b630520d1c54f0a5209542b789711a550606001852904aa011c241805b030106564e486ec832753f4637416183c6015c277921702c2376406e8c6e82c3001c0f180570a5206240b0926718690616224974882c306240b04159ae924824a1d4151949e183a02bc1ef00ad03e6054886a818712b44cc405783d22e7406181e316ae05645ed8e5317b2054402b8bbb01f22dec0ba8483175a080c5e441758a4e1c2c1bb855103620d74b53856f052a20f442387cf240a1e34a9382e52929015e7298bd90aa2015c47a8bc880af2f047f68bc91122080c3f38057190505460f18b57018605645ed8bdd02a20af45bd41518a4e15441ae8151000d05660f18b570186001c0ac85250d5e2eea0acc3770aa20d740038159067e2f6419981850402186c5e4415986ee15445ee815916f609542408299179105662a8835d02a305442b78481020628ac5e44151907623a4933895281f3503400340c39706016c07c815117b6149c00380c317b21ba4a068bdc8187001ca068007170622144a980c301f205445ed83630a4e15445ee88e9179215bc3c08481101228aa0a8cb83000e1abc5dd805b000e030c07a8bdd17921e044048bc90a4a15444dc883b022f15bc2408a2a8227040c13280d50226139409b892101221a1441141138206124c23c40ff8a82131c472869881f3078c5ab40f58e260e5c06194df0a16202430e86310612115490640ef8a6a0862076d1f3051d039e3468e12813f14fc04f40e186ee09ba061c0cd0e8d030607f894e81771aec42d400184e60002054c0c104cd011e1ba859e8087154c782401d8ea63b4200dc71508e5001e0618001008e07ac0ba801b000e2fb42a8801d04be20f43d9886f008614745b4401d80020074660404396d6302c645401b8002011c00d81eb003a030c2a08ef502ea02ec2a88043000e51740548c848177001c5f18b4917d22fcc76f8a94803b038405d801d0036000465b848f0e42336a070c01b000207fa05dc3e50496006c00081fa815f57e408b401d8002011c0f58b688003006c00e8551015e05d400080bb01c251bca3484870f6248040c1845b02fe06640e8837d1b09038605d81750002060c02381eb11062c8a05dc175008e006c000801d015e150477a8551017651a424381a728ba381a05dcb4128ba2cd2000c0af003602ec0708001091e1c8471a40e1803614fc0ba801d015e14a405d80471dea00044b680a52e762cd424c8e36815f02bc00e8551008e07ac0ba80e1151a21745dd40af808e07ac07380af17b5039e00e8047003607ac5ee945d17910386023801b017607ac0008bc8817700742a8801b049605d405d80e101ce2c54a34946d2ee603a625c815481cf038405d80470036030c0739751049607ac10e84b904d9039e0ba8b1501c3038400e80bb02ea006c2a884bf0e321eac59186b30305038600e855101761eac0ba80e1167e006c2a0801d0aa202ec3d58175000e085c5718607003a154405d87ab02ea03a459e40e1803a154405d87ab0036011cba88175167d02ee02381eb175a001c02381eb01762e0c2938175003a))))) (q (q (q (ReplayFast.packedGroup 6 0x35435784930ed604dc089808b0122208c8678288805f00bc02a804d00ae14a40488103092e04dc05296fd0f76224c003826503c6020c63396710c3a0a2c30c841a8107015c2948091000e50343e980830656307a026c00700aa50340f180d3000e002402a81e3009a00bc02b8103281a099429485670ade20f43d996fd014a029c3b5819306f221d4bb486430d5a0abc14492f70e0d029e02b8529000e00240f1804d0ade20f43d9857302965bf4052810304ca1f4c272828d014e0c246f140a7981e211c3c6883d0f6656a44c88c1a805f001c0048055020650342b3802f01aa1abc249853f12da1dac78588230d062562017c00700aa50340f1800900ae12cc017854f2e6202ac50c8a3301fa30946378c15005605ea017c567000e002402a8057020650340f18529014e024424b85cd026e0294b7e87b30fd603143b5802f0dc6303a017cc69066200ba062c0570a5202440818497026e0294b7e87b1112a001ca0681e300121f4c04192910b7a0a1ca8f84790662190c5b18c14814f015c0038265001214a4026856f107a1ecc0158573029600d4633405583c6015461840878f62221caf9857280c70b8c17294dc80ab078c15e8c00809b31242418c3e8057001c3d9920529c600ac2b940358d1e0504269402b909248ec99b40259b4237443ca8db480470d84423878d0489002602b8529000e0134048803500c6002424b940d020604dc0f780a508f2190c6e796fd0f622254a188e46801307bc0038035281a00ac6e98007006a00240268497020611e43218091026e0354011802b00ae018c0128c19113205fca7e87271b8500ae02b8063009a024406e4025a76a15446be8d711aea26e405e40098046015c0318007006a09940268091071e002406e8025031a00ac24080e280571544294856f005620f46a592251bb1009607d80251a8213ac06240258a521ee40874023800e00d4a068007006a0994011804d0122159c02a80e10eda029c04394b9083a125c081847911120092043c057010e018a053c0e100aa018c02b8007006a0134048852913ae295c07580dd014d038602a805700c6013404885670b6203742e68d4281bb0ddc19b8e02810f35ac6a384651a71015602b8063009a024409880551b6a013400380350ace15043b6924b0e5e18c4343849702062562031c1ef03c631940038035281a001c01a81e300c6037461a8087181201340488057186e038460b93b529fa2262070c31b05410376003803503c6021c0318c090ace03d44eb9457186e305c9da889d0fce16c46f88c2a80c7001c01a940d01c2015c0438007006a078c294806301ba002613282a1001216cc09540e1800e00d4a068057000e00d40f1804d012214a43e993dd0105037606e88db184a1ba461140dd8fd21fac44a94fd03264ed4611408783c630c401a8007281a021c02b8131000e00d40f18265009a024429480dd01c20e3c0c6849701c7040c09b82ab04461a8a070c3670b7a24b463784111845037662986e918a1021e0038035281a001c01a833300ae078c02680910a52020e24b81030fa604dc2de80f6806b07bc01a8dcf006a021c0708057010603740268497006a024407180e91c1e391439096371c3d03a61b083810aa214a40d78e450e1602f49008e0300fa074c424829505ca1f7a071c057010603741c0804d006a001c0718d9513221fac71987b30b9a56a470f40e381fe387c071817f0f4e38ca043c035010e038602d8d66810f001c02b804d0122020c06e83811c060c9424b80a9006a14a47238d9513b20984b7e8e1f014a0634043802d0796106a06ec0351a49020e01a80e880870d9c41e936b108d00d60f7805b006a037400180430702015c02685290106350c2e68d4109d6529c33796c881070e04026809100ae001c2b38e03065a053427580e11abe17340418d3281c303846ac414d86c20e0406340e18b9a03fc69a403581ba078c01a40dd83de038406e40c78a52031c36596c881c3013402b8131012201540a9407d910e2244900878b03a610ec42c405586ee01f2021c1ef0085006600c80c28087015c2b3876d00aa0384001805b1a8e14a41b08d6b0aa21ba402382551ad2010c240815f1abd038602a80e1029a015c098804d02a7094c6da414d80ae0134048807c80ab037402a81e3181d037602b8131009a078c62785cd18ad02ae62d85cd18a501f61998e0280c7304c3748c14809b001c031940d009a37cc0f7804d00fa016c6a7407d80ae01f402681110156368403e838100ae0d9c2a8804d0a52037419987ef09aa5a843f3817f01d615bc240952b1bd502ae1b385510a52259c679837701ba0ccc3f584d529865a843d9815280fb0534026c063000e50340f780ab009a373c02b8155009a359c03e8d251c8a58dc0ba8e1f032a0d64719407d80ae05542a8804d00c614a4003807d09d205646ca89910d5e1fbc0ca96b080fb05541bb805706c215440268063000e01f41dd83251b2a056607f8e1e82ab0134074c1e318c9013602680ab85c20152026c4ef00ae078c05580e9009a351c02b852909de15442b6883d240a073a026c5290aa215b4423878d06c252541bb8333009a35a2074cc3118ce10fc0ac8c0e815713bc02b80ab01d205546a3805709de02ac074815500c6015c098852909de15442b6883f0f0e001c67e8d791b6a) (q (ReplayFast.packedGroup 6 0x28ac6df4025800e099402380251b7236bc6d280ed2eb900ae0038001020602a400180430122125c09b80cd1b7e246ca9540258aa214a4431856e8047009400380090002503413285670056001c004800102065034001802f0aa2015c294804700aa15bc6e9883b107a25f4a7e8dc28003000c00380230152000400c8dbe8003001c0118035086a000c017855100ae14a4000811100c2016c1b7870b0aa206bc41d883d24021ecc112838b1d660e0401b81fd03a202dc0e940618d5e374202dc9870ad900d600380230006015c0178009297a124c05396930c3a374c2a88035110e393c6e840238006015c004802300c2020c03e805b040636fa02dc05b01f5020e003800900060cfc6e9807d80c2000c017805700fa1ec46da95a900b6351a03ec9b91b7d018601180258006094a011c003005e1544011804300b6011c01240438086000c0048007067e374a012c0251a8d010e01780030aa2015c29480470ade018402140479b56120c6d04043800636fa011c057001200bc00180230aa2011c67e8dab1ba60e04021920103a205fc4388dbe808f015c004802f0006008c2a88dab008625f46df40438a5220ec2b780bd0906369201ac385240222540e989cd2861008e0038a331b7d000e0178009000e159c001940d0206008c01a80d50d5e124c09b876b0116024408988230fe2032c3198460806b001c0048103281a0ddc02b8529006a024424b8e03026e0294b7e87b1112a010c44292670155010e23c8bbf145900d60218007001250342a88035110a011c03e80e71c9237dc3ca8d6a80fb001c00488850aa2015c13092671ad202f46aa40478aa2015c0038dff1c461fb47104043800e1f4c01ac007281a0a4c02b83610aa214a408880350086039c53781430add010e081829300ae0d842a8852902221c34021811706ee0d840d781b48087381c6f58d8d11d2066a01ac5511b0e37fc6f28e2311d2056a011c0070012000ca068265005e159c011802b81aa1abc249853f0ed6498c08993930511008e0038103281a02a41bb80570a52008c04884971c0604dc05296fd0f62480444a857102fe1e843c1847900f2190c11194311459008e00380090206503413282930aa2015c294811100aa293c011802b008622643f5856f10fe120407383712862357c32182a5010d008e0518e11090637d2001c02f004600d4001804680330064273400380ae002404880c707ca001c3578435022201f40418003091a206c93680992c6e03bc02d8d5f072a080c6b5409987ca1b9427a407d80ae002471080d304c2016c6b44047806a001c011849308521abc017837700ae154403180470132158403e873703a603ac23b407d800e124c00486af00c602a402b85510a52016c70a8d590d8203048b6802d01160ddc117807d1c990266711894d2c6e27946b5404780ae00bc0038009004600d43578063000614a42b3873513b23d3c023876b0ae6212433884bd0b0e3792001c0032c6e3442041c55100ae14a4088856f057a010a031c2bd1a4d00d600380230d5e00bc25996930c3a0d641bb805706c215442948e351c9e062c19880ac8047015c017803500c6008c7088dff2c6e016c6aa402380ae001c01a80230132024400480c706ee154429481af018a034c38580bd010623c410188492ce210dc3ea84b51c29034e72482031c69031e1bb8361018d031639a8082813302646ee8e111bfe58dc27489e51aa9026602d80c480c700bc011803500ae002406985cd1c0e015c004802f006a008c06985cd01220f94259837706c2154429481af1a32018c71a870b162602b405e87bf109259c4701857103a6026414a87d50fbe04f432f84a3060a1e22031c5cd01220ddc02b83610aa206bc71a870b162602f43df8e0300c6074a069ca4f01a6039c0628d5506c215447038a1910e236140bf823c818b0ddc1b08551035e120c6fa8d4f1a0a1c2c58980c481a7034c6868d551c22249c3f4897d1c0d034e2418df51a9e34141d08926818b02f43df87eb03a621fc031c29500c61f7a011c03500ae154429481110ade008c15e80d28047015c00485510a5215bc062883d06ee293c01580231ad100d60048007067e00d4041c057057a020a055c3311ad5020e694800304c2344201ac00700124a4431580dd090202ac19f80350122020c0b8816301f2069423c95450df100d600380090d1e120419f81cb01ce0604254887701f203ac04581710d6e06b401a86ad13da1c14a5090d281bb015c2a8852902225a9c2b7883b107a48043d985712dfa15cc09c8037057a25dc37640d3907a1ecc2b980030086055c68940cb9256277435440c5907620f490087b30ae20bbc2b94043907a1ecc2b9883b240215c4902837706c2154429480431092031425e816a818b0ddc2948043037902ae1bb855100ae0024003929112c228cc318862b0296058c04889c10ae64f5c3d886a3240230e2051c00704ca00242a880570a525a9c2b780eb107620f490087b30ae25bf42b9817f014a052c0d687a1011604d405580a3029102ae28a85070d265c62053c56101aa124c29f9693013e3c2c31680cb11664d0c32889af14120d4491740838d1e150426984d1079612a407c8876805f078c0178c3080ab09943478b770a824a440a0818112621954b4e402f800e002402a8103281a09942b3802f009b) (ReplayFast.packedGroup 6 0x576474386ad0c8605fc075829d26c2049206ac08502061b640c7812b054102de0ca804102da04d40ac813d06c6154c0bc8167057a04c419b827e815b07a40448041030206d40f1819501ea024415e808503de07a400c819102960724a748bb905c2078c0c98111015a18740238103243e24840998478815b154c38583612ce23abc44380ad006e48040fe8226810b07bc0f480b7014e01040c0808900c2011c1ba807d125a03f400c8bb903c6024405481912c6e052c08785cd1432021407f81ad1cb6040448d867104b102de0f78041281a07a40f1809103020224030807d01ea0e140d080a72c6e02dc087897d04ea03fa066d2f7116d01660668058811701fc445408581521cb4045891b095a022c04281ab025e50e44ca956d2c2e0a3200cc0a9026e058c06a8019011607542ce821b031a124c094418d8e5a02142d2859d0c06022c281965107b2063498d844282c7006406a849302c62834a0381ce82c702a409b872d011600640ea80d50b32086c0eb965107b2058c254956d0fe9075e24981370a0604a609486a4826f035424981d7026d073e06a93c90926282450680d5039e118200cc0a90032029a0eac0a901aa07540ebc103036707bc0d941d5892604dc0d4872d10ee5ae20e7d1e52ebd072616c94ea832303a4020838b0a961ecc30e81910fd623fc43f81b3066201f415081c5865603fa0dece7f02e906d60f7806081d301040c04029882a012c1ec4011894a14ec38885550052004435f851f0c2627ec3ba407d81d201f2000c001298d06ce00086808083000402041a7800239620d1c0010759066e000848a832f0004b4541958002318a0c9c0012d01064600095ca831f0004a6a418b8002297a0c4c0011a4106160008a548303000471e417b800239020bac0011c1905b60008bd482d700042794169800213da0b3c001171505960008d7682c300046c9415f800236f20adc0011c5d05660008b5482af000460e4155800230ba0a9c00118bd053600089ca829300046e441438002335a09fc001173504f60008bd6826b00045e9413180022de2092c0011a2d045e0008cfa82270004705410f8002387207fc0011b1d03f60008e3a81f7000463040f78002373207ac0011c7d03be0008e4281db000469140e9800207cc6b1405f80be481a073c3850aa6243444c87bf1e7a0744356892480fb01f46a382c915c5038e2a9887a81c3093c121911081bb45a489e82352329036604d81252c61035e132965b243d034e2e39118819700040f88dca818f14ec3ae857e818b1c5438b8510818317f43ab80c5074a0e3406081f1160d030615e85fd018a03040f88ace818b0b242fe8757138e0e94282838d12fe36fa060c75701820e5c9ce40c18d7250fa05ec0010222347c5e88e3f1c7a31746b196370efe38747058a4d075502de198827e814f07c404ec0011c5502460008c5c811300045e8407d800207c46b14079800207c4020405f8492217a021c099000207b46e381ed008601f2029c73f02ca27ea011c1ed00460004b4640238ede0004b4688a10eda157401184b100a60e5cabe405380860512011c023035206ac04483230086014c2a488a10eda157402f84df27c612ac0e2405f8086228458f80010122059c8918a7680470004021854903ba22840d9805f02da12940118b1f035a01440bf8199123634dc04e81692db615345f28091014e135202fc0890086228402f813f03be0ebc1e2876d028a290440b84ab13cd017e20f80430002017c03c918f201e100c8bb40a78002321a048c001194e0b14582408980021f446e483351a8901e60008d9f058632d202bc8e3023604847e7404383d60004450809103da015c000809100f2010c04481ed1cb22cda044d4331141010e45080430f220d0403cc00103da0244450807900af1b040eb805680f3228402181dd1006156c03c81a50392141426e407989c62282021c0010086029c0f688a101120242021c07903da2284048855d0d8202dc02181a9034a063ca5688c3093a170c02a40b79142024436093d680f3000405381ed0122228403c80898112015e3648e59000207740f68ae1160a2cec5528af5016e0d74a79966700ad02de00081dd03da22845708b0516722cec5528af516420d74a79853100ae5394a93407980f22284a19809080f307744508091036602f403c80b7033206a40d2818f0736230c0e4850703aa02240c8820b131d02de450809103ba02f403c80890d920e6cb928505095a15944664089816e228202bc00115c2015c59c4079832e02245038078817b22845078090808713842878a1f095a010a05bd3d725ce138c8b6898c814f228404880d903ae138a048c1ed014e024402a40a780aa000457980a7114203641328397106e2334b9240ab800230f2053c06100aa028e00094be813307b402a409180021fca043c32d1a75020e2ab851e80fb0004a2140618002371a02dc0010455015e7f68b2a80ab000459b404d8002362a023c0011a3d010e06b801703a900d654688db1679001e32b8397108500060008006805f0e34017865310cd00be132921f27920f42003c4cb000d00ae2f78320804b1af438340238a865a22004cb2d05e22bda001c6c10e0d00060f78009000e159c0008265281a040c02680070002040ca068023000600bc02b856700561dac6e98025092e))) (q (ReplayFast.packedGroup 6 0x3d4b3e86b70f7e1ab43d983ab2b5258140874055801202ac01b807d0eaa0604b1b810f14260272017c05501fa02ac01b807d008e02e407a87550302485c33c889129ae1e2c0a18c0b1d660064052802e8173011c02a8043012200dc03e87352c2a068c3d88c0b00320b140a182652c510156055839d0086024401b807d030a1b943ac80af01ea14d402a80472c2a36443d8945902850156b3e80f105761dfc3df93cf240a19143238e4f109216fc9a086750e95010ea6681e30012011c0f282c100c100de02d80090016016c00481ef00c20b5402a809106ee00dc05c804301ea154caec8e871e7a1cec0bf86ad211a0a74023405580b6015205cc05b00125534074403780b6002401b80e8808755dc04e40379e721efa01ac1eb011100ae02181f4804b009401a802b006e408205ac6790cf63882041c5390852020a00dc72f2496006c4c140ad816602d45b440a383ce0794a7f80550146018204cd4ef08ed01560f381e300a9025e20d8606806f00d41f8902e806b0094015840707de408a015c40b08122692012c5af292610341fb91c08047453c11c80dc800307c40004019803202b40894019822607c41648008801707a4044400980122a9c0f38054801301540f9801900aa2c1c1ae80091682154c0118a8d00162cf419984d5056e26b459a817f0d5a257c596400b80aa002c59f875d00162cfc0118a8d160e006402a802515ee2cd40159777165a189c33893fc8057002c59f801900122d045838b3500462a342a9837702fe06940e889610f7e58e4596402580162cfc0128b771659009602a800b167e14ec0118a8d00122d0400c95a90f624804aec817f2012264c33385a30d8e00ac012400b80462a340058b068047006417080428013006402a8559166a002459e89290d8207b4546814500462cfcb1b87751659008e02a875705660d1c29d80bb01aa492a004cb35160e0ddc00c82e100aa1b940118a8d125a2cfc3a9929b0022002200cc03501722d041c2855300322cf403e8055119e0264546846506c22bdc19b887f056e13543f486ad02fe480444a8b351d0e257c596852f298627c44da8037012e272456740b980aa07cc0f68b07151a032c02a807d03e602e429d8753147e492c3448b35028a035602a8753020a213a065c00b167d02e601a8055019602e459f40cb8a7626ea05cc0b900a9006603e805510522cfc00c8b07017307b40058a8c816f49a423686c10e0e1c0c2e489ae806b2c1c00cc1f300a9002e00c837700161c6402a9637125a2cb459e80b716821564a138af713221fac4868182803314d41b780190f664814759871f014a0a0430e8abb243e0af4567401980fa0ddc005871903761efc3f5801903a200d45a080cb166900d63df837703761c6400587eb003207440bf8899073a02e41ca8739006a2b3c356908d15ed032e0bf929b15ee05dc01a4019873a154c5a081832536494c57b8145003200d2005c53506de01540058b410eae1d6c59e8b071c2e01f406587eb0fc62bdc16a8d831669032e02a800b16821d5c59e85350eb62c1c70b807d06de1ecc9028eb30e3e0a049e58aba80171c6402a800b0ec602e605b8b2d2c6e01f45839009017214b436c87e913562b3a05cc3850aa64f2c44c87bf072a1ce4aec8acf0616221457b40b7816e0152005c735167e01543b38b3d00162cb405bc0e71669002e1b79637277e01f44439205112a002ca018af6815f02bc03081810ebe03f2057c0af1b9e1d746e840af8ec61d8472240ad83e636aa054c49501c5021629c936e807700ec086835508aa187474540598a2614640dc891b09bd006693484670566000c4d783472ad5000604281e903c607bc00c804d000202b40a5809d01521e04101872d02a206b402c891a815b018404481910121000605681e900020134a0682bd026100060f1804d281a02b4000808503de00640208361015e2244449878b0f1a0e7c05b814b031e4e0c10980b8816f0e2c0de40af83c60134a0680ad0002021405780cb016e032c05780ad06c20134a068085003202a4020817502f605840ad853311b61e043f5872d0f6606fc0a582f90452084407c88810059032e05780ad009a50340f7804105960d1c0f086ad019605ec0c4816111b60cb43f487db06f5032e0268085015e02b41b081e3281a00040c78101073d02de1b08f390fd6063c1cf40af815a0d840f1804d010a07bc00c804105aa0e4c0f086cd0da602dc0ba817b017203ec05785332b32397c3f540b98ede22aa05bc8491c9e19c430e82fb0fba1dc2056c04d010a07bc056957702bd02b60f78041009a503408b814902ca057c114832f04421dbc8a8404d810a0b840f481e303de006402080ad009a05340aa813f019603dc0a48bb906de154c05b8165276e1ac444c889d0d6e1ecc90287c5277a091a05bc2d51e7222643df8f3d2862576474386ad0c86057c0bf80eb26c1013605681e903c6006402080b706c201340c580fb02ea03bc0bd853308ca058405787e90fd6480444a92670f663a1c0c481c11cfe03cc05c89c8809b078c0f48085015a02dc1b08195009a054c081815705aa3ce43f581b0809b078c0f480ad016e035402682bd01d9040e46d8101a7961faa026c0ad03c607a404280b701aa0d840ca810105aa063c1cf82b70fd226e402641019e7222643df8f3d2862) (q (ReplayFast.packedGroup 6 0x2d40a080810c6a1d9cb1f407f812202e40ad8265000e007c010804f055a4e4400086071116025c49c807e812f024405c815b04ca001c00f8021009e0ab41a382890c0e0204045d26b000102069c991e51d6e4502027c025140244a2010c0910172056c132801f000e00040888021009e02041a382a927220a2430680492c2e06ac0b182fd02360454345816110ca0f52040c11102b6207405c402184ca022a00fc00700ca000404881110042007c935815b017209942be85790102013c045d07305110206132855709ca035c0b493fa809f099415796c5051100c604e80f920a1007e0008091000e008400f8159006215f450a804f01160202027c10f01fa013a040d0150266408a018c001022200c4040887d09c6022c04b84bb01fa06947f040978afa4072045c11d013a044c82640818afa2852027d01b023a4142010c49102b602e41328140803f001c0488001003e155c935815b01720994010953d068e4e4414484e51b82585c79a86368043008408c903f0042044c08e903a804340fc010811502cd00867e18fc501fa3f2200fc0910172001c00081112b76042c3c19365094a21f2003c001012207b402d8111014a02c4075802101ca007ca0c92a3000e013c240808080bf017c43e404f8162044400081ed00b60084072801f25464b2c028804f02d602d400085570516025c063808a8043024401080db02b5008608880b102d6000405d802101d102061648081186216446e940e991fa12447778e9f01ea009205dc16b013600b412580bb01d105ae02294ee816300040f68111016201140498865003d058e0b1816b2106040c83f416b8186043c83d4163a10241f408290868163000404881110162058c43e857d0062181c28488230b9244a20b1c00102c602c408c857d02c905a623492a5124105968189033021e409a058c091000207b40ad80b90222219423c86550aae059405880b5018e022c30188d12c350596028815c82c702440b1812102b602e40b29081022641ea0b2c16502d241dc080907c82d30274089907482c702447eb815b0172058c7ea816502cf3f4407e8fd282cb0994228814082c7040c7e94161a09e415c099905482bf0b240ac8dcf0cf601f20aec5570d4a4c2c95b415b85920b146544159859236d20abc82f027d05462ef86ef02a1055602388c082a71bd42ef8151827e4db409b414da5be162a0a5c0910592373a0a4c1b9036e2682017c04b005d04b602583d50a6e04b20a3c0b9001105161f285f882870f940b5413f87ca05a209ec3e5077d04de1f283de813b100c04e4135880a0272099c40101390206040809c8263121404e412f89da0272095c3ff013904a61fe809c824b102404e411787f20272089c3f70139043e1fa809c821b0fcc04e410587e20272081c3ef013904061f6809c81ff0fac04e40fd87d2027207dc3e7013903e6206809c818b102c04e40c3880e0272008c7530021009e01380c28053172c01440c1815a1cca05bc829000101760628668800700040f88001125208140a2833f040a000400180c11cc20d244948757028a3bbc04e814100b9000e0008e6106961d5c05b855d0d822adc0018ea70a0a145425284b6818300043ab86c101821c1a07bc3fb013902de0008757016d03d64ba87570c0d03ce1d5924b030503be35d819e81db125442689c681d306dc04140e7895e2482071c53d000103564b4940708c61384215838281971fdc05fc539000102f629b80008177051cb9940ab8aae0002020c0ab1f8100de01b804081730b2415f8cfc812f025c05ac7cb08460272058c09d0c0e1f2a056c53b000102ae090811d2091009621080250139029e2ff809c81470ed404ec0891b4202460f9800081130b24030c0550011016e0f3800080ab07c4000404d83da0002023c5052ee9010e2aa8e6480832a140568b7e806f02c45574035a3ca5d0a017c3d720720f52015c265000d002e03e80b51c8a19f470f40018002002c1648060801700240f1800b000207a4048808901d201840d982c30db2050a005c00100c2002c0e24001806a00040f58089035e1e640c0853506de1c2c00580ff01561d6407e805b00fa0b3490b8679111a224444987d90f16509410381e501220df4a2c8eb30fca050c052825b0511000604e80f5005600bc0f480e900c2078c048800b01fe02244478001028500be0f7802b805e011c00580ff01ea0dfc00480ab005600dc0488553008201840f5808903a61adc3df86b10f6602bc6c892bf0285010600580ff00b64cd413b807c806f002c07f81e503ba018402d808900fa26443f587b3017e56a4087402b801202ac017804701ea002c07f80a30122045402d807d00560e741c481eb01120d9c96895ab13a602ba015c00900b600aa017c02f006e00240788042806f01040f780368087028c048402f805e018401b80410582002201bc0a301ea06040d38009009a050c12e81e900c20d8c048800b01fe0224186815c805f00bc0cb403583de0022017c0f501460e7401781ef0012016c00481810146024414980f500fa07ac04496370efe02f408781d9003100be048800b01fe1c640208009015655c4057400b805e010c00580370055002e00580e900860244017806106ee00dc03e9637125a029c0878a1901f900be0f78035001202ac0218091006e01f401780f100aa) (ReplayFast.packedGroup 6 0x175c303841b0b96014c02e83db0e524c3cb918968802b00540cc80330356106c2e58946806729d4ae486008043071c08584a5000e04040a385d500420f2c0198ed508b617b40cc891b00a65892019c4a50299008625286070299001e07480070066008404b84a52b5a5d9c080824b0c0e112c0d58072812f00cc050862f0c6a041c38880bf00b601540268429020a14642558877022a037c49089fd09c6025c0a040a1806602fc02a804d0142171c2e88633016a3c2c0468d0a814302440748033017e035c0038767014210a408284ab2e9e2832050c63924660552020c0bf0372486a019c089000e024402a861d0042010401996a50c0e012405a86f11b5a09e40ad8db680830084019805b00aa03a4020815908fa053c26f84dd0b8e034c31d81a9015a106c06b8619291225043fe80a082b709342c2415980820532069c5c701a618dc0aac6132add0536b9281a90049041621480bf00aa03a40a78105049600ec28f4105829e10a407a80bf000e0154074881325ce5c943e6847d007617c40cc828500b9010628a80210066001cab786a703520104082808c8067071c0804021800e03a42e78021029a02f4252810b029e1c8c31e90df0c6e4a140b9803306a25cda0a6cbab1a0602b406b40218b9e001c07a87230b5a49344cd86a0801301540108008800f01840489611000d04a62528146820b171c4a340b18162469c8d08105236102c605891bf01fe475a058c0fb0252471a000c0b1000100be017800082970554000412d825a00020a3d365000105060a6800080af015c000413194ce0002076c0ed0001011e0238000815302a4000401180220002090c9a70001047e4b58000823b25bc000411b8a02000200ec01d0001046677e8000822b3a7c000411190ca0002085ca05000104264db8000820f265c0004101aeb6000207aceef000103be758800081d3155400040e78ea60002070c76100010376248800081b31d7400040d78afe0002066c5790001031e2bb8000814f000424885390c5e19fa04bc1a9084102364c0800080bf107c0534043938e0002013c027000101062e88614806b186414885d12231006e0058017892a0002005c001002a584430381f3049615e424880551eba113c00b802b045a442c00d86410016031a00dc38f045a442c132801a802f015400081f3028d00560cc803527ee0054000855b0332010436484e10a3200d42c7893901de1aac539844f24d6013c0668705016a32f402f4015833201043648001008600d400a80170e52023202fc7052b4e0a42027c00103e601540154049812e0022020c03503320004539844f03e60154027804b0092011493580410e8a1d9c015829111e62eac16e40238046038406e404f8c0e00d40cc858f016900d60cc803527ae1b24a958607009d00d60008399008e113c06b82d501b21aac3c9808d006a06ac02f86ff061d036600080470c0e00940d5808c81af0e64282844f009a145c28a855b02fa01540cc809303590106000855b008215fa063d1f123aa043c8fa40c5824a040c07b9014817712f492140b9a2fe00a48b8409982be1d02039c07301323e4407c8e6c813304940618e7280e701cc737408d85aa29d42aa8199011a4e0cacc81f10afa41cc19086cf0a2201242178098816325a446040a58c82472a011c023223d02764298144812f04c400c4085810a044c04e91a4810b409c07e901c810704048e640818afa000203fc06b0b0501ee03d91a7202e044c8cf407b80f6407c07e902880f7027408091be80ef0064098806080eb021400040739f1a03147cc405f8afa02d2020c199063d00ae0ad8008804f00942be8165004e044c08b91ea804f409c8e880f92399007e3058620800f02e4003802b02b5001e020801f020e001c088802710f9010603b80410002155c02f800710e61aec21087c10c9e47e2020c077003e017c00080070dba15540398075020e009c0208932804f023c01389a080e71b7403680730e36175a03bc001092a001a03ac3190385007e00080070222125400f81a92a5621f202fc001000e017c03b849500e901de05c81070002001c02f8111035221f42ab849512364b9c4d3935308ea12ac1e6892080eb06a400f405f8222138c43e404f80da0092020c0010902001c0278109009e120400f804100f615d404d8111266601dc29b811100bd01060278481003e04440328041000214dc05c80770216041c3c1805e809f120400f811f0242001c027804100ea01fa02bc8fd0106039c74f404f8172120400f809b009e04440ad80db0102015c01640818902042c00f404f800e1204027807b011e046c08880b902b2020402b88fc810341bc0d59063097612f4835836920e101ee00081ed000e044400f807b0081013e00081ed023e048424080070222013c00f807500f601fe11d8fbe80f74b2c02889a680ef052c164832f1af1013e003808f022202e402795bb1342015e013887c809f00040f680d9000e023c240804e80430b24618401f80ae008400f823b1f9a046c7fe404f82220572010c00103da00842f9847880430004088953b263600842e1401f822201ec2e18001000e07b400f8077004300540ae401f80f6015c08c81210482419a003c01f000e00842e1804f2c020092027c007003e02440ad8021009e02e413282ad068e0e5c9c8828900fe)))) (q (q (ReplayFast.packedGroup 6 0x186406480ca8027001402a804b035600bc0d581a9000a116c0148001001e004c015801f2e4a12ac2718413000e052c019916321c245842dc80690bbe006c09b880710aa0cbc0a240338066457487180370b0216242f29167259e4b643729169027e0bac25e83b8806f006c387880524da0cbc09f40338dea177c09f882710324aa442a813700d243942dc81448057429c84a90a900d2054c087401f802606a400297250956141422d89c509c606ac048800b0d5628e436b84131342001c0a5801f270659743998766803f17647d8861901920352009c00f0352015400297250956146428b84e30d5a116c01489c5009606ac02d8a0b00e224bca9f831701264e3401683030daa584413580952cae0c0400f80130dea177c09f8827255204dc034802b049e43642dd80328057093c84940138026433485186f305d2304450d8d6c8027004c86b913d00d204e4379815680270b9c009910100471bcc25e8d5a803f007c87c90c32272004e03481390025007e00f824f2141007e2ef801b049e435200dc069006d003e00080050352116c01481ab001e006c8a590ad21ce45f48c7892f027201a42ef8303003d006e0d48005138a003c4d0809500025c9428c845b0052138c1d981ab003602e48a690af21d2282c497813900d244741818013a67a07dc01e8012803706a400289c5001e268400097250956146428b84e308b606ac00d91472156282c497953f062e445cb08826b2cae0c048c186ef097a0bb46ad401b83520154002800f0826001c4e289a10002116c0d580910bbe006c497830300460da430a85b70056462c87590b10e1e01a498a402b8bbe05440348033212d008e209802a8037104c86e914900d205448a78369086a066a007c001000a06a422d8029001624bc8a59147021e4532000c1a9000a116c014800f003608ec0008103021e047c8cb40018476006c2f4806b001e07e40d48055000a116c01489c50356024420989a1026e001c400880524da050c011800121d1008e0358413043e00a40a8802b06d21864011402b8056032a000c095005242bc09c84bd0b26465401e8369000200fc88e4049800a015402581ab005d006e0028055009606ac00d802f805e53bc088401b8036003c00281a908b600a44e281ab082626840038049048643ca024c095082607e422d802900ce0c1c12190bb02724cf40ab87a90de6164c8e7803d06d20004896803f81923ec200dc00f0352015400289c508b60ecc0d58091215602e42f0801b0826268400391810b7200cc8c18369000200ae064802a806712f4377809d0285006e8f28239222d003e02a8005001e45f402580e90036024c03780290486471a00dc2431da5003e00281a908b600a400790e7048643e2007c0050352116c01485e900d606ac00783e3060e087c40292eb030e04e4237400f800a06a422d8029047e463a002c1a9006601fc00780810036001401f807501fe43fc1838049231d01d60d480330036001403a830721e101d6019917c807f001400d800f010201fc01981a9035627144d08095007e43c4183917c807f07e403585e9026e200401f830721fd00fe85690e7007e04e42c94005801e0204002803322c9006e0078081000a00cc8b2800f010200cc0d490ff001e020403f81ab0252006c00580f50032028c6c34049819e138a00dc06703f2003c03f8033035206ac20b89c51342025400d90ad0486430a00dc03f117d003e0d49515000e0014019805500ea006c0468049001e461a00dc1a9003629740a5401b8bd606a43038947011e5c94271952b0b36052c28285170e7e11c432c400fa2b6090c8eb400583520014434952b0352006c4974005835606a4497819d0016268404a8149060601fc0198005218e464487d84e3239217d403480c2800b06a449781ab033a002c4d08149060601c403f803302520134048805509c65c94b0886ad2a7e17d418b83130d9e127c28b800f000a45f485680690bca00de09c801fa5e204da007c26b00564a5c11980990c8243f2002c26b012a01c4002806900564a5c11980990149001618180c32172179409b8801100a49243e492eb030e003c002813b01a642842e2910f027a10d42958037219213149d0881f0b9e198400f90c4806f428433882e90602083c13980e5006e410a069c9790832020486540c3807e04e40c387a925d61e8c2c98805046216340fb8137225632f48e5407f806606a40d5917521de42dc09c80d300fe24bc00591a1018601a48d981870bca4bac4028136818701fc43480c280ff06a4019917501a606ac85b90ef0272454c033818725d6201403f91a081a743bc1818307125e454a061c5b5023600ce019808d035200ccb92850509c602440748417000e035c37e937101861d140608766818700cc20b81a909c65c9428280e901ae1bf428a84ab259e55ba019c1a909c6033c0698081002b00cc0618014806700cc08180f72345034e0d497250a0a03a406b807380e6025c09991d0812f03fc07e91ea80e7469408d805d821e46da029d05d20961bd482f4033a35203f48e040158162043c099919e801b00ccae48015001a5204006800701d213749a980470ece03049cf956e801b4d5427181a90c0e03a426e84ab26a60032019c015004205bc003804d01d201540d581a52e4a052c27185050a2a146425585ed259e) (q (ReplayFast.packedGroup 5 0x25c050805714b6017c024873f0131007606d83c70115003601b8635005e0f1c21480a72432037404b800100b20114006801c8027004c04b40378dca000a018c031026a416a007c4a5017a3b54b92803700a2003a01ac1090086005c07a80352001000e02d8002802302b407381070086004204dc7130e221d9a02ac0550f690186068806081330154401409780aa0eaa04ac0550305024e05585c0811f5384030408d94860182042d50d00c1020e02a96ce80ff0154a69407b80aa506203cc51d00c101d602a8f5c80cb0194030407381e20182038c0b300c101be091806080d70b040304067802e00a2001c0610592024402a804d1b9e019c00c806b1ba6000c43e406b80c22e746188735070a154c01280ad016e036403e804318161ddc0024067809a2e7461880bf1b9e037407a8119015e04746e940138042004c0408066804b01846e88b9d1ba600946184069933e0182012c77f00370184068851d13a2374c618861f0c461ec43dd8553070a2254449873b0e721924424401581ba01a40128c7f0116015400d8014804b02fc06e81190c0e0092034c02f01de5bfc013805501de044408a809b00da195c0714067815604c4002400d8122003202fc0bf0ef9017600b87fe802b106400a4057802e55ba025c0dd1e15012606e87ac807302b4925401d815a00e2008c0110006181c000801d00bd011600b8420808306a4002403f80a209a2019c385015100ae1b0803e800b0154019802b000a0102019c055005600cc0d5804701ea04b2019c02b1286033400080f2805700ac0198045206247ac08b91cc808b00cc0b280f902264742019c02900aa010422d80328083024443e4037802a020401b808100e500fe1b78dd0802700fc0b880e9002500fe0748129079e004e0098774806f00dc8e6403d8122015443e4037812e00da01dc001016900de02e91b48067172c06e83d2805f02fc06e936e805700ac0179027020640b2017c12502264712015d1dd206204348e64029810a46d40419030804702ac06b401f8102001c00f85c7018e020423e863700f20eaa00fc081002a23ac0134015802a02c200dc24b0036016c02280bf02224dbc03692d70b8e00ec02b401b80f6031403d801b203203ec810401b80f6043409591a0802703a448d84d90081003e074891b09b206e490740018352001422d89c5001e004c02484131342001c00d80012256093c7694001800a06a422d8049082627144d080070036004c00780012e4a12ac28c85170052138c0d5801f125e54fc18b961104d6595c1808023225a427489786f50175008e12790bb239e0b9c011401fa2b2093c884401b9f62) (ReplayFast.packedGroup 4 0x640dd82930036018490b861d00fa099400a4005812200140008011003201c4040800f0082020401c801308b200a2009c08120b9003e001803701021c44097803d1b6a181c0078052802300dc0568023003e030401e8607000e0a7c01d4005800200f4056804301c2005c08380331ba50006000800500220152000c095000200141bb801324a6007c001826503760064046833300fa005603f940e80270014035800306ee018c29a8e1700fa55dc001801919de0cb40464007806e0082000c037000a072c00b80950002008400380450242103c3ee85cb13f62184041805c800b00dc1ce80130ece0054900801d2bb23a1c0bf80eb01da001200ec037003a0e740098767004e025400b804701da00040938121029e00fc01a4027806e000c1ce8e23002a48043b3837700ee0014097817f23ba07440d484fd012a019c8c9882500165bac043401d806e0e740098767021202540008607004d00563d880850031004e001871100260cb41998019010a1ec403e801500d20a846cc4015937200f2009c377011a0062006c0f5012200dc04d80bf001a005431a9219005e01240098964802b00dc0068767002a007408a8015017e012c4d780650125007601b809f01b603240168607022201b4013400d806e10a406e809b017e072c0068767003a))) (q (ReplayFast.packedGroup 2 0x6ec0e58091001e04bc04a8019001600446da8025004201d49294011803237446da8d7919fa01e41be80730f62480421981cc801f00dc006809100ee001400081bb0396006429980711ba201e43d887b70f7648043cf88111126003c67e8073011e01bc27f84450c0e0ecc09a803100f6421a007c0031ba2) (q (ReplayFast.packedGroup 1 0x22000c001009a02440448b9c8003013c0488003001a0014005801700023744015801900f21eec44993bf1b6a001c04a400b806e000c00680050002) (ReplayFast.packedGroup 0 0x48800100b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38886 : (runProg 6 (evenMask 217) (s38886,get4 s38886 0) p38886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h24 h43 h56 h64 h76 h80 h92 h94 h99 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z6812,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4587,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R (R Z5231 u56 56) u120 120),Z1832,Z1832⟩,⟨(R (R Z2676 u84 84) u120 120),Z5799,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u20 Z160 20),Z3861,(R Z7145 u108 108),(R u20 Z160 20)⟩,⟨(R u24 Z1111 24),Z4751,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2030,Z5434,Z2030,Z2030⟩,⟨Z2973,Z6020,Z2973,Z2973⟩⟩,⟨⟨Z334,(R (R Z4173 u56 56) u120 120),Z7385,Z334⟩,⟨(R (R Z1359 u92 92) u94 94),Z4850,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2312 45),Z5541,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3099 u108 108),Z6392,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z524,Z4412,(R (R Z7700 u92 92) u99 99),Z524⟩,⟨(R u29 Z1567 29),(R Z5121 u43 43),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),(R (R Z5668 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R Z6595 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R (R Z6849 u99 99) u108 108),(R u65 Z25 65)⟩,⟨(R u20 Z941 20),Z4616,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5255,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2743,(R (R Z5848 u56 56) u120 120),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),Z3979,(R Z7208 u108 108),(R u65 Z233 65)⟩,⟨Z1186,Z4775,Z1186,Z1186⟩,⟨(R u45 Z2090 45),Z5455,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2993,(R Z6074 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u24 Z372 24),Z4220,(R (R Z7521 u64 64) u92 92),(R u24 Z372 24)⟩,⟨(R Z1410 u92 92),Z4871,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,Z5579,Z2329,Z2329⟩,⟨Z3183,Z6444,Z3183,Z3183⟩⟩,⟨⟨Z557,Z4476,(R (R Z7734 u99 99) u108 108),Z557⟩,⟨(R u80 Z1642 80),Z5146,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),(R (R Z5713 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3412,(R (R Z6650 u64 64) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R Z6900 u64 64),(R u1 Z45 1)⟩,⟨(R u20 Z997 20),(R Z4675 u43 43),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1940,Z5274,Z1940,Z1940⟩,⟨(R Z2786 u120 120),Z5866,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z276,Z4016,Z7269,Z276⟩,⟨(R u24 Z1209 24),Z4812,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2157,(R (R Z5477 u56 56) u120 120),Z2157,Z2157⟩,⟨Z3031,(R Z6192 u92 92),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z440 65),Z4331,Z7559,(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),(R (R Z4900 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),Z5601,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3244,(R Z6522 u92 92),Z3244,Z3244⟩⟩,⟨⟨(R Z695 u16 16),Z4520,(R Z7770 u99 99),(R Z695 u16 16)⟩,⟨Z1737,(R (R Z5174 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2528 49),(R Z5740 u43 43),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z6720 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,Z7029,(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),Z4707,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1973,Z5305,Z1973,Z1973⟩,⟨Z2916,Z5990,Z2916,Z2916⟩⟩,⟨⟨Z295,Z4044,(R Z7325 u108 108),Z295⟩,⟨Z1307,Z4833,Z1307,Z1307⟩,⟨(R Z2238 u108 108),Z5507,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3050,Z6274,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z488 76),Z4372,(R Z7612 u108 108),(R u76 Z488 76)⟩,⟨(R u29 Z1503 29),Z5092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5642 u43 43),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3306,Z6550,Z3306,Z3306⟩⟩,⟨⟨(R u80 Z806 80),Z4549,(R Z7807 u64 64),(R u80 Z806 80)⟩,⟨(R Z1789 u43 43),Z5192,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u49 Z2579 49),Z5759,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,(R Z6755 u99 99),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R (R Z6830 u92 92) u99 99),(R u1 Z9 1)⟩,⟨(R u20 Z894 20),Z4596,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1836,Z5236,Z1836,Z1836⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z5806 u43 43),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3874,(R (R Z7157 u64 64) u108 108),(R u76 Z176 76)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4757,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2048,(R (R Z5439 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2979,(R Z6028 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z344 103),Z4180,(R Z7492 u99 99),(R u103 Z344 103)⟩,⟨Z1369,Z4856,Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z5552,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6408 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z537 u12 12) u43 43),Z4428,(R Z7706 u92 92),(R (R Z537 u12 12) u43 43)⟩,⟨(R u93 Z1581 93),(R Z5132 u43 43),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z5690,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3334,(R (R Z6599 u64 64) u99 99),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R Z6856 u108 108),(R u65 Z29 65)⟩,⟨(R Z983 u84 84),(R Z4651 u43 43),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5259,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,Z5852,Z2768,Z2768⟩⟩,⟨⟨Z255,Z3990,Z7221,Z255⟩,⟨Z1194,Z4781,Z1194,Z1194⟩,⟨(R u109 Z2116 109),(R (R Z5460 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,Z6084,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z384 80),(R Z4232 u43 43),(R Z7531 u99 99),(R u80 Z384 80)⟩,⟨Z1417,Z4875,Z1417,Z1417⟩,⟨(R u45 Z2333 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3201,(R (R Z6498 u92 92) u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4497 u56 56) u120 120),Z7742,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5151 u43 43),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z5718,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,Z6656,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R Z6984 u92 92),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z4683 u43 43),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1954,(R (R Z5281 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z5871 u56 56) u120 120),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z283,(R Z4028 u43 43),(R Z7275 u108 108),Z283⟩,⟨(R u24 (R u20 Z1218 20) 24),Z4816,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2180,Z5491,Z2180,Z2180⟩,⟨Z3035,(R Z6207 u108 108),Z3035,Z3035⟩⟩,⟨⟨Z455,Z4343,(R Z7580 u92 92),Z455⟩,⟨(R u93 Z1490 93),Z5058,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z5605,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3259,(R (R Z6530 u64 64) u92 92),Z3259,Z3259⟩⟩,⟨⟨(R Z722 u94 94),(R Z4531 u43 43),(R (R Z7778 u99 99) u108 108),(R Z722 u94 94)⟩,⟨Z1752,(R (R (R Z5179 u43 43) u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2550 113),Z5744,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R Z6724 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z7106 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2006 103),(R (R Z5309 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2933 113),(R Z5995 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z299,Z4132,(R Z7347 u92 92),Z299⟩,⟨Z1322,Z4837,Z1322,Z1322⟩,⟨Z2253,Z5521,Z2253,Z2253⟩,⟨Z3056,(R Z6360 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u76 Z496 76),Z4384,Z7620,(R u76 Z496 76)⟩,⟨(R u29 Z1507 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),(R (R Z5648 u56 56) u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3313,Z6563,Z3313,Z3313⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4556,(R Z7816 u64 64),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1820,Z5213,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z5773,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,(R Z6795 u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R Z6836 u92 92),(R u1 Z16 1)⟩,⟨Z926,Z4603,Z926,Z926⟩,⟨Z1856,Z5244,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R (R Z5812 u56 56) u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3878,(R Z7169 u64 64),(R u76 Z185 76)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4766,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u103 Z2058 103),Z5444,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2985,Z6048,Z2985,Z2985⟩⟩,⟨⟨Z353,Z4196,Z7498,Z353⟩,⟨Z1383,Z4861,Z1383,Z1383⟩,⟨(R u109 Z2320 109),(R (R Z5568 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6418,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4447 u43 43),(R (R Z7714 u92 92) u108 108),(R u76 Z544 76)⟩,⟨(R u93 Z1591 93),Z5136,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2500 49),Z5699,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3351,Z6606,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z6868 u64 64) u108 108),(R u1 Z36 1)⟩,⟨Z988,(R (R Z4659 u56 56) u120 120),Z988,Z988⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5264 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,(R Z5856 u43 43),Z2778,Z2778⟩⟩,⟨⟨Z261,Z4001,(R Z7245 u92 92),Z261⟩,⟨(R Z1198 u88 88),Z4801,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,Z5464,Z2133,Z2133⟩,⟨Z3006,(R Z6126 u92 92),Z3006,Z3006⟩⟩,⟨⟨Z392,(R (R Z4240 u56 56) u120 120),(R (R Z7538 u64 64) u99 99),Z392⟩,⟨(R u20 Z1424 20),Z4887,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2337 45),Z5588,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u94 94),(R (R Z6506 u92 92) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4507,(R Z7748 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5155,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z5724,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,(R Z6670 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,Z6995,(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R Z4691 u43 43),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1963,Z5296,Z1963,Z1963⟩,⟨(R u103 Z2830 103),Z5964,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z287,(R (R Z4034 u56 56) u120 120),(R Z7286 u64 64),Z287⟩,⟨(R u29 Z1261 29),Z4823,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2185 u108 108),(R (R (R Z5495 u43 43) u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3042,Z6224,Z3042,Z3042⟩⟩,⟨⟨Z469,(R (R Z4353 u56 56) u120 120),(R (R Z7587 u64 64) u92 92),Z469⟩,⟨(R u93 Z1494 93),Z5066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z5614,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3291,(R Z6535 u99 99),Z3291,Z3291⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4537 u56 56) u120 120),(R (R Z7786 u64 64) u99 99),(R Z747 u16 16)⟩,⟨Z1757,(R (R Z5183 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2554 113),(R (R Z5748 u56 56) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3553,Z6738,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3845,(R Z7125 u92 92),(R u65 Z117 65)⟩,⟨Z1091,(R (R Z4718 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u103 Z2019 103),Z5419,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2946,(R Z6004 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z308,Z4147,(R (R Z7363 u99 99) u108 108),Z308⟩,⟨Z1330,Z4842,Z1330,Z1330⟩,⟨(R Z2263 u43 43),Z5529,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3067,(R Z6367 u99 99),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z500 76),(R Z4397 u43 43),(R (R Z7688 u92 92) u99 99),(R u76 Z500 76)⟩,⟨Z1553,Z5104,Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),Z5654,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,(R Z6572 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4568 u43 43),(R (R Z7831 u64 64) u108 108),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1824,Z5220,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z5782,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,Z6800,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z6841 u108 108),(R u65 Z21 65)⟩,⟨(R Z932 u84 84),(R (R Z4608 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5248,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2720 113),(R Z5841 u43 43),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3882,Z7202,(R u1 Z207 1)⟩,⟨(R u24 Z1155 24),Z4771,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2067,(R (R Z5450 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2989,Z6062,Z2989,Z2989⟩⟩,⟨⟨(R u24 Z359 24),Z4211,(R Z7514 u92 92),(R u24 Z359 24)⟩,⟨Z1406,Z4866,Z1406,Z1406⟩,⟨(R u109 Z2324 109),(R (R (R Z5573 u43 43) u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6426,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z548 76),Z4463,(R Z7725 u92 92),(R u76 Z548 76)⟩,⟨(R u93 Z1595 93),(R Z5142 u43 43),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),(R (R Z5704 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R Z6630 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z6882 u64 64),(R u1 Z41 1)⟩,⟨(R u20 Z993 20),Z4667,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1928,Z5270,Z1928,Z1928⟩,⟨(R Z2782 u120 120),(R Z5861 u43 43),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z265,Z4011,(R (R Z7258 u99 99) u108 108),Z265⟩,⟨(R u24 Z1203 24),Z4806,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2150,Z5470,Z2150,Z2150⟩,⟨Z3026,(R Z6168 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u1 Z408 1),Z4248,(R Z7546 u108 108),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z4896,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),(R Z6514 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4515,Z7761,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1733,Z5160,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z5736,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z6684,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3813,(R Z7015 u64 64),Z87⟩,⟨(R u20 Z1009 20),(R (R Z4695 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1968,(R Z5300 u43 43),Z1968,Z1968⟩,⟨(R Z2835 u120 120),Z5978,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z291,Z4039,Z7317,Z291⟩,⟨(R u93 Z1287 93),Z4827,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,(R (R Z5503 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3046,(R Z6252 u92 92),Z3046,Z3046⟩⟩,⟨⟨Z479,Z4360,(R Z7599 u99 99),Z479⟩,⟨(R u93 Z1498 93),Z5070,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3297,(R Z6542 u108 108),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z758 80),Z4543,(R Z7798 u108 108),(R u80 Z758 80)⟩,⟨Z1762,(R (R Z5187 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z5752,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R Z6747 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3855,(R Z7136 u64 64),(R Z139 u99 99)⟩,⟨Z1102,Z4724,Z1102,Z1102⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5429,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2959,Z6012,Z2959,Z2959⟩⟩,⟨⟨Z329,Z4164,(R Z7377 u108 108),Z329⟩,⟨(R (R Z1354 u92 92) u94 94),Z4846,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2268 u12 12),(R Z5536 u43 43),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3079,Z6380,Z3079,Z3079⟩⟩,⟨⟨Z504,(R (R Z4406 u56 56) u120 120),(R Z7694 u92 92),Z504⟩,⟨(R u29 Z1557 29),Z5110,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),(R (R Z5659 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3321,(R Z6580 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4579,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z5225,Z1828,Z1828⟩,⟨(R Z2649 u56 56),Z5786,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3635,Z6808,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z6815,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z5232,Z1833,Z1833⟩,⟨(R (R Z2677 u84 84) u120 120),Z5800,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z163 u12 12),Z3866,Z7146,(R Z163 u12 12)⟩,⟨Z1114,Z4753,Z1114,Z1114⟩,⟨Z2041,Z5436,Z2041,Z2041⟩,⟨Z2975,Z6022,Z2975,Z2975⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4174 u56 56) u120 120),Z7390,(R u103 Z336 103)⟩,⟨Z1360,Z4852,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z5545 u43 43),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6396,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z529,Z4423,(R (R Z7702 u92 92) u99 99),Z529⟩,⟨(R u29 Z1568 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z5669,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R Z6596 u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z6850 u99 99),(R u65 Z26 65)⟩,⟨Z979,Z4619,Z979,Z979⟩,⟨(R Z1870 u108 108),Z5256,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2751,(R (R Z5849 u56 56) u120 120),Z2751,Z2751⟩⟩,⟨⟨Z244,Z3983,Z7209,Z244⟩,⟨Z1190,Z4777,Z1190,Z1190⟩,⟨(R Z2107 u43 43),Z5457,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2994,Z6078,Z2994,Z2994⟩⟩,⟨⟨(R Z375 u16 16),Z4227,(R Z7522 u99 99),(R Z375 u16 16)⟩,⟨(R Z1411 u92 92),(R (R Z4872 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),Z5580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z6448 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z564,Z4487,(R Z7735 u99 99),Z564⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5147,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2511 113),Z5714,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,(R (R Z6651 u64 64) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z61,Z3762,(R Z6910 u108 108),Z61⟩,⟨(R u20 Z998 20),(R Z4676 u43 43),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1943,Z5275,Z1943,Z1943⟩,⟨Z2787,Z5868,Z2787,Z2787⟩⟩,⟨⟨Z277,Z4023,(R Z7272 u108 108),Z277⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4813,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2158,Z5479,Z2158,Z2158⟩,⟨Z3032,Z6196,Z3032,Z3032⟩⟩,⟨⟨(R u65 Z441 65),Z4333,(R Z7565 u64 64),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),Z4901,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R Z5602 u43 43),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3245,(R Z6524 u92 92),Z3245,Z3245⟩⟩,⟨⟨(R u80 Z708 80),Z4525,(R Z7771 u99 99),(R u80 Z708 80)⟩,⟨Z1749,Z5175,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z5741 u43 43),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,Z6721,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3821,(R Z7042 u92 92),(R u1 Z99 1)⟩,⟨Z1065,Z4708,Z1065,Z1065⟩,⟨Z1974,Z5306,Z1974,Z1974⟩,⟨(R u113 Z2921 113),Z5991,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z296,Z4047,Z7326,Z296⟩,⟨Z1310,(R (R Z4834 u56 56) u120 120),Z1310,Z1310⟩,⟨(R (R Z2239 u99 99) u108 108),Z5508,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3051,Z6286,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z489 76),Z4373,(R Z7613 u108 108),(R u76 Z489 76)⟩,⟨(R u29 Z1504 29),Z5093,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5643 u56 56) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3309,Z6552,Z3309,Z3309⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4551,Z7809,(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1791 u39 39) u43 43),Z5209,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u49 Z2586 49),(R Z5768 u43 43),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3595,Z6766,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R Z6831 u92 92),(R u1 Z11 1)⟩,⟨(R u20 Z897 20),(R Z4598 u43 43),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1837,Z5237,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3875,(R Z7162 u64 64),(R u76 Z178 76)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4761,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5441,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2982,Z6030,Z2982,Z2982⟩⟩,⟨⟨(R u103 Z345 103),Z4184,Z7493,(R u103 Z345 103)⟩,⟨Z1370,Z4857,Z1370,Z1370⟩,⟨(R u109 Z2317 109),(R Z5553 u43 43),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6410,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z538 u43 43),Z4432,(R Z7709 u92 92),(R Z538 u43 43)⟩,⟨(R u93 Z1582 93),Z5133,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R Z5693 u43 43),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,(R (R Z6600 u64 64) u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z6857,(R u65 Z30 65)⟩,⟨(R Z984 u84 84),(R Z4652 u43 43),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1905 109),Z5261,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R (R (R Z5853 u43 43) u56 56) u120 120),Z2769,Z2769⟩⟩,⟨⟨Z256,Z3994,(R (R Z7239 u92 92) u99 99),Z256⟩,⟨(R Z1195 u88 88),Z4782,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z5461,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2998,Z6090,Z2998,Z2998⟩⟩,⟨⟨Z386,Z4236,(R (R Z7532 u99 99) u108 108),Z386⟩,⟨(R u20 Z1418 20),Z4884,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2334 45),Z5584,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3205,(R (R Z6500 u92 92) u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4498 u56 56) u120 120),Z7743,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z5721 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3425,Z6658,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R (R Z6991 u64 64) u92 92),(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z4684 u43 43),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1956,Z5282,Z1956,Z1956⟩,⟨(R u103 Z2827 103),Z5954,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z284,Z4031,(R (R Z7277 u64 64) u108 108),Z284⟩,⟨Z1254,Z4817,Z1254,Z1254⟩,⟨Z2182,Z5492,Z2182,Z2182⟩,⟨Z3037,Z6210,Z3037,Z3037⟩⟩,⟨⟨Z459,Z4344,(R (R Z7581 u92 92) u108 108),Z459⟩,⟨(R u93 Z1491 93),Z5059,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2381,Z5607,Z2381,Z2381⟩,⟨Z3260,(R (R Z6532 u64 64) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z724,Z4533,(R (R Z7779 u99 99) u108 108),Z724⟩,⟨Z1753,(R Z5180 u43 43),Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z5745,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z6730 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3833,(R Z7118 u92 92),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2007 103),Z5310,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2934 113),(R Z5996 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,Z4135,(R Z7350 u92 92),Z300⟩,⟨Z1323,Z4838,Z1323,Z1323⟩,⟨Z2254,Z5525,Z2254,Z2254⟩,⟨Z3060,Z6362,Z3060,Z3060⟩⟩,⟨⟨(R u76 Z497 76),Z4387,(R Z7622 u64 64),(R u76 Z497 76)⟩,⟨(R u29 Z1508 29),Z5100,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R (R Z5649 u56 56) u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3314 u120 120),(R Z6566 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4563,(R (R Z7822 u64 64) u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1821,Z5215,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R (R Z5775 u43 43) u56 56) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z6796,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3679,(R (R Z6838 u64 64) u92 92),(R u1 Z18 1)⟩,⟨Z927,Z4604,Z927,Z927⟩,⟨Z1857,Z5245,Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R (R Z5813 u56 56) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3879,Z7174,(R Z190 u84 84)⟩,⟨Z1148,Z4767,Z1148,Z1148⟩,⟨(R u103 Z2060 103),Z5445,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2986,Z6050,Z2986,Z2986⟩⟩,⟨⟨Z354,Z4197,(R Z7500 u64 64),Z354⟩,⟨Z1401,(R Z4862 u43 43),Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z5570,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6420,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),Z4452,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u76 Z545 76)⟩,⟨(R u93 Z1592 93),Z5138,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),Z5700,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3352,Z6608,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z6873 u64 64),(R u1 Z38 1)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z4660 u56 56) u120 120),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u109 Z1917 109),Z5265,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R (R (R Z5857 u43 43) u56 56) u120 120),Z2779,Z2779⟩⟩,⟨⟨Z262,Z4004,(R (R Z7247 u64 64) u92 92),Z262⟩,⟨(R Z1199 u88 88),Z4802,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z5466,Z2136,Z2136⟩,⟨Z3012,Z6146,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z394 80),Z4243,(R Z7539 u108 108),(R u80 Z394 80)⟩,⟨Z1426,Z4888,Z1426,Z1426⟩,⟨(R u45 Z2338 45),Z5591,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3209 u94 94),(R (R Z6508 u92 92) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4508,(R Z7750 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z5156,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z5732 u43 43),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,(R Z6672 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R Z7000 u64 64),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z4692 u43 43),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1965,Z5297,Z1965,Z1965⟩,⟨Z2831,Z5966,Z2831,Z2831⟩⟩,⟨⟨Z288,(R (R Z4035 u56 56) u120 120),Z7312,Z288⟩,⟨Z1278,Z4824,Z1278,Z1278⟩,⟨(R Z2186 u108 108),(R Z5497 u43 43),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3043,Z6240,Z3043,Z3043⟩⟩,⟨⟨Z476,(R (R Z4354 u56 56) u120 120),(R Z7590 u108 108),Z476⟩,⟨(R u93 Z1495 93),(R Z5067 u43 43),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),Z5616,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3293,(R Z6536 u99 99),Z3293,Z3293⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4538 u56 56) u120 120),(R Z7789 u99 99),(R Z748 u16 16)⟩,⟨Z1759,Z5184,Z1759,Z1759⟩,⟨(R u113 Z2555 113),(R (R Z5749 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3555,(R Z6739 u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R (R Z7127 u64 64) u92 92),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z4719 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u103 Z2023 103),Z5422,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2952,Z6006,Z2952,Z2952⟩⟩,⟨⟨Z314,Z4152,(R Z7364 u99 99),Z314⟩,⟨Z1341,(R Z4843 u43 43),Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u43 43),Z5532,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3068,(R Z6368 u99 99),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z501 76),(R Z4399 u43 43),(R Z7689 u92 92),(R u76 Z501 76)⟩,⟨(R u29 Z1554 29),Z5106,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5656,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3318,(R (R Z6574 u99 99) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4573 u56 56) u120 120),Z7835,(R u80 (R u76 Z822 76) 80)⟩,⟨Z1825,Z5221,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R (R Z5783 u56 56) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z6803,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,Z6842,(R u65 Z22 65)⟩,⟨(R Z933 u84 84),Z4611,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5251,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2731,(R Z5842 u43 43),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7204 u92 92),(R u65 Z221 65)⟩,⟨(R u24 Z1157 24),Z4772,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2069,Z5451,Z2069,Z2069⟩,⟨Z2990,Z6064,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z363 24),Z4215,(R (R Z7515 u92 92) u108 108),(R u24 Z363 24)⟩,⟨(R Z1407 u92 92),Z4867,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2325 109),(R Z5574 u43 43),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3175,Z6428,Z3175,Z3175⟩⟩,⟨⟨Z551,Z4467,(R (R Z7726 u64 64) u92 92),Z551⟩,⟨Z1604,Z5143,Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z5708,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R Z6632 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z6892 u99 99),(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4668,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1934,(R Z5271 u43 43),Z1934,Z1934⟩,⟨(R Z2783 u120 120),(R (R Z5863 u56 56) u120 120),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z267,Z4012,(R Z7259 u99 99),Z267⟩,⟨(R u24 Z1204 24),(R (R Z4809 u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2151,Z5471,Z2151,Z2151⟩,⟨Z3028,Z6180,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z420 1),Z4251,(R (R Z7551 u64 64) u108 108),(R u1 Z420 1)⟩,⟨(R u29 Z1469 29),Z4897,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z5597,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),(R Z6516 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z671,Z4516,(R Z7762 u64 64),Z671⟩,⟨Z1734,(R (R Z5161 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z5737,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z6688 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3816,(R Z7016 u108 108),Z88⟩,⟨Z1042,(R (R Z4696 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1969,(R Z5302 u43 43),Z1969,Z1969⟩,⟨Z2893,Z5980,Z2893,Z2893⟩⟩,⟨⟨Z292,Z4040,(R Z7319 u64 64),Z292⟩,⟨(R u93 Z1292 93),Z4828,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2234,(R (R Z5504 u56 56) u120 120),Z2234,Z2234⟩,⟨Z3047,Z6254,Z3047,Z3047⟩⟩,⟨⟨(R Z480 u12 12),Z4365,(R Z7605 u108 108),(R Z480 u12 12)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5072,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5635,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3300,(R Z6544 u108 108),Z3300,Z3300⟩⟩,⟨⟨Z776,Z4545,(R Z7800 u108 108),Z776⟩,⟨Z1763,(R (R Z5188 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2575,Z5754,Z2575,Z2575⟩,⟨Z3572,Z6750,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3856,(R Z7137 u99 99),Z141⟩,⟨Z1105,Z4727,Z1105,Z1105⟩,⟨(R u103 Z2027 103),Z5430,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2962,Z6014,Z2962,Z2962⟩⟩,⟨⟨(R u103 Z330 103),(R Z4167 u43 43),(R Z7379 u108 108),(R u103 Z330 103)⟩,⟨(R (R Z1355 u92 92) u94 94),Z4847,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2297 45),Z5537,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3080,Z6382,Z3080,Z3080⟩⟩,⟨⟨Z505,(R (R Z4407 u56 56) u120 120),(R (R Z7696 u64 64) u92 92),Z505⟩,⟨(R u29 Z1564 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2477 80),Z5660,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3323,(R Z6582 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4580,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,Z5228,Z1829,Z1829⟩,⟨Z2662,Z5787,Z2662,Z2662⟩,⟨Z3637,(R Z6809 u99 99),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z6817 u64 64),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4594,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z5233,Z1834,Z1834⟩,⟨(R Z2678 u84 84),(R Z5802 u43 43),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u76 Z172 76),Z3868,(R Z7151 u64 64),(R u76 Z172 76)⟩,⟨Z1127,Z4755,Z1127,Z1127⟩,⟨Z2043,(R Z5437 u43 43),Z2043,Z2043⟩,⟨Z2976,Z6024,Z2976,Z2976⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4175 u56 56) u120 120),(R Z7490 u92 92),(R u103 Z341 103)⟩,⟨Z1363,Z4854,Z1363,Z1363⟩,⟨(R u109 Z2314 109),(R (R Z5547 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6400 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z535 u12 12) u43 43),Z4425,(R (R (R Z7704 u64 64) u92 92) u99 99),(R (R Z535 u12 12) u43 43)⟩,⟨(R u29 Z1569 29),Z5127,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),(R (R Z5676 u56 56) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3331,(R (R Z6597 u64 64) u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R Z6853 u99 99),(R u65 Z27 65)⟩,⟨Z980,Z4620,Z980,Z980⟩,⟨Z1871,Z5257,Z1871,Z1871⟩,⟨Z2754,Z5850,Z2754,Z2754⟩⟩,⟨⟨Z247,Z3984,(R Z7216 u92 92),Z247⟩,⟨Z1191,Z4779,Z1191,Z1191⟩,⟨(R u109 Z2110 109),(R Z5458 u43 43),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2995,Z6080,Z2995,Z2995⟩⟩,⟨⟨Z380,Z4228,Z7523,Z380⟩,⟨Z1414,Z4873,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R (R Z5581 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3196,(R Z6494 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4491 u43 43),(R (R Z7740 u64 64) u99 99),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z5715,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R (R Z6652 u64 64) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z6951,(R u65 Z62 65)⟩,⟨(R u20 Z999 20),(R (R (R Z4679 u43 43) u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1946,Z5278,Z1946,Z1946⟩,⟨Z2802,(R (R Z5869 u56 56) u120 120),Z2802,Z2802⟩⟩,⟨⟨Z281,Z4024,(R Z7273 u108 108),Z281⟩,⟨(R u24 (R u20 Z1213 20) 24),Z4814,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2159,Z5480,Z2159,Z2159⟩,⟨Z3033,(R Z6198 u99 99),Z3033,Z3033⟩⟩,⟨⟨(R u65 Z446 65),Z4335,(R Z7578 u92 92),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),Z4902,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z5603,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3255,(R Z6526 u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u80 Z710 80),Z4527,(R (R Z7775 u64 64) u99 99),(R u80 Z710 80)⟩,⟨Z1750,Z5176,Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z5742 u43 43),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R Z6722 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,Z7087,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z4711 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,(R (R Z5307 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2927 113),Z5992,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z297,Z4048,Z7327,Z297⟩,⟨Z1311,Z4835,Z1311,Z1311⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5515 u43 43),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3052,Z6350,Z3052,Z3052⟩⟩,⟨⟨Z491,Z4375,(R (R Z7617 u64 64) u108 108),Z491⟩,⟨(R u29 Z1505 29),Z5095,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z5644,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3311 u120 120),Z6560,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4553,Z7810,(R u80 (R u76 Z809 76) 80)⟩,⟨Z1818,Z5211,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R (R Z5770 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3596,(R Z6770 u99 99),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R (R Z6832 u92 92) u108 108),(R u1 Z14 1)⟩,⟨Z900,(R Z4599 u43 43),Z900,Z900⟩,⟨Z1838,(R Z5241 u43 43),Z1838,Z1838⟩,⟨(R u49 Z2687 49),Z5809,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z180,Z3876,Z7165,Z180⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4764 u56 56) u120 120),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5442,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2983,Z6034,Z2983,Z2983⟩⟩,⟨⟨(R u103 Z346 103),Z4187,(R Z7494 u108 108),(R u103 Z346 103)⟩,⟨Z1376,Z4858,Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R (R Z5555 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6412,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z541 76),Z4435,(R (R Z7711 u64 64) u92 92),(R u76 Z541 76)⟩,⟨(R u93 Z1583 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z5694 u43 43) u56 56) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R Z6602 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R Z6862 u64 64),(R u65 Z34 65)⟩,⟨(R Z985 u84 84),Z4655,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5262 u43 43),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z5854 u43 43),Z2770,Z2770⟩⟩,⟨⟨Z258,Z3999,(R (R Z7241 u92 92) u108 108),Z258⟩,⟨(R Z1196 u88 88),Z4783,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z5462,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z6098 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4238 u56 56) u120 120),(R Z7533 u99 99),(R u80 Z388 80)⟩,⟨Z1420,(R (R Z4885 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u45 Z2335 45),Z5585,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u94 94),(R Z6502 u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4499 u56 56) u120 120),Z7745,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5153 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z5722,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,Z6664,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R Z6992 u99 99),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R Z4687 u43 43),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1957,(R Z5292 u43 43),Z1957,Z1957⟩,⟨Z2828,Z5958,Z2828,Z2828⟩⟩,⟨⟨Z285,Z4032,Z7280,Z285⟩,⟨(R u29 Z1255 29),(R Z4820 u43 43),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z5493,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3038,Z6212,Z3038,Z3038⟩⟩,⟨⟨Z465,(R Z4345 u43 43),(R Z7582 u92 92),Z465⟩,⟨(R u93 Z1492 93),Z5062,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z5608,Z2382,Z2382⟩,⟨Z3261,(R Z6533 u99 99),Z3261,Z3261⟩⟩,⟨⟨(R Z745 u16 16),Z4535,(R (R (R Z7781 u64 64) u99 99) u108 108),(R Z745 u16 16)⟩,⟨Z1754,(R Z5181 u43 43),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z5746,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3522,Z6735,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7120 u92 92),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2011 103),Z5311,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2939 113),Z5998,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z302,Z4140,(R (R Z7352 u64 64) u92 92),Z302⟩,⟨Z1327,Z4839,Z1327,Z1327⟩,⟨Z2256,(R Z5526 u43 43),Z2256,Z2256⟩,⟨Z3062,Z6364,Z3062,Z3062⟩⟩,⟨⟨(R u76 Z498 76),Z4395,Z7625,(R u76 Z498 76)⟩,⟨(R u29 Z1509 29),Z5101,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5651,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3315 u120 120),(R Z6568 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4564,(R Z7825 u108 108),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1822,(R (R Z5218 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z5776 u43 43),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,Z6798,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R Z6839 u99 99),(R u65 Z19 65)⟩,⟨(R Z930 u84 84),(R (R Z4606 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1860,Z5246,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R (R Z5839 u43 43) u56 56) u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z3880,Z7175,Z194⟩,⟨(R u24 Z1151 24),Z4769,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2061 103),Z5447,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2987,Z6052,Z2987,Z2987⟩⟩,⟨⟨(R u24 Z356 24),Z4203,(R Z7512 u92 92),(R u24 Z356 24)⟩,⟨Z1402,(R (R Z4864 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z5571,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6422 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4455 u56 56) u120 120),(R Z7720 u92 92),(R u76 Z546 76)⟩,⟨(R u93 Z1593 93),Z5139,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2504 49),(R (R Z5702 u56 56) u120 120),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3359,Z6610,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z6876,(R u1 Z39 1)⟩,⟨(R u20 Z991 20),Z4663,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1924,Z5266,Z1924,Z1924⟩,⟨Z2780,(R (R (R Z5858 u43 43) u56 56) u120 120),Z2780,Z2780⟩⟩,⟨⟨Z263,Z4005,Z7249,Z263⟩,⟨Z1200,Z4803,Z1200,Z1200⟩,⟨Z2139,Z5468,Z2139,Z2139⟩,⟨(R Z3020 u43 43),Z6150,(R Z3020 u43 43),(R Z3020 u43 43)⟩⟩,⟨⟨(R u80 Z397 80),Z4244,Z7540,(R u80 Z397 80)⟩,⟨(R u20 Z1428 20),(R (R (R Z4890 u43 43) u56 56) u120 120),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2339 45),(R Z5592 u43 43),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,(R Z6510 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4511,(R (R Z7753 u64 64) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z5158,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R (R Z5734 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z6678,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7009 u108 108),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4693 u56 56) u120 120),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1966,(R Z5298 u43 43),Z1966,Z1966⟩,⟨(R u103 Z2832 103),Z5974,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z289,(R (R Z4036 u56 56) u120 120),(R Z7313 u108 108),Z289⟩,⟨(R u93 Z1281 93),Z4825,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R Z5498 u43 43),Z2187,Z2187⟩,⟨Z3044,Z6244,Z3044,Z3044⟩⟩,⟨⟨Z477,(R (R Z4356 u56 56) u120 120),Z7591,Z477⟩,⟨(R u93 Z1496 93),Z5068,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z5621 u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3294,Z6538,Z3294,Z3294⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4539 u56 56) u120 120),(R (R Z7795 u64 64) u99 99),(R u80 Z755 80)⟩,⟨Z1760,Z5185,Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z5750,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,Z6740,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R Z7128 u99 99),(R u65 Z126 65)⟩,⟨(R u24 Z1098 24),(R (R Z4720 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5425 u43 43),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2953,Z6008,Z2953,Z2953⟩⟩,⟨⟨Z317,Z4155,(R (R Z7369 u64 64) u99 99),Z317⟩,⟨Z1342,Z4844,Z1342,Z1342⟩,⟨(R (R Z2266 u12 12) u43 43),Z5533,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3072,(R Z6376 u108 108),Z3072,Z3072⟩⟩,⟨⟨Z502,(R Z4400 u43 43),(R (R Z7690 u92 92) u108 108),Z502⟩,⟨(R u29 Z1555 29),Z5108,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),(R Z5657 u43 43),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,(R (R Z6576 u99 99) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z827 80),(R (R Z4575 u56 56) u120 120),(R Z7841 u64 64),(R u80 Z827 80)⟩,⟨Z1826,Z5223,Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R (R Z5784 u56 56) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,(R Z6805 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z6847 u64 64),(R u65 Z23 65)⟩,⟨Z934,Z4612,Z934,Z934⟩,⟨(R Z1867 u99 99),Z5253,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2734,(R (R Z5843 u56 56) u120 120),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7206 u99 99),(R u65 Z227 65)⟩,⟨(R u24 Z1158 24),Z4773,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2082 u120 120),Z5452,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2991,(R Z6066 u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u24 Z365 24),Z4216,(R Z7516 u92 92),(R u24 Z365 24)⟩,⟨(R Z1408 u92 92),Z4869,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5576 u43 43),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),Z6430,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z554,Z4468,(R (R Z7731 u64 64) u92 92),Z554⟩,⟨Z1606,(R (R Z5144 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z5710,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3390,(R Z6634 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z6893,(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4671,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1936,Z5272,Z1936,Z1936⟩,⟨(R Z2784 u120 120),(R (R Z5864 u56 56) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z270,Z4013,(R (R Z7264 u64 64) u99 99),Z270⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4810,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2152,Z5474,Z2152,Z2152⟩,⟨Z3029,Z6182,Z3029,Z3029⟩⟩,⟨⟨(R u1 Z421 1),Z4252,Z7554,(R u1 Z421 1)⟩,⟨(R u29 Z1471 29),(R (R Z4898 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),Z5598,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3237,(R Z6518 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4517,(R Z7767 u64 64),(R Z693 u16 16)⟩,⟨Z1735,Z5163,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z5738 u43 43),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z6713,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R (R Z7021 u64 64) u108 108),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4700,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,(R (R Z5303 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R Z5986 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z293,Z4041,(R Z7321 u92 92),Z293⟩,⟨(R u93 Z1293 93),Z4829,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5505 u56 56) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3048,Z6255,Z3048,Z3048⟩⟩,⟨⟨(R Z483 u12 12),Z4368,Z7606,(R Z483 u12 12)⟩,⟨(R u29 Z1501 29),Z5090,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R Z5638 u43 43),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3302,Z6546,Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4547,(R (R Z7802 u64 64) u108 108),(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R Z5189 u56 56) u120 120),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u49 Z2576 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,Z6751,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3857,(R (R Z7138 u99 99) u108 108),(R u20 Z153 20)⟩,⟨(R u24 Z1107 24),Z4731,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5432,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2965,Z6016,Z2965,Z2965⟩⟩,⟨⟨Z332,(R Z4168 u43 43),(R Z7380 u108 108),Z332⟩,⟨(R (R Z1356 u92 92) u94 94),Z4848,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2302 45),(R (R Z5538 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3083,Z6384,Z3083,Z3083⟩⟩,⟨⟨Z510,(R (R Z4408 u56 56) u120 120),(R (R (R Z7698 u92 92) u99 99) u108 108),Z510⟩,⟨(R u29 Z1565 29),Z5114,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2481 80),Z5661,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3324,(R Z6584 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4583,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R Z5229 u43 43),Z1830,Z1830⟩,⟨Z2668,Z5788,Z2668,Z2668⟩,⟨Z3639,Z6810,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R Z6829 u92 92),(R u1 Z7 1)⟩,⟨Z883,Z4595,Z883,Z883⟩,⟨Z1835,Z5234,Z1835,Z1835⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R (R Z5803 u43 43) u56 56) u120 120),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z174,Z3873,(R Z7152 u108 108),Z174⟩,⟨Z1140,Z4756,Z1140,Z1140⟩,⟨Z2045,Z5438,Z2045,Z2045⟩,⟨Z2978,(R Z6026 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4176 u56 56) u120 120),Z7491,(R u103 Z342 103)⟩,⟨Z1368,(R (R Z4855 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z5550,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6406 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4427,(R (R Z7705 u92 92) u108 108),(R (R Z536 u12 12) u43 43)⟩,⟨(R u93 Z1580 93),Z5131,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),(R (R Z5689 u56 56) u120 120),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3333,(R (R Z6598 u64 64) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R (R Z6855 u64 64) u99 99),(R u65 Z28 65)⟩,⟨Z981,(R Z4650 u43 43),Z981,Z981⟩,⟨(R Z1894 u39 39),Z5258,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2757 u56 56),Z5851,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z249,Z3989,(R Z7220 u108 108),Z249⟩,⟨Z1193,(R (R Z4780 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5459,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2996,Z6082,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z381 80),(R Z4231 u43 43),(R Z7530 u64 64),(R u80 Z381 80)⟩,⟨(R u20 Z1415 20),Z4874,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2332 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,(R Z6496 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z593 76),Z4496,(R Z7741 u108 108),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5150,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z5716,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z6654,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z6958 u64 64),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z4680 u43 43) u56 56) u120 120),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1948,(R Z5279 u43 43),Z1948,Z1948⟩,⟨Z2805,(R (R Z5870 u56 56) u120 120),Z2805,Z2805⟩⟩,⟨⟨Z282,(R Z4027 u43 43),(R Z7274 u108 108),Z282⟩,⟨(R u24 Z1215 24),Z4815,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2171,(R (R Z5490 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3034,(R Z6206 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R (R Z7579 u92 92) u99 99),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),Z4903,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R (R Z5604 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3258,(R Z6528 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z712 80),Z4528,(R (R Z7776 u99 99) u108 108),(R u80 Z712 80)⟩,⟨Z1751,(R Z5178 u43 43),Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R (R Z5743 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,Z6723,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,Z7099,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z4712 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,(R (R Z5308 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z5994 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z298,Z4124,(R (R Z7346 u92 92) u108 108),Z298⟩,⟨Z1321,Z4836,Z1321,Z1321⟩,⟨(R Z2241 u99 99),(R (R Z5517 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3055,(R Z6358 u92 92),Z3055,Z3055⟩⟩,⟨⟨Z495,Z4381,Z7619,Z495⟩,⟨(R u29 Z1506 29),(R Z5096 u43 43),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R (R Z5647 u56 56) u120 120),Z2435,Z2435⟩,⟨(R Z3312 u120 120),Z6562,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4555,(R Z7811 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1819,Z5212,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z5772,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,(R Z6778 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R Z6833 u92 92),(R u1 Z15 1)⟩,⟨Z908,(R Z4600 u43 43),Z908,Z908⟩,⟨Z1844,(R (R Z5243 u56 56) u120 120),Z1844,Z1844⟩,⟨(R u49 Z2688 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3877,Z7168,(R u76 Z182 76)⟩,⟨(R Z1146 u94 94),Z4765,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 Z2057 103),Z5443,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2984,Z6046,Z2984,Z2984⟩⟩,⟨⟨Z347,Z4188,Z7495,Z347⟩,⟨Z1382,Z4859,Z1382,Z1382⟩,⟨(R u109 Z2319 109),(R Z5566 u43 43),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6416 u99 99),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z542 76),Z4443,(R (R Z7712 u92 92) u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1590 93),Z5135,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2499 49),(R (R Z5698 u56 56) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3341,(R Z6604 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3732,(R Z6863 u108 108),Z35⟩,⟨(R Z986 u84 84),Z4656,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5263,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2777,(R Z5855 u43 43),Z2777,Z2777⟩⟩,⟨⟨Z259,Z4000,(R Z7242 u92 92),Z259⟩,⟨(R Z1197 u88 88),Z4800,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),Z5463,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3000,Z6118,Z3000,Z3000⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4239 u56 56) u120 120),(R Z7536 u99 99),(R u80 Z390 80)⟩,⟨(R u20 Z1422 20),Z4886,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2336 45),Z5586,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u94 94),(R Z6504 u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4500 u56 56) u120 120),(R Z7747 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z5723,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3430,Z6668,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,Z6993,(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R Z4688 u43 43),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1962,(R (R Z5294 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u103 Z2829 103),Z5962,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z286,(R (R Z4033 u56 56) u120 120),Z7285,Z286⟩,⟨(R u29 Z1260 29),(R (R Z4822 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2184 u108 108),(R Z5494 u43 43),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3041,Z6214,Z3041,Z3041⟩⟩,⟨⟨Z466,(R Z4347 u43 43),(R Z7585 u92 92),Z466⟩,⟨(R u93 Z1493 93),Z5063,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R (R Z5613 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,(R Z6534 u99 99),Z3263,Z3263⟩⟩,⟨⟨(R Z746 u16 16),Z4536,(R Z7784 u99 99),(R Z746 u16 16)⟩,⟨Z1756,(R Z5182 u43 43),Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R (R Z5747 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3524,(R Z6737 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R (R Z7121 u92 92) u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R (R Z4717 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2013 103),Z5312,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2942,(R Z6002 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z305,Z4144,(R Z7355 u108 108),Z305⟩,⟨Z1329,Z4840,Z1329,Z1329⟩,⟨Z2259,(R (R Z5528 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3066,(R Z6366 u99 99),Z3066,Z3066⟩⟩,⟨⟨(R u76 Z499 76),Z4396,(R Z7629 u64 64),(R u76 Z499 76)⟩,⟨(R u29 Z1510 29),Z5103,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5653,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3316 u120 120),(R Z6570 u99 99),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4567 u43 43),(R (R Z7826 u64 64) u108 108),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1823,Z5219,Z1823,Z1823⟩,⟨(R u113 Z2605 113),(R (R Z5779 u56 56) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,(R Z6799 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z6840,(R u65 Z20 65)⟩,⟨(R Z931 u84 84),(R (R Z4607 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1863,Z5247,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z5840 u43 43),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R Z7177 u92 92),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),Z4770,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2063 103),(R Z5448 u43 43),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2988,(R Z6058 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z357,Z4207,(R (R Z7513 u92 92) u99 99),Z357⟩,⟨Z1404,Z4865,Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R Z5572 u43 43),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6424 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4456 u56 56) u120 120),(R (R Z7722 u64 64) u92 92),(R u76 Z547 76)⟩,⟨(R u93 Z1594 93),Z5141,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),(R (R Z5703 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R Z6628 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z6877 u64 64),(R u1 Z40 1)⟩,⟨(R u20 Z992 20),Z4664,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1927,Z5267,Z1927,Z1927⟩,⟨(R Z2781 u120 120),(R (R (R Z5859 u43 43) u56 56) u120 120),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z264,Z4007,(R Z7250 u108 108),Z264⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4804,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2146,(R (R Z5469 u56 56) u120 120),Z2146,Z2146⟩,⟨(R Z3023 u43 43),(R Z6166 u64 64),(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨(R Z402 u88 88),Z4247,Z7544,(R Z402 u88 88)⟩,⟨(R u20 Z1431 20),(R (R Z4894 u56 56) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2356 109),Z5593,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3232 u64 64),(R Z6512 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4512,(R Z7758 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1727,(R Z5159 u43 43),Z1727,Z1727⟩,⟨Z2522,Z5735,Z2522,Z2522⟩,⟨Z3455,Z6682,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,Z7010,(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4694 u56 56) u120 120),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1967,(R (R (R Z5299 u43 43) u56 56) u120 120),Z1967,Z1967⟩,⟨(R u103 Z2833 103),Z5976,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z290,Z4037,Z7314,Z290⟩,⟨(R u93 Z1286 93),Z4826,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R (R Z5499 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3045,(R Z6250 u92 92),Z3045,Z3045⟩⟩,⟨⟨Z478,Z4357,(R (R Z7598 u99 99) u108 108),Z478⟩,⟨(R u93 Z1497 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5622,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3296,Z6540,Z3296,Z3296⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4540 u56 56) u120 120),(R Z7797 u108 108),(R u80 Z756 80)⟩,⟨Z1761,Z5186,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z5751,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R Z6741 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R Z7130 u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z1099 24),Z4723,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5427 u56 56) u120 120),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2958,Z6010,Z2958,Z2958⟩⟩,⟨⟨(R Z323 u39 39),Z4156,(R Z7370 u108 108),(R Z323 u39 39)⟩,⟨Z1353,(R (R Z4845 u56 56) u120 120),Z1353,Z1353⟩,⟨(R (R Z2267 u12 12) u43 43),Z5535,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R Z3075 u64 64),Z6378,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z503,(R (R Z4405 u56 56) u120 120),(R Z7691 u92 92),Z503⟩,⟨(R u29 Z1556 29),(R Z5109 u43 43),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2471 80),Z5658,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3320,(R Z6578 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4576 u56 56) u120 120),Z7844,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z5224,Z1827,Z1827⟩,⟨(R u20 Z2648 20),(R (R Z5785 u56 56) u120 120),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3633,(R Z6807 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z6848 u99 99),(R u65 Z24 65)⟩,⟨Z936,Z4615,Z936,Z936⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5254 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2742,(R (R Z5847 u56 56) u120 120),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z3886,Z7207,(R u65 Z232 65)⟩,⟨Z1164,Z4774,Z1164,Z1164⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨Z2992,Z6070,Z2992,Z2992⟩⟩,⟨⟨(R u24 Z369 24),Z4219,(R Z7519 u92 92),(R u24 Z369 24)⟩,⟨(R Z1409 u92 92),(R Z4870 u43 43),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z5577 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),Z6432,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z556,Z4471,(R Z7733 u99 99),Z556⟩,⟨(R (R Z1629 u16 16) u64 64),Z5145,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z5712,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R Z6636 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z6894 u108 108),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4672,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1937,(R (R Z5273 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2785,(R (R Z5865 u56 56) u120 120),Z2785,Z2785⟩⟩,⟨⟨Z275,Z4015,(R Z7265 u108 108),Z275⟩,⟨(R u24 (R u20 Z1207 20) 24),Z4811,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2156,(R Z5475 u43 43),Z2156,Z2156⟩,⟨Z3030,(R Z6190 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u65 Z434 65),Z4321,(R Z7556 u64 64),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R (R Z4899 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),Z5599,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3242,(R Z6520 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R Z694 u16 16),Z4519,(R (R Z7769 u99 99) u108 108),(R Z694 u16 16)⟩,⟨Z1736,Z5173,Z1736,Z1736⟩,⟨(R u49 Z2527 49),(R (R (R Z5739 u43 43) u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,Z6718,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R Z7026 u64 64),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z4701,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1972,Z5304,Z1972,Z1972⟩,⟨(R u49 Z2901 49),(R Z5988 u92 92),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z294,Z4043,(R Z7323 u99 99),Z294⟩,⟨Z1304,Z4831,Z1304,Z1304⟩,⟨(R (R Z2237 u99 99) u108 108),Z5506,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3049,Z6272,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z486 76),Z4371,(R Z7611 u64 64),(R u76 Z486 76)⟩,⟨(R u29 Z1502 29),Z5091,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5639 u43 43) u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3303,Z6548,Z3303,Z3303⟩⟩,⟨⟨(R u80 Z805 80),Z4548,Z7805,(R u80 Z805 80)⟩,⟨(R Z1788 u39 39),Z5190,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z5758,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,(R Z6753 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z154,Z3860,(R Z7139 u99 99),Z154⟩,⟨(R u24 Z1108 24),Z4732,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5433,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2970,Z6018,Z2970,Z2970⟩⟩,⟨⟨(R u103 Z333 103),Z4172,(R (R Z7382 u64 64) u108 108),(R u103 Z333 103)⟩,⟨(R Z1358 u94 94),Z4849,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2303 45),Z5539,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3089,Z6386,Z3089,Z3089⟩⟩,⟨⟨Z512,Z4411,(R (R Z7699 u92 92) u99 99),Z512⟩,⟨(R u29 Z1566 29),Z5118,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u108 108),Z5662,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3325,(R Z6588 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4584,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,Z5230,Z1831,Z1831⟩,⟨(R Z2675 u120 120),(R (R Z5798 u56 56) u120 120),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3642,(R Z6811 u108 108),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38886 ok38886)
