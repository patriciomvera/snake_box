import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 7305793441184017317910) (lf 57349)) (node (lf 103915728511141) (lf 123151745400867) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 7084369478396991160372) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1130534359494672422) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3227973) (lf 8781587019075087368230) (lf 9597722763)) (node (lf 4362477585) (lf 954862082686615568) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898083468) (lf 136351656640566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 891790800672309262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704687637) (lf 3211639) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091735) (lf 9150395795362336374814) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443416773) (lf 9298239989218691383372) (lf 16443416773) (lf 16443416773)) (node (lf 132507192107185) (lf 936857583271673926) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1400995) (lf 900827139535339566) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 1080958476085739564) (lf 1581245) (lf 1581245)) (node (lf 16980386013) (lf 138004682309742) (lf 16980386013) (lf 16980386013)) (node (lf 1117028513516142806) (lf 8707601871202370748430) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 1204363) (lf 3522841) (lf 7231916400593078714404) (lf 1204363)) (node (lf 26941189349415) (lf 1117010363385823299) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512069) (lf 112162266251316) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 1130534360702631992) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988683) (lf 3178833) (lf 8781587024572645507120) (lf 11610988683)) (node (lf 12148170899) (lf 1135012667535654928) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 9150539929242110165056) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 891795198718820374) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838921751) (lf 3244417) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 7896125284738862252062) (lf 3825655861) (lf 3825655861)) (node (lf 14967038103) (lf 1135039055815114830) (lf 14967038103) (lf 14967038103)) (node (lf 16443662547) (lf 1099008060578234476) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368103) (lf 963870386754863158) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 136350985551916) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 675618011243266062) (lf 15101321375) (lf 15101321375)) (node (lf 136905775554793) (lf 8781478919489890746382) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 9002893903664964468772) (lf 13221568645)) (node (lf 97318524477583) (lf 16107044931) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 7379562420672666271798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121098345) (lf 1130538759688732742) (lf 8121098345) (lf 8121098345))) (node (node (lf 43433863667727) (lf 3539291) (lf 8707800052675719594040) (lf 43433863667727)) (node (lf 101716973740181) (lf 1008922871206674448) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298487312) (lf 138551351017536) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 792724803009511462) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18790662164) (lf 131954482479120) (lf 18790662164) (lf 18790662164)) (node (lf 136902151184565) (lf 9298122870339612098590) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711950537) (lf 123159664394326) (lf 16711950537) (lf 16711950537)) (node (lf 139104933028083) (lf 9002749775282748817420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7046832167) (lf 1080971125838446656) (lf 7046832167) (lf 7046832167)) (node (lf 565315) (lf 9298023799943902789678) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1130500273425743892) (lf 942187) (lf 942187)) (node (lf 8389566557) (lf 8560027921910960783380) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 9076843009546522525732) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 783720896249823248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 1080963973643878454) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449416) (lf 675616919046504460) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 44533509398541) (lf 3195245) (lf 8781713142954398154832) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 16912449552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 138551887888456) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 1107982274484158512) (lf 7584211025) (lf 7584211025))) (node (node (lf 10551960982613777399830) (lf 1080953531370700830) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 137998642511892) (lf 1827027) (lf 1827027)) (node (lf 9150688575524852891828) (lf 8707908114877520871436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8633859947400709554314) (lf 954875276826345507) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 8265096203806836424750) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1130494776941264932) (lf 1925283) (lf 1925283)) (node (lf 8121098337) (lf 7674584207470803320854) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 90119) (lf 3244303) (lf 8560181045397803286550) (lf 90119)) (node (lf 130304812916909) (lf 138546787237955) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575462789314) (lf 100067638165556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 1130512369932877872) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3162439) (lf 7305739412282139934768) (lf 13624270987)) (node (lf 106114751783085) (lf 12080021520) (lf 106114751783085) (lf 106114751783085)) (node (lf 43435743043599) (lf 918839882334961728) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623227781164) (lf 1098956383531728910) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12147925125) (lf 3342711) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 7527091324072197799966) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 138552156323916) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 1098987169857306694) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3557072901) (lf 1008913530592428078) (lf 3557072901) (lf 3557072901)) (node (lf 16980091061) (lf 9298113870836938735660) (lf 16980091061) (lf 16980091061)) (node (lf 1810645) (lf 1130484879725854732) (lf 1810645) (lf 1810645)) (node (lf 1117028512710705334) (lf 6789149494732342476814) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1597587) (lf 3473695) (lf 8781442902787499622436) (lf 1597587)) (node (lf 61026184060943) (lf 1135024766928781398) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 9298113875234985246772) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1130512371275055172) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472325) (lf 3391829) (lf 9076861030542101807152) (lf 13758472325)) (node (lf 16308920467) (lf 1080973869248479248) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 1098960781578240022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 107214061027344) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639543) (lf 963857187447881758) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 16912449614) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 6051198665889813790732) (lf 16309182643) (lf 16309182643))) (node (node (lf 127005875364007) (lf 1135007172595253302) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 9297969756748374245422) (lf 12819226783) (lf 12819226783)) (node (lf 6510321745) (lf 1130500273023090702) (lf 6510321745) (lf 6510321745)) (node (lf 16712130745) (lf 9076861011850404134926) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 8707755005684329529380) (lf 11074183301)) (node (lf 131403519221903) (lf 16644595832) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1130537660848177232) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723245044590043142) (lf 3440993) (lf 8781695115361749106744) (lf 81605370723245044590043142)) (node (lf 134702322573461) (lf 1008923970718318608) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353741) (lf 112163608428616) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 936839991085629478) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253979) (lf 138551552344080) (lf 253979) (lf 253979)) (node (lf 136352328261814) (lf 9298167906335885885470) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354475983048) (lf 9150666047623862812768) (lf 136354475983048) (lf 136354475983048)) (node (lf 134706483601589) (lf 6789194529629104635916) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7046897701) (lf 12886237248) (lf 7046897701) (lf 7046897701)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1130531059751780372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 7674728321559367811092) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 7305703377987562766374) (lf 13355835527)) (node (lf 26941189365777) (lf 11543085072) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323589) (lf 8265096208204882935862) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 828739306377379852) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023082331250702) (lf 3162479) (lf 9076861061328427384936) (lf 1225023082331250702)) (node (lf 31339772698647) (lf 8855211861385427648542) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 1117004865827618892) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695761) (lf 1044936277747367992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12819095695) (lf 1135014319085289502) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 9297978762848117375020) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 138000521560112) (lf 2056403) (lf 2056403)) (node (lf 66528440377431) (lf 6051207674188580175886) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 59926672416781) (lf 1008918473160097859) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 9298122879135705120814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 936838887815544859) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1729450434685173856) (lf 6789149499130388987926) (lf 1729450434685173856) (lf 1729450434685173856))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 6494001601647080685604) (lf 1138821)) (node (lf 130303739076749) (lf 963886874261880899) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 8855301945472603127860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130534360165761072) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582155) (lf 3342663) (lf 9002839867066505691184) (lf 24740152582155)) (node (lf 105564995961004) (lf 1135007169977434128) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 954868679756595264) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 936830095480979476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9150404802561591132190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907527) (lf 1117010363385823310) (lf 65427317907527) (lf 65427317907527)) (node (lf 1085498367919587536) (lf 1071971069651173456) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 125906229502117) (lf 11677491246) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1130511268005314572) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 7231916388498450808846) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 91276186993368266130636814) (lf 1135030259721961539) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027399365) (lf 117659824472116) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3539285) (lf 8560172056890246201400) (lf 1171471)) (node (lf 64325255864357) (lf 1080976068271767568) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 9150593972437638709312) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 828752500516913188) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145159) (lf 112163272884240) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120639541) (lf 1134993975838097438) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 123159530176596) (lf 14430150857) (lf 14430150857)) (node (lf 68727329415253) (lf 6493992581253686394892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1035927981531652258) (lf 900825489529700416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362543153) (lf 819750794927980590) (lf 4362543153) (lf 4362543153)) (node (lf 1843409) (lf 1130517865209397262) (lf 1843409) (lf 1843409)) (node (lf 16712016057) (lf 7674521155976508391444) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 8560226089090658467876) (lf 1543626759)) (node (lf 131404458746023) (lf 774706000279355408) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 8265042165009354391606) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 1130537662458789992) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86871016292486) (lf 3539297) (lf 7674737355146901635140) (lf 86871016292486)) (node (lf 101716973625493) (lf 1117015860944044048) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430988) (lf 116561655005256) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 828759097586679856) (lf 1974385) (lf 1974385))) (node (node (lf 1548429) (lf 783715955963707422) (lf 1548429) (lf 1548429)) (node (lf 516147) (lf 131951999451166) (lf 516147) (lf 516147)) (node (lf 778323) (lf 136354475212896) (lf 778323) (lf 778323)) (node (lf 136905641205941) (lf 7231952416195958210572) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1333122668064800804) (lf 109964249645128) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 1613893) (lf 112161863598126) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1130494776001740822) (lf 1876163) (lf 1876163)) (node (lf 1139548160517701820) (lf 8560181044298291658772) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 9002803832771928522790) (lf 7305658333200028598407)) (node (lf 7583703087) (lf 95662746484752) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 117659958689846) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 1044912088491556876) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422740499) (lf 3482023) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 9298113888429124780108) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722499121) (lf 1107986672530669624) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15101075615) (lf 783720904101576748) (lf 15101075615) (lf 15101075615)) (node (lf 4362575925) (lf 8855301941074556616748) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 107761267335236) (lf 6510321749) (lf 6510321749)) (node (lf 113038991888536552793096246) (lf 8781325797102559870990) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 90673421238059478307651596) (lf 1135019269370642508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 9298167915131978907694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1130537657895387172) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 9002803823975835500566) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 7674593222366639472676) (lf 1138823)) (node (lf 8707709976289488486540) (lf 1135023667417153620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 8265042163909842763828) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1130517868027969592) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3490125) (lf 8560181059691454447664) (lf 42334217707533)) (node (lf 1466419) (lf 954868679756480528) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 1135012667535769664) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823949) (lf 747680010642702358) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 3473789) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 864777995108745246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 1117015860944044110) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1085498367650955440) (lf 1071984263790706792) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1026919682631049378) (lf 1135006073083625524) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309039) (lf 9150666019036560490540) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1130533258238197772) (lf 6376054863) (lf 6376054863)) (node (lf 8121131113) (lf 8781442890692871716878) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7674728330355460833316) (lf 4630814725)) (node (lf 97318524510375) (lf 15033983072) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638077641) (lf 131953475846196) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266164902) (lf 1130531063107223622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3539287) (lf 8560181064089500958776) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 131948912164880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192721) (lf 9298239982621621616704) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 1044925282631090212) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870385950048390) (lf 117653516083216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 991289) (lf 9298113863140357341214) (lf 991289) (lf 991289)) (node (lf 16711868617) (lf 9298276022413756923988) (lf 16711868617) (lf 16711868617)) (node (lf 68727329169461) (lf 7674584201973245181964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3288653861) (lf 963875879145463872) (lf 3288653861) (lf 3288653861)) (node (lf 12953559225) (lf 864786791201767470) (lf 12953559225) (lf 12953559225)) (node (lf 827459) (lf 1130537656418992142) (lf 827459) (lf 827459)) (node (lf 2056435) (lf 6789140490831622602772) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 9076734923155465437220) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 1008893184392282128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465828) (lf 1130538762238869612) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 783713206178758790) (lf 3342691) (lf 9076861042636729712710) (lf 783713206178758790)) (node (lf 134702322458773) (lf 1135039055815114768) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 9150666034429723279432) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946225) (lf 1044931879700856880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302559) (lf 89620801503262) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 7084333445201925619756) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 138554572243056) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 9002839847275296391180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11611234443) (lf 13422362691) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 1080959575597367342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1130517865746268182) (lf 1892547) (lf 1892547)) (node (lf 8389599297) (lf 6493992586751244533782) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 109960357789828) (lf 3522881) (lf 9076626837863919976486) (lf 109960357789828)) (node (lf 3288702993) (lf 1135002771930857488) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9150666024534118629430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 738668413341433870) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 3228021) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9297942726354516951070) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 8855446073854818779212) (lf 14295916741) (lf 14295916741)) (node (lf 7583965233) (lf 1062957273326649412) (lf 7583965233) (lf 7583965233))) (node (node (lf 319523) (lf 954870334929666092) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 7822338316140471222316) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 114358337101904) (lf 8389369941) (lf 8389369941)) (node (lf 136905775440087) (lf 7231862345302922264590) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 130304007577771) (lf 116553870327875) (lf 130304007577771) (lf 130304007577771)) (node (lf 47834057990151) (lf 131953073193006) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 1130512369261789222) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 7674674279463350894614) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 7674728322658879438870) (lf 90117)) (node (lf 97318390243469) (lf 131948912164931) (lf 97318390243469) (lf 97318390243469)) (node (lf 118210990497927) (lf 8264961099116549947444) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3260741) (lf 9002947947960004640806) (lf 11476770955)) (node (lf 7583834161) (lf 1008905279020367888) (lf 7583834161) (lf 7583834161)) (node (lf 61028331806791) (lf 138550679928886) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630630988) (lf 936826796946096142) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12147925139) (lf 3228023) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 9297969747952281223198) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295802005) (lf 131955086458956) (lf 14295802005) (lf 14295802005)) (node (lf 132507192074449) (lf 1044943974328762438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1466531) (lf 95668451000366) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 1135001672419491884) (lf 16980123837) (lf 16980123837)) (node (lf 1843421) (lf 138005084962932) (lf 1843421) (lf 1843421)) (node (lf 1117028513516142774) (lf 8781388847497343172622) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1335435) (lf 3359007) (lf 7305703376888051138596) (lf 1335435)) (node (lf 26941189349391) (lf 1117010368419266646) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147973) (lf 1008905279020580916) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1098979471933243419) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472331) (lf 3211601) (lf 9076734929752535203888) (lf 13758472331)) (node (lf 16308936883) (lf 12885426192) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412305) (lf 9298113881832055013440) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 936831194992607254) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 89620801110032) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 8265060166213724373022) (lf 4362543159) (lf 4362543159)) (node (lf 16577650887) (lf 16107044942) (lf 16577650887) (lf 16577650887)) (node (lf 16443662515) (lf 1108015259832991852) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691372583) (lf 1008906383028650038) (lf 3691372583) (lf 3691372583)) (node (lf 12953575583) (lf 138550008840236) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 1130485979371716622) (lf 14967038111) (lf 14967038111)) (node (lf 16712130805) (lf 9002839848374808018958) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 9076680879959936892964) (lf 10000375941)) (node (lf 131403519221927) (lf 16107724912) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 1130531063778312272) (lf 7584161865) (lf 7584161865))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 8781587028970692018232) (lf 81604190059559036492267526)) (node (lf 134702591025331) (lf 1117009263874179088) (lf 134702591025331) (lf 134702591025331)) (node (lf 101553901350691461298454544) (lf 918844280381472840) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192058031) (lf 828753600028540966) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 153935386165268) (lf 136350381572112) (lf 153935386165268) (lf 153935386165268)) (node (lf 105565532897460) (lf 117658348077086) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159665344712) (lf 131955757547606) (lf 123159665344712) (lf 123159665344712)) (node (lf 136905641320629) (lf 9076536751577721241612) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7046897703) (lf 1116999922857476160) (lf 7046897703) (lf 7046897703)) (node (lf 581699) (lf 105564793733166) (lf 581699) (lf 581699)) (node (lf 876611) (lf 1130504671472320532) (lf 876611) (lf 876611)) (node (lf 8389566525) (lf 6494001592850987663380) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 9076861023945032040484) (lf 13355786375)) (node (lf 1450033) (lf 864785690750451728) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1116992771199713334) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 738667313829806092) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225005488064806924) (lf 3244397) (lf 9076861048134287851600) (lf 1225005488064806924)) (node (lf 9002857884217955877012) (lf 774706002561171486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 963882476215320652) (lf 16309182611) (lf 16309182611)) (node (lf 7584210993) (lf 882806691161735224) (lf 7584210993) (lf 7584210993))) (node (node (lf 10551960982613777399822) (lf 1080971123556745246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 137998776729622) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 9076861010750892507148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1417261) (lf 954875276826345539) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 116559910174766) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1130504672546062372) (lf 1990851) (lf 1990851)) (node (lf 8121098305) (lf 8560027923010472411158) (lf 8121098305) (lf 8121098305))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 8560226081394077073430) (lf 155659)) (node (lf 130304007577741) (lf 1335374) (lf 130304007577741) (lf 130304007577741)) (node (lf 963880284776317062) (lf 864790089736650804) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 1130517867491098672) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3211591) (lf 7674674293757002055728) (lf 13624500363)) (node (lf 132503030849709) (lf 864791188308672528) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028197523471) (lf 7822338327135587500096) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 1107963582786486286) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408773) (lf 3449251) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 819741998834958366) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 14227767374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 1107994369112064070) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6778429477) (lf 1080959579020197934) (lf 6778429477) (lf 6778429477)) (node (lf 1548461) (lf 116559775957036) (lf 1548461) (lf 1548461)) (node (lf 16980353229) (lf 1130494775330652172) (lf 16980353229) (lf 16980353229)) (node (lf 1112522164304265398) (lf 7674593210272011567118) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 14362632278) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 116560312827956) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 1130517868833275972) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3424597) (lf 9076870037741356564528) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 1135017065582231568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 9298122889031309770816) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 1107967980832997398) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488007) (lf 105564055535632) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 1008893184392675358) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 117661971955796) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 6051207673089068548108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005338427527) (lf 12215148598) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1130504671069667342) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712114409) (lf 6051207677487115059220) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 8781541981979301953572) (lf 13221666949)) (node (lf 96218744414351) (lf 16912769148) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 9150449851752004452406) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 1130538760359821392) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911371) (lf 3473761) (lf 9076843020541638803512) (lf 96217938911371)) (node (lf 103916265447589) (lf 1080981565829988368) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353737) (lf 1080973869248528456) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436268718) (lf 1044926382142717990) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1220749) (lf 1335312) (lf 1220749) (lf 1220749)) (node (lf 136352328261812) (lf 123155906297886) (lf 136352328261812) (lf 136352328261812)) (node (lf 136354475966664) (lf 9298240000213807661152) (lf 136354475966664) (lf 136354475966664)) (node (lf 139104933028069) (lf 7305703363693911605260) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7046897713) (lf 12885450816) (lf 7046897713) (lf 7046897713)) (node (lf 1630403) (lf 918829986730311726) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1130533258775068692) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 8560172037099036901396) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 7674638259462424887334) (lf 11208417415)) (node (lf 62125695688749) (lf 864786790262095888) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724033677) (lf 9298113876334496874550) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 882782501905924108) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331250700) (lf 3244399) (lf 9076870070726705397868) (lf 1225023082331250700)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 1135019264605536332) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695729) (lf 1062950676256882744) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999903581552427150) (lf 10940039198) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2056371) (lf 100067101294636) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 101164197019675) (lf 2056395) (lf 2056395)) (node (lf 66528440148023) (lf 6493929531958414721038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 59926403915789) (lf 1008918479804039244) (lf 59926403915789) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 117659421818926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 936838890701586468) (lf 1876069) (lf 1876069)) (node (lf 1729448235124916288) (lf 6789194535126662774806) (lf 1729448235124916288) (lf 1729448235124916288))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 6789149506826970382372) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1008922871206674499) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 9150449850652492824628) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1130537658700693552) (lf 7449944167) (lf 7449944167))) (node (node (lf 42332338626571) (lf 3457353) (lf 9076626843361478115376) (lf 42332338626571)) (node (lf 131953275027628) (lf 12214255632) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535523156041) (lf 1008911876090347584) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 1044916486538067988) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 3391869) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 9297978755151535980574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907479) (lf 1135024762163740750) (lf 65427317907479) (lf 65427317907479)) (node (lf 1085498367919587504) (lf 1098992667415445584) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 125905692565637) (lf 13087653934) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592311) (lf 8855446056262632734764) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1130512367516958732) (lf 6510338135) (lf 6510338135)) (node (lf 8121147497) (lf 7305703364793423233038) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8707691955289546227748) (lf 4630618117)) (node (lf 91277957880799342247591950) (lf 15033172003) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012101) (lf 9150593965840568942644) (lf 15638012101) (lf 15638012101)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959))) (node (node (lf 25839664226315) (lf 3359063) (lf 8707746009480191049784) (lf 25839664226315)) (node (lf 64325255864341) (lf 13690830864) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 9298167925027583557696) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 882795696045457444) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 5234778128) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120639541) (lf 10603839518) (lf 8120639541) (lf 8120639541)) (node (lf 16711868629) (lf 9150666041026793046100) (lf 16711868629) (lf 16711868629)) (node (lf 68727597867093) (lf 6789140486433576091660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1035923583015338118) (lf 900827140743299136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806208975238779568176) (lf 7896026214343152943150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 1130531059349127182) (lf 843877) (lf 843877)) (node (lf 1121531563521933496) (lf 8559964871516177481748) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 8707800041680603316260) (lf 2617368583)) (node (lf 131403384938639) (lf 819741997224149008) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 9298059833138968330294) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 1130538761970434152) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95667109314694) (lf 3162467) (lf 8781695121958818873412) (lf 95667109314694)) (node (lf 134702591025317) (lf 1135030259721961488) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430984) (lf 117661166649416) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946281) (lf 882802293115224112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1810573) (lf 819744752982736926) (lf 1810573) (lf 1810573)) (node (lf 516139) (lf 9298275992726942973982) (lf 516139) (lf 516139)) (node (lf 778315) (lf 138553498501216) (lf 778315) (lf 778315)) (node (lf 136905641074869) (lf 7674674273965792755724) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1400875) (lf 1080973874818842696) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 954858784151945262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1130504671606538262) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 8560226080294565445652) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9195012228) (lf 3440961) (lf 9076590809066900946982) (lf 9195012228)) (node (lf 35737416622097) (lf 954858784151683088) (lf 35737416622097) (lf 35737416622097)) (node (lf 121509793800333) (lf 9150593966940080570422) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 1062926487001071628) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8264925058224903012382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879316) (lf 116561923440716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584161873) (lf 891820487486259268) (lf 7584161873) (lf 7584161873))) (node (node (lf 1843393) (lf 878297596391964716) (lf 1843393) (lf 1843393)) (node (lf 4362575917) (lf 9150449846254446313516) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 138001863737412) (lf 6510321741) (lf 6510321741)) (node (lf 13798705064517816729654) (lf 6125057700878335901710) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 90673421238059478307602444) (lf 13691543628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1130500274633703462) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 9076590800270807924758) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 8560036937906308562980) (lf 1204359)) (node (lf 8707709974640019669132) (lf 14227767363) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 109963242962996) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 1130531062167699512) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797105876965343236) (lf 3539277) (lf 8707755012281399296048) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 1008911876090232848) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 12885540928) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 792716006916489238) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 105563719991326) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 1135030259721961550) (lf 14430134471) (lf 14430134471)) (node (lf 1085497268139327664) (lf 1099005861554978920) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1026915284114751620) (lf 12080930868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309023) (lf 9298239971626505338924) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1130534357749841932) (lf 6376054815) (lf 6376054815)) (node (lf 8121131065) (lf 7305739393590442262542) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 8560172045895129923620) (lf 9463472261)) (node (lf 97318524510351) (lf 1117024662070427760) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399305) (lf 9298276004821570879540) (lf 14027399305) (lf 14027399305)) (node (lf 1908841) (lf 1130533262130511942) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3359067) (lf 8781541992974418231352) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 136347495546896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461298487368) (lf 131954281152576) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110620845065368920025317422) (lf 1062939681140604964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870386419851398) (lf 123156241842192) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 116558836432926) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101239497) (lf 136353669906516) (lf 15101239497) (lf 15101239497)) (node (lf 112434676557187077582389332) (lf 8560027917512914272268) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3825524773) (lf 963877535526600768) (lf 3825524773) (lf 3825524773)) (node (lf 12953559217) (lf 8265006131814288850990) (lf 12953559217) (lf 12953559217)) (node (lf 827427) (lf 1130538755930636302) (lf 827427) (lf 827427)) (node (lf 2056427) (lf 7231862348601457147924) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 8707908128071660404772) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 1116979577059786768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 112162400469046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 1130537662861443182) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 26939175854093) (lf 3178857) (lf 8707908152260916215888) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 16107044880) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 9298239987019668127816) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 1062946278210371632) (lf 7584211049) (lf 7584211049))) (node (node (lf 34636696838159) (lf 107212987547678) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 8264925065921484406828) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 138555109113976) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 9076626823570268815372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15772000427) (lf 13423370312) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 1116988373153202222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515)) (node (lf 8389533793) (lf 6789140491931134230550) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13422895238) (lf 3547567) (lf 8560172046994641551398) (lf 13422895238)) (node (lf 7583703085) (lf 11677319184) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 9298239977124063477814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 747675612596191246) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 945853788350218387) (lf 3277173) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957911) (lf 95668115193886) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416787) (lf 9150593979034708475980) (lf 16443416787) (lf 16443416787)) (node (lf 111225344864161882050265136) (lf 1071964472581406788) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 417827) (lf 1135014320024813612) (lf 417827) (lf 417827)) (node (lf 8389107757) (lf 8265060173910305767468) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 138002669043792) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 7305649321597894688782) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 95119232770189) (lf 116561319460942) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768226848834) (lf 9298276001523035996206) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906709733) (lf 1130517866820010022) (lf 15906709733) (lf 15906709733)) (node (lf 3482023) (lf 8560117995003019984918) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8560172038198548529174) (lf 155653)) (node (lf 130304007577765) (lf 131954482479182) (lf 130304007577765) (lf 130304007577765)) (node (lf 127007083520135) (lf 8855256909476329340980) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 1130504673351368752) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3293509) (lf 9076861025044543668262) (lf 13624254603)) (node (lf 7583703057) (lf 1116991671687872528) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 8265042170506912530496) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016382146554406048989228) (lf 1044913188003184654) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 98966650126366) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416725) (lf 9298276018015710412876) (lf 16443416725) (lf 16443416725)) (node (lf 132507192074417) (lf 1062958372838277190) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1351717) (lf 107214061289518) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 11543363628) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 138005219180662) (lf 14832804045) (lf 14832804045)) (node (lf 1117028513516011702) (lf 9076536752677232869390) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 1597579) (lf 3408159) (lf 7674638258362913259556) (lf 1597579)) (node (lf 26941189316623) (lf 1135024764781297750) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 12080234548) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1130537659237564472) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3244369) (lf 8707908134668730171440) (lf 112711552835723)) (node (lf 12282388627) (lf 918844280247222288) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434513) (lf 116561118134336) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 1044917586049695766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488019) (lf 86865915133968) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 9298077834343338311710) (lf 4362543159) (lf 4362543159)) (node (lf 14430036119) (lf 1135043453861691470) (lf 14430036119) (lf 14430036119)) (node (lf 16577880275) (lf 6051171644292049518604) (lf 16577880275) (lf 16577880275))) (node (node (lf 88859811120685952352403462) (lf 1008913531129298998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 123160269340830) (lf 1130493675953225742) (lf 123160269340830) (lf 123160269340830)) (node (lf 16712130793) (lf 9076626824669780443150) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11074117765) (lf 3440941) (lf 7674737337554715590692) (lf 11074117765)) (node (lf 105015240155279) (lf 16644333688) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302231115) (lf 864791189248278582) (lf 5302231115) (lf 5302231115)) (node (lf 8121032777) (lf 1130533262801600592) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370651179753903570950) (lf 3375457) (lf 9002947957855609290808) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 1135023662652096528) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 8855355999663247949896) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436268774) (lf 882796795557085222) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 18790940694) (lf 136347495456784) (lf 18790940694) (lf 18790940694)) (node (lf 1116998273120780468) (lf 8855446048566051340318) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354475983060) (lf 136353804124246) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104664576213) (lf 6494001588452941152268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825606693) (lf 1135012670153392192) (lf 3825606693) (lf 3825606693)) (node (lf 614467) (lf 900815588220796974) (lf 614467) (lf 614467)) (node (lf 942147) (lf 1130512368053829652) (lf 942147) (lf 942147)) (node (lf 114852565098911132447113276) (lf 8707691946493453205524) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 6789194543922755797030) (lf 10134610055)) (node (lf 3288719405) (lf 1008900880973791248) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 1135007169977630774) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 747674513084563468) (lf 7449960523) (lf 7449960523))) (node (node (lf 1225023080250851340) (lf 3260781) (lf 9076870055333542608976) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 7822194193255813709854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 1008918473160114252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856716849) (lf 891813890416492600) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546511) (lf 1116979577060089886) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 137999716253732) (lf 2056415) (lf 2056415)) (node (lf 9298276040562678857908) (lf 5534689832924518449166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 26941055082509) (lf 954875284275494988) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 8265105211006091182126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1130511269615927332) (lf 1990819) (lf 1990819)) (node (lf 8120967233) (lf 8707601875600417259542) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 9076861016248450646038) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 639043) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1130531061630828592) (lf 15369543845) (lf 15369543845))) (node (node (lf 909820592747806859) (lf 3227975) (lf 8560118009296671146032) (lf 909820592747806859)) (node (lf 132504104607919) (lf 100060793061392) (lf 132504104607919) (lf 132504104607919)) (node (lf 100948774286038799349235726) (lf 8265060184905422045248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 675621317093015572) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295670933) (lf 3187075) (lf 14295670933) (lf 14295670933)) (node (lf 135801968320663) (lf 8264961087021922041886) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1008923970718318670) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 1044949471886901328) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88255274414894044026257412) (lf 1080971124630487086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 1810637) (lf 1130500272888872972) (lf 1810637) (lf 1810637)) (node (lf 2039929) (lf 8781397854696597929998) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3522847) (lf 7305739405685070168100) (lf 1089541)) (node (lf 61027123585063) (lf 14362001475) (lf 61027123585063) (lf 61027123585063)) (node (lf 13490512009) (lf 8265105214304626065460) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 1130531062973005892) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758734477) (lf 3473749) (lf 7305793459875714990136) (lf 13758734477)) (node (lf 1482805) (lf 13422362640) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 117660629778496) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 747687707224096804) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532423) (lf 109964249595920) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 1080950779504345118) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 9150593983432754987092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 6789077436038792790028) (lf 2007157) (lf 2007157))) (node (node (lf 127005875298439) (lf 12214362166) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592313) (lf 7084369475098456277038) (lf 4362592313) (lf 4362592313)) (node (lf 1843423) (lf 1130511268139532302) (lf 1843423) (lf 1843423)) (node (lf 136905641238713) (lf 6493929535256949604372) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 9002902910864219226148) (lf 13221798021)) (node (lf 131403384971431) (lf 16912449603) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 9298023804341949300790) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1130533264412213352) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938911367) (lf 3490145) (lf 9003074058645175894072) (lf 96217938911367)) (node (lf 103916265447573) (lf 1117010363385823248) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 13422411848) (lf 123159329734856) (lf 123159329734856)) (node (lf 131957436235950) (lf 1062940780652232742) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1548437) (lf 548880) (lf 1548437) (lf 1548437)) (node (lf 516157) (lf 9150666011339979096094) (lf 516157) (lf 516157)) (node (lf 778333) (lf 131956428636256) (lf 778333) (lf 778333)) (node (lf 139104933028053) (lf 7674638245168773726220) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1333096279248781348) (lf 13087801408) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1663171) (lf 8265060175009817395246) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1130534358286712852) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703804) (lf 9076680871163843870740) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8560081975002093977638) (lf 13355901063)) (node (lf 4362477615) (lf 900815587817930768) (lf 4362477615) (lf 4362477615)) (node (lf 130306960662733) (lf 8265105215404137693238) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 891789701160681484) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 7084333437505344225310) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 13690847308) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 1071957875511640120) (lf 7584194641) (lf 7584194641))) (node (node (lf 1581215) (lf 10603749406) (lf 1581215) (lf 1581215)) (node (lf 2056363) (lf 7822284272944942678060) (lf 2056363) (lf 2056363)) (node (lf 1126021967398977738) (lf 138001058431032) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13798705064518622167094) (lf 6789077437138304417806) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 90673421238059478307651620) (lf 1080976071694614604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 8855446057362144362542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1130517866685792292) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7674638250666331865110) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 7231871364596804927524) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1080980466318344259) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 9298023803242437673012) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1130511270958104632) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217674763) (lf 3391821) (lf 8560172052492199690288) (lf 42334217674763)) (node (lf 131954281685166) (lf 918839882200645648) (lf 131954281685166) (lf 131954281685166)) (node (lf 53331750412365) (lf 1080969471202017344) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 1062930885047582740) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691175955) (lf 3416479) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 14362001486) (lf 65426780905495) (lf 65426780905495)) (node (lf 8892402629997261095088) (lf 1107999866670202960) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 125906229436549) (lf 900827139937992756) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 9298167914032467279916) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 1130517865075179532) (lf 6510338127) (lf 6510338127)) (node (lf 8121147449) (lf 7674638246268285353998) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9076626836764408348708) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 15033720928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490495625) (lf 9298167918430513791028) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927))) (node (node (lf 43431850270727) (lf 3408215) (lf 9076680890955053170744) (lf 43431850270727)) (node (lf 64324987297813) (lf 117653516173328) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 123158187999296) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856700463) (lf 891802895300214820) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963857191810515078) (lf 10939383824) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532537) (lf 8855392005370522796062) (lf 532537) (lf 532537)) (node (lf 15101255881) (lf 9298239993616737894484) (lf 15101255881) (lf 15101255881)) (node (lf 68727597867061) (lf 7231862344203410636812) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1035927981061849222) (lf 105564055650368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575609) (lf 8264961095818015064110) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 1130533258372415502) (lf 876645) (lf 876645)) (node (lf 1024123) (lf 6125057704176870785044) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 8781587017975575740452) (lf 4764852231)) (node (lf 131404458745999) (lf 864777994168942608) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 109963377180726) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1130534364192292972) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95668115988618) (lf 3195235) (lf 9076861041537218084932) (lf 95668115988618)) (node (lf 134702591025301) (lf 15033171984) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 9150593976835685220424) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584211053) (lf 891809492369981488) (lf 7584211053) (lf 7584211053))) (node (node (lf 1810621) (lf 864780749256523806) (lf 1810621) (lf 1810621)) (node (lf 1007679) (lf 136350046027806) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 9298276037806919712880) (lf 1007711) (lf 1007711)) (node (lf 139104664461525) (lf 8560117989505461846028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154485291) (lf 1117002666804314179) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 963865983540903982) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1130511268676403222) (lf 1925351) (lf 1925351)) (node (lf 8389599345) (lf 9076861015148939018260) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 109960357789828) (lf 3473729) (lf 7674674288259443916838) (lf 109960357789828)) (node (lf 62125695688721) (lf 1008901980485435408) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 9298167919530025418806) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1107962483274858508) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 8855220868584682405918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308434414017740820) (lf 8265105227498765598796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584161841) (lf 936856483760046148) (lf 7584161841) (lf 7584161841))) (node (node (lf 15033958558) (lf 864785697394393132) (lf 15033958558) (lf 15033958558)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 138001997955142) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 6493992582353198022670) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 97318390292645) (lf 13690830915) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834058006599) (lf 9150666020136072118318) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 7231952421693516349462) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 9076545771971115532324) (lf 1335431)) (node (lf 8707709976289488437388) (lf 14228676692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1477237857281687620) (lf 8265060178308352278580) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449927719) (lf 1062950674377408539) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 8560226095687728234544) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 1080969471201902608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434569) (lf 8265096213702441074752) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 828744803935518742) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3691175943) (lf 3383707) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558581) (lf 109961766567966) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 15033172046) (lf 14430134423) (lf 14430134423)) (node (lf 7986913395) (lf 1108013060809736296) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682161262724) (lf 13087703092) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 131952938975276) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 1130537656284774412) (lf 6375989279) (lf 6375989279)) (node (lf 66528306077753) (lf 7674674275065304383502) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 8707745998485074772004) (lf 10000343173)) (node (lf 131403519221931) (lf 16107044899) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 136351522422836) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032805) (lf 1130534361642156102) (lf 8121032805) (lf 8121032805))) (node (node (lf 25840603750411) (lf 3391835) (lf 9002902921859335503928) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 138546787237904) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553310987325458780586000) (lf 9298276011418640646208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503521126143666798638) (lf 1071946880395362340) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3825393685) (lf 123151745310736) (lf 3825393685) (lf 3825393685)) (node (lf 136901614297269) (lf 8265105202209998159902) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950549) (lf 138552693194836) (lf 16711950549) (lf 16711950549)) (node (lf 112434676557187077582389300) (lf 8707601870102859120652) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7046750245) (lf 1008911876090257472) (lf 7046750245) (lf 7046750245)) (node (lf 12953526449) (lf 8855301942174068244526) (lf 12953526449) (lf 12953526449)) (node (lf 876647) (lf 1130493676355878932) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 7305649324896429572116) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3473717) (lf 8781695104366632828964) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 1134993975837704208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 963870381587415094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425608) (lf 1130538762373087342) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361898509) (lf 3211625) (lf 8781695128555888640080) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 1135043453861691408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 131954818023496) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1071953477465129008) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551816850382935736334) (lf 954870333990141982) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 137998105640972) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 8707754992490189996044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745452171) (lf 112155421147203) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 1135002771931119662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1130533258909286422) (lf 1990891) (lf 1990891)) (node (lf 8389533761) (lf 7231862349700968775702) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13422895236) (lf 3178821) (lf 7674737338654227218470) (lf 13422895236)) (node (lf 35737416605713) (lf 864790088797028368) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132620) (lf 131953610063926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 792711608869978126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 7822230222052832739358) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112149942421) (lf 9298167931624653324364) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1098986070345678916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351843) (lf 11544059948) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 112161729380396) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 138004279656552) (lf 15101305045) (lf 15101305045)) (node (lf 136905775308983) (lf 7674584203072756809742) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 130303739125925) (lf 117658683621454) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217785703672605851654) (lf 136351119769646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 1130531060959739942) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 9002839852772854530070) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 7674737329858134196246) (lf 286725)) (node (lf 103915728511117) (lf 136347495546947) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 9150404814656219037748) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 1130511270421233712) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3342661) (lf 7231952435987167510576) (lf 11476787339)) (node (lf 62126769446929) (lf 1135006070465789968) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028331806735) (lf 109964048269376) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630434348) (lf 1062927586512699406) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117110136283283) (lf 3309943) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 7084369466302363254814) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 136353133035596) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507191877809) (lf 1071965572093034566) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3557138469) (lf 954870335063883822) (lf 3557138469) (lf 3557138469)) (node (lf 1548469) (lf 8855392013067104190508) (lf 1548469) (lf 1548469)) (node (lf 16980353237) (lf 1130481581190922252) (lf 16980353237) (lf 16980353237)) (node (lf 9150697582724241866934) (lf 6494001589552452780046) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1335443) (lf 3440927) (lf 8560081973902582349860) (lf 1335443)) (node (lf 61026184060967) (lf 1135024762163740739) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399367) (lf 8265096207105371308084) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 1130538758749208632) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 3342673) (lf 8781695110963702595632) (lf 11610988677)) (node (lf 16308953267) (lf 1008916274136809488) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1062931984559210518) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 95668450738192) (lf 118208171532435) (lf 118208171532435)) (node (lf 466999) (lf 112160789856286) (lf 466999) (lf 466999)) (node (lf 16577650839) (lf 16643981390) (lf 16577650839) (lf 16577650839)) (node (lf 16577880243) (lf 6789041407241773760524) (lf 16577880243) (lf 16577880243))) (node (node (lf 100617059360903) (lf 1116992774085738550) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 9150395804158429397038) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 8781587005880947834894) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 131404458762415) (lf 16643981379) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772262603) (lf 7822284278442500816950) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820872) (lf 1130534362313244752) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 9076734934150581715000) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 14227767312) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 9298077857433082495048) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796782) (lf 891803994811842598) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18790940692) (lf 138549404860432) (lf 18790940692) (lf 18790940692)) (node (lf 136351858475188) (lf 9150593953745941037086) (lf 136351858475188) (lf 136351858475188)) (node (lf 136353804878024) (lf 138552827412566) (lf 136353804878024) (lf 136353804878024)) (node (lf 139104664576181) (lf 8707610877302113878028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7046832165) (lf 1135014321366990912) (lf 7046832165) (lf 7046832165)) (node (lf 680003) (lf 8855337970971087274030) (lf 680003) (lf 680003)) (node (lf 942115) (lf 1130517865612050452) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 7305793440084505690132) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 7231916401692590342182) (lf 11208351879)) (node (lf 35737416622125) (lf 1116987273641295888) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 12214452278) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 792710509358350348) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750796) (lf 3309933) (lf 8781713156148537688168) (lf 10035389090457605750796)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1080976068271784012) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 936849886690279480) (lf 7584194665) (lf 7584194665))) (node (node (lf 14966579351) (lf 1134996726899245086) (lf 14966579351) (lf 14966579351)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 137999850471462) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 6051198666989325418510) (lf 2023543) (lf 2023543))) (node (node (lf 59926672416805) (lf 963882476215304259) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907840311429) (lf 8855401021365870575662) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 1130512369127571492) (lf 1597603) (lf 1597603)) (node (lf 7584096321) (lf 6494001593950499291158) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 9076870023447705403414) (lf 1106053)) (node (lf 130304812884133) (lf 1597518) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 1130533260654116912) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3293511) (lf 8707691961886615994416) (lf 1155085)) (node (lf 132504104607917) (lf 1008906378532012048) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465358) (lf 112163071557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 891794099207192596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087049461892) (lf 3219847) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 8855256897381701435422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1080981565829988430) (lf 65426781003799) (lf 65426781003799)) (node (lf 132506789224625) (lf 1062963870396416080) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99517413499013) (lf 11678277678) (lf 99517413499013) (lf 99517413499013)) (node (lf 2072765) (lf 8855401020266358947884) (lf 2072765) (lf 2072765)) (node (lf 2072797) (lf 1130504670935449612) (lf 2072797) (lf 2072797)) (node (lf 8121147509) (lf 6789194530728616263694) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 7674674287159932289060) (lf 1409392645)) (node (lf 61026049777679) (lf 14362894422) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 8855401024664405458996) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3490133) (lf 7674728341350577111096) (lf 918828891447050372)) (node (lf 31339638464533) (lf 112155421147152) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 8855446067257749012544) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 792723703497883684) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 112155286855696) (lf 118209782210711) (lf 118209782210711)) (node (lf 466997) (lf 1116979577060179998) (lf 466997) (lf 466997)) (node (lf 15101255893) (lf 9298167936022699835476) (lf 15101255893) (lf 15101255893)) (node (lf 68727597867123) (lf 6125057699778824273932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 819750800901554310) (lf 13087719478) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592305) (lf 7527091332868290822190) (lf 4362592305) (lf 4362592305)) (node (lf 1843421) (lf 1130512367651176462) (lf 1843421) (lf 1843421)) (node (lf 16712114361) (lf 7305586274501646270484) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1105927) (lf 3408175) (lf 9076689887159191650340) (lf 1105927)) (node (lf 131403384971407) (lf 16913031292) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921869) (lf 105565330604086) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 1130534363923857512) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 783713206178758790) (lf 3514795) (lf 9076861034940148318264) (lf 783713206178758790)) (node (lf 134702859493557) (lf 14362001424) (lf 134702859493557) (lf 134702859493557)) (node (lf 131955422757064) (lf 8265096218100487585864) (lf 131955422757064) (lf 131955422757064)) (node (lf 131407344877742) (lf 1071947979906990118) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1810581) (lf 1597456) (lf 1810581) (lf 1810581)) (node (lf 499755) (lf 9298239963929923944478) (lf 499755) (lf 499755)) (node (lf 761939) (lf 9298276029010826690656) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 8560081960708442816524) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1333122668064800806) (lf 918844288233209928) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 1728707) (lf 8855355985369596788782) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1130537656821645332) (lf 1990885) (lf 1990885)) (node (lf 1139548161054572732) (lf 7674737328758622568468) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 8781442903887011250214) (lf 13356032135)) (node (lf 3288719377) (lf 918829986595848208) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323533) (lf 8855401025763917086774) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 936825697434468364) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 7379481342685233922078) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 8265096220299510841420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584194609) (lf 1098979473275912248) (lf 7584194609) (lf 7584194609))) (node (node (lf 1843359) (lf 13087522846) (lf 1843359) (lf 1843359)) (node (lf 1126004373065187498) (lf 8265006130714777223212) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 107761266884635) (lf 1810525) (lf 1810525)) (node (lf 13798705064518622036022) (lf 7674521152677973508110) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 90673421184014633310388236) (lf 1080976073842098252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 9150593962542034059310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1130533259848810532) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8560081966206000955414) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 7305658340891777351716) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1135023662652096579) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 105565196386356) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1130512370469748792) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740152582149) (lf 3457357) (lf 8781532981377116962864) (lf 24740152582149)) (node (lf 131954281685164) (lf 105558351282192) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843434573) (lf 1116998268757852224) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 738672811387944982) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838659603) (lf 3441021) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 1080987063388209230) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1085498367919390896) (lf 1062977064535949416) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810742502000967812) (lf 1080962877555081268) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592287) (lf 123156845821996) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 1130531059214909452) (lf 6510338079) (lf 6510338079)) (node (lf 66528440295481) (lf 8560081961807954444302) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 7305793448880598712356) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 15033172035) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 123157382692916) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1130517868967493702) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3424599) (lf 7674737348549831868472) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 123151745400848) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843385361) (lf 9150666030031676768320) (lf 62127843385361) (lf 62127843385361)) (node (lf 61030076637231) (lf 936838891574001700) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 963870386419851410) (lf 116553870237712) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120705081) (lf 9150539910550412492830) (lf 8120705081) (lf 8120705081)) (node (lf 16711950551) (lf 131955623329876) (lf 16711950551) (lf 16711950551)) (node (lf 66528305913909) (lf 7305649320498383061004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8486322024707295297670) (lf 963875884313002048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575601) (lf 100067235512366) (lf 12953575601) (lf 12953575601)) (node (lf 942181) (lf 1130534357884059662) (lf 942181) (lf 942181)) (node (lf 2072827) (lf 6493992585651732906004) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 9002947946860493013028) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 86866653331472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 7896125297933001785398) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 1130537662727225452) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95668115988614) (lf 3309923) (lf 8560226107782356140102) (lf 95668115988614)) (node (lf 103915996881045) (lf 1117024657037197328) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 936845488643768368) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120958896734348) (lf 878307491057238046) (lf 120958896734348) (lf 120958896734348)) (node (lf 417835) (lf 138549069316126) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 136355548954736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 8707691942095406694412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745468587) (lf 1135017070347386952) (lf 11745468587) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 1008901980485697582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887)) (node (lf 8389599329) (lf 6125057705276382412822) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 109960357789828) (lf 3506497) (lf 8560118003799113007142) (lf 109960357789828)) (node (lf 4362477613) (lf 1116988373152940048) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 123157516910646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 675618018558132238) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9150368773764572102686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 117661435084876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129454063665) (lf 1044942874817134660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 900827139401121836) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 109962706092076) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 114358336749595) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538359) (lf 6789140487533087719438) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 97318390292621) (lf 13691805772) (lf 97318390292621) (lf 97318390292621)) (node (lf 56630687948871) (lf 9298239972726016966702) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 1130511269750145062) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 7305739397988488773654) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 6789194542823244169252) (lf 1597575)) (node (lf 1433647) (lf 1080981565829988419) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 8855355988668131672116) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1130533261190987832) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797121270128132100) (lf 3457359) (lf 8707800048277673082928) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 1116998268757737488) (lf 12282405043) (lf 12282405043)) (node (lf 44535523123217) (lf 8855392024062220468288) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 882787999464062998) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838659591) (lf 3178881) (lf 5838659591) (lf 5838659591)) (node (lf 3825655861) (lf 918821190637289502) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 1117024657037197390) (lf 14967038151) (lf 14967038151)) (node (lf 16577896691) (lf 1071986462813962348) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 9298276000423524368428) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1130538755796418572) (lf 15101321431) (lf 15101321431)) (node (lf 8121032761) (lf 8560117990604973473806) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 8781532974780047196196) (lf 11074084997)) (node (lf 105015240155303) (lf 16107462768) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012041) (lf 138550545711156) (lf 15638012041) (lf 15638012041)) (node (lf 7047258185) (lf 1130537660177088582) (lf 7047258185) (lf 7047258185))) (node (node (lf 43433863536651) (lf 3440987) (lf 8560226100085774745656) (lf 43433863536651)) (node (lf 101716973740197) (lf 638992) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901283135817486237712) (lf 136352327729216) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503521126143398363182) (lf 1098968478159634468) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 153935386165268) (lf 131952334995472) (lf 153935386165268) (lf 153935386165268)) (node (lf 136902151184567) (lf 8855401012569777553438) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711852233) (lf 8855446079352376918102) (lf 16711852233) (lf 16711852233)) (node (lf 112434528969722038816768052) (lf 8781388846397831544844) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3825606695) (lf 1008913531800387648) (lf 3825606695) (lf 3825606695)) (node (lf 869299194305118384) (lf 9150449847353957941294) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 1130494775867523092) (lf 942183) (lf 942183)) (node (lf 8389566573) (lf 7674584206371291693076) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10134560903) (lf 3506485) (lf 9003056033251550101540) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 10603446288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 1008906378532208694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621465800) (lf 639588122027474956) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 44533509398543) (lf 3309929) (lf 9003056057440805912656) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 16643981328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 136352864600136) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 1098975075229401136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960965571011592206) (lf 963859941058854942) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 137998239858702) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 8707800028486463782924) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15772016811) (lf 112163272900684) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 11677581358) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1130534358420930582) (lf 1925315) (lf 1925315)) (node (lf 8389402689) (lf 7305649325995941199894) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1006739467) (lf 3195205) (lf 8560226090190170095654) (lf 1006739467)) (node (lf 62125695672337) (lf 98961281417232) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 9298276005921082507318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 828740405889007630) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5704425491) (lf 3162487) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091751) (lf 8264952079822667284510) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482325) (lf 123158993305676) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107217) (lf 1107993269600436292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1368227) (lf 13087637548) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 1008900880974069804) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 138004548092012) (lf 15101305037) (lf 15101305037)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 130303739125901) (lf 117653516173379) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217821732469624815622) (lf 138550143057966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 9076626829067826954262) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p37740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40e40208074a40b140c9024869923a21a41ac525b877a0a5a911c2f1244549660bc82e705fa0cec0d2821f0521495e1c3836ea4ab1c7c3c0442f8c36122c8de440d879618a4217840ca4a705fc45b52518efa0c52927c5050a95493601e8074a4970dfc10950519d6e478482843ef87920fba924c0c710122232923c6270cb149161b48256a48700f40395241807601ca91fc5fd0cb948f61af8256a45700ec03a45b98792011c91545b78b7216dc2d98515062e0bb4911c88f24461dc291dc48b0d7548e616a85050ec148de16a834aa46b0c241a45233859a0b041b752318cc61a12877c66321dd0bf617e830303ed48be1738348a45b05940684837906e223a915c47507d911ce23984650ad948a611d81f9010e0782913c72306dd48963858658a3370ef414a48d5921e23542e447c98d561abc3e4919aa447230c48347f58fea221247fc90d11fd48863148423243f17fc32e521d8096472a90dc88f0d76230c47752198102034a90bc0d31ef948562fd8658a427089c35d5211860e06d2907c6fd0c4a1b22902c3c924091dce0ef836e8edf1dcc2df876ea40b012c902520d8c5645ba905c915118e16aa904c17f0369481e1e485ff240b10cc1f75203a3fa081e3cc905683ef081c0fb836ea40347e43c683090a4e1e128ffd11d111547f6007801b23f7141416a810e906f230c41b51f3911e47cc32351f98f2641628fbc20b08ea02ba8fac5dd0d9d1476290851d0ad947ce46188dea3e3468446d51ef80de44d28f6c6090a0246aa366c3c90d990c5e30f851507fd0c5618a8363062d47ae2fe87ab0cb947a6028807f001920264828808a3cf004c0078132a3cb003c09a51e38bca175c1208067036510261e58408a3c310fc03d42e580d21032170c2e506ba0b8245bc06f116d477e2918408827700ec0398019015d04de09d801b026d477630a85ef0e3a191c46d890d11fe1db28edc17d008a065a3b2c339066a304a3afc7650b9e1d7a8ecc4c50afe1202423c8f1108d328e39a87371945212e43d884aa3af075411a51d58c1a067a27ec4fd0ad9474e1d2830ea3a303cc09a51cf8b9a1b1a8e6c4a5097212c467251cb81e6043a8e4c10d05bd471e04080ce8f13020405747858f0a175c3c4509fa13e4284369909ca3170e848c548679216219a26dc4db0e5523de48788f6a38b020406851c38302076401551c1803a17a28dfc623237b0f0c1fe48fb8786016c1ff48ed91da23ea8ddc29f06dd46e60bf86310bd146de07c851d09c94666318806103652a1e02e9198950346dc5438733150146de39a8737158946d68d088a0a2d3006c8b451b38f22392a8d8c1d704ad46be71282af1b9d46b648b88ab921622aa8d5c3c9086a01041f751a98bd21ee4392856ca34f189432c4acb9a7e2b2c2518d0ea34b0f041ec43fb87860fea8d1c82f23432434444519f80be01d2390c7b90e4146761e085f108360f628cdc1f906dd1c86390856ca333075c04380cea32f1d643e75195895e039a8c9c149073604640b0519182920e740608162a31f1954263871aa31b1d543a285e8a317075c144825ca313166c0a4811b02be461e28c91858ff2209a8c1cd4d0faa35428c0ccb51a9a1f746a947d18b161f428bfc7b70f9e1f4438f86030bd1002e1468712800b002c002809b88aa026a03ec17d007e182c169819c80f701f4007807aa2fb017c03d517b80960faa3f9c00d0fe61fc28bac06d22e945e60a391779192206e485881aa2eb0f2c2958633082145ce2ff83e8a2e3180432d516f82fe0c140da516d8a0a15128b5c17f0c5606ca8b4c02101a1459e2c18174a2cb0a9c1b751638b0a11f28b0c29f0621457e025810e88170f2c20548fd8c0a11c41f448e9921a23a23fac7f511f945766db856ca2b7183402683eca2b3230c442515782ca04cc01080cea2ab059406a51538e3e1e1a205c525084e102a8a8c6292285453e07a836ea29b012416c810ea273059489c514b847e08e41b75149811203428a3c56d06c2055a8a2c3cb0815450e1e5840ca26b0f2c89a514197421f5c5d1513187420efa411d131104544fe0ab855f06dd44f6246913b8ff620a289cc0d1004204ca89bc6670d8944d631b840ca26718d40da41b782fe06da898c91d118944be0eb825ca25b18cc895c3cb082144a61e586370821449e0bf8637036d44962bf84c508f120164828804913b247444e48e3920a238a891c71f0eb521862bf84788fff1ffc4304921920a2482890c5810712447e3db87d0a23b243c43f48b78c6e06d2459c8e3120a220244fc91d11651fee3fd889e9087245442147f98ff222da88dc37f220d43be2e490ef10f9446643f890f11b9445e33386aca22b216c4858916a227075c12c46618b961e0a32fc65f0b961982888c5d70bba1b12887c5cb0b9a1b12886c31922170da413051098302060c1b7510783ae0862882c4490ad9440e3db838d0d521f4a880c01101a143fe03280d09003200443182f690271fec40880e68ffb1ff440950fd857621c442cc91510b143ee1e683cf0ad943e615f88d2a1ef0a7c469c1d7070a0dba366c60907dd1b2e486883481af1b2c2ea86cc81ab035400c80d690f31ffc43c47ef8fde234c2e4485191e22142426c91d1099244e48a8912a1eb017406850f390de43c648e88229057233c41550ef921a234a876c44708ed) (ReplayFast.packedGroup 6 0x1fde3fb800ca0731774356502f8c46016c24291bca04b18bc204442f80aa10ba80cc05f24810b961e582e49fc305f48ea4fbf82fe466226dc7b909b50f3e1e791b69efb016c8df47d18f6e1f4279cc59d23213ade1e4917a881701b420548fd879223f26f6c3c922e537ae035916e9bd318ac8b8472b8f721caa0f0c18103c106ce0bf81b2836305fc0d8444b879a112a0cfc17d033d06760be819c833305f40cc419b82fa066a0d7c17f035d0fae1e483ea87e30f241f846738f7619ca3e7c7b70f9d1f363db87cc8f971edc3e5440f8796103a155c183055513961e784e4832f05f40cb47d38f6e1f4a1f6c3c907d90fa61e483e894cf01ac899452b8c6614aa483c06b241922ee0c09228911301bc89348878792456a442c58b220521fe02a805b1ee520e623583ec89d30da41b28310812720e482280931d6e13a402f80551efa48b403948399d6e10b49314835900e21f210ec1590191085e10b835f043913a675b84e900c220e441a809290733adc27480611fc2016482288358c6e10b48a144e99fc213a480c47f180c601ca2e3c6d30c8d13a675b805709d116e6031807489d701fc06344e981260ff6216807a87b318bc8a141b580c644d2049c3fd205e414404992010369081e33386aa836b024c82890451d6e4a4c049905123f2024c7f084e91f7e04f481781b5204a081c3c683bd06960d2414f830307b213ac7be42078f1a0ef41a59051059e081a275ceb700ba37b41b7823b24f90f6e8ff91bc87b337b47f084e91f7e04f48178eb7036a4094049878d077a0d2c1a4829f06064a841ed901902f201ec21a9039006e4a940779051208a185c1e183d910da1fdc41c91e924b23ce21ecd04507862244443842f07b2415493b905287b7024c7f084e91f7e04f41ed41b59fc213a47df813d205e024c8288eb7036a406494f91f889d3024c9398eb7205e00f4828920300e50f6e1ed902e87fb49cc04943db9d6e4a7c93a42fb807a4a1a07fc6050b71024e75b92691d6e024c7f080ff251240e402f8a671f7e4114828807b00e6004c17d87a90f5e14e482c9057110a04e217dceb7012603fc18d8145102e247445d85c7204a0ef45338fbf1fc24a2481c8037254a41448228617078637b46f58de9069248d41a5830105f6416495086d10c8e237446d890f121a21fc44483db07b20ffc1fe84eb09d2111428885568127299c7df80ff254a024c82890450c2e3adc6f6922301de070481283bd00f60d241a5843505ce0a7c81c80370fe2191c3688295074a4a823f8c17920a2411430b83c31d6e237446d890f121a1fc441a8889001a06941fe821f2516414482286171d6e01cc008803b1e72241c90b52a1852a234c14b4a679d6e00f45338fe1250f017c0394a679d6e03fc2e3902500f610d481c8a6700ba3df4822809324464a940bc90510c2e37b41de814b06920d2c79c8033120e191c368925d852a0a5c87bc3a521ed299e9218eb6920f0f0c46e88db121e24343f8888923d2045c1ff45c7812606d60e0905081ff414404981c3205d024e82890451d6e406403080930826105c92e4093a032024c07f415580c205fc8cc8631049a09440da40ff9d6e3efc01e809580c201ca049d01920a2411430b8093012a223c46188df20324144952864702fe3adc82886f50db6409482a82432331025675b929f20b2018482890450c2e0f0c1ff83170a1a3f84182928681273adc030902f027a3f84899902f254a04f47f08eb700c2414482286170786416495192a1204a4a24920807320723ce4008802d02aa14341ff888b111e0c9c19a890f118621fc3f8890707b60f643b880ff0b8e003404a807f0126299c7be8a9f0512059406752a59d6e41442f785f120ae47b481c52a3a05e04f47f090451d6e4a8c812928900f640e429c8154a54740bc950c1cb20a14a4e20b929320714a7e0309210a53b21b441c529b875205d294cc44908f94a5e1d38348a0a71c0482941b5836a4a5617c836ea52747b4103529180ba01d2947c05d251b01cc00880d2a51702fc94552779d6e37b4226845924ee3ce2945c05d1ef9488e828861707861ea43d7905920ae1c7428a9223062d22161738884a513010421a919e910b1c742f78617078600dc27683db110a230c483876ca50b017c94252879d6e4a1609c801300e54a0e3b387b2a4ef07dc09d513382fe0c3489941559d6e017c0398013002e490479c803720a217c430b83c31bda04d409c83a702ce05941858f7d24ee222c447890f118621fc46f83d907b6191c226845909ce13b4368905320ae180c3e485dd0cd619a48db836f02aa15b293bc17f24ee10bc0d9863120a944068808072a2a71e8c8a95281860e1ea41a4527f82fe0c1c31a81b0a4fb021c069521182fe48428efc63323bd22a648a88a881f31c842b680f909c9141e105829689fb141c27e527b87820f6a914c66b245149e61c4836ea4eb49d482c52778482090c7be842f20a922de0bf88b688230f2c0378410a4eb1e4c82848b7860a22da939c79f20a149c6034912aa417482c45452118c6a4842937c1ff06dd49b60379128a4d7168c296452b879601b4295840ea4d3104c03d48e1921e2382933c5f709da1cfa932c1590269498e03d8eb6900f243440348eb920a23aa930c1e90be6116491852058bfe481292fc165026948b6008922ca4bb)) (q (ReplayFast.packedGroup 6 0xef4403800d1f7a052c79b80dd159a044c061400d8c320f04029817901de00dc5668f3722f6467443e86cb001a02fc0d2505fa07a104c2168fdf0f3e40b41de880723363ef40a5905f1e6d466e30c83c100a605e40778037159a3cdc8bd919d10fa2204365800d114a069432080b3097d417e06e92be800b406400280dd085a3cda7f2cfe520bb114c8ce504da3f212fa002c005202f10b480b4005a07a0f4402f817900a610b48238f370066001281ec42d254902f603d843f017940de06e809a91b3017c80c92871e6a004c03f9293026903162fe86270f42196205ec07b0826024c1fe80bd1b4a3dcc7bf8f7b245a10d443f8f790be24aa48938f252032498c7b488db0d9646840e183171eee3e141de87a9069249641a540bd87fa01ec2098093086a40dc1e1848500aa03140bc922d205e02f4445889101ba447494e88d920763cec80c8fe31592416c105813b089a052c7e0803701de46943f985f70166417c0d282e705d240c41de87af06912b2622985f3234a00dc95b48d9890a0154062902f2342236c44688eb245a4ac456481c3209a0ef43fb903d04160a5c14886d10e02087c323903f0b6a2362564c48500aa031481791a111b6037491687f71e69031680d90150c2e17c48de91a111b6498a05ed03700aa1214209922d205e222c446889110062024452929d017a031481d8fe301363cec56480c902320692564c21f045e417495c905b08a61bb425f409b80fe00cc04d40c5882640dc05e902f2342236c4468809111644749168055090a4ac40e1904d077a031456480c9043e08bc14a92bb0da217c43234ac995923f747f2814b1f5700dc7d540c588263cac56480c5019201fc10f822f1e7a0a543808f3ea09b40ac3fbc5f124c502f681791a111b6224494e888d1012222c916817900aa12141e1805f20321fdc05e92b1018a032403f821f045e3cf479f81c30e02466c1ed50378826411c80b90370c32014c0e185f1205a0ef495e80dd1e6e40649209263209a3f7a95ec413202e411c30c9037038640b41de85f100a64af47ef8ac901863cdc9209263209b237446d88e1223a1b2c40381a5043e0a4414a81e304161b4482484530d1246743df8037209a47f47de480785ce0bc41a487a9209d030e03f91270066115443e8881100e2014061809d043e078c1484ac982b205d42d3811b15914afe029883502262b3295ed037202e014c0bc904700be40649438f37005a00160029264a57740f481f92b984161c041494fe59fba3f948ce820b089a04ea05ed11d00a605e40ac8135026e474407682e7034a02f43f9802f1e6a00dc794402fa24e00bc7dd517b889a114c09d820b20912b361e0805302f245ea564cacd0a822b2241ac07f106a449a95bc14b1f811fde02f92411e7601fc0628159026a47440768fc1005e1fda95ac5810f954ace2f686e923e54ac62f686e90c8d4abe02f91d0a55b18bc89552aba4823c92932c3c100fe449c019926510f94aa688e88dd24c54a9e1059032a4cb201c00680c501da4992952c435206d4a8e2bf8476a5270564062517b80fe00cc8bd43dba0623ccc1ed902aa517409c81083db1e6149f608380faa24f00cc8935277862e3e1293ac5f724f549ce28183eea4c71bcc3235261874e05aa91dc35b063148e62ff83eca45b186431190468b7301042dc4fd79fae3f8c0e08fd8a4530a8407d522580c201da911c6270f42495290bc2a501f5247648e90312026070480f517ba2f6449a906c0330c2e449c901d1ff07fd0f6e01991270c2e0f6a900c06112293cae7958fe31fbe3f7430b848500aa00cc1ed9126a3f3229444051e9890e121482551dd8a121b328eac063228946fe224808ca21b0e9488651b788aa46922d9d1a50b6646f28ccc7ab0a15465e06f80dd1e61001624290471e6e40dc80b807f0782449c0bc805310fa220400688050009464637b86dd1eea24547c1517b801a21f282ad055205920d641a80c4a2e70154817888d10120314064807f044a3cc28b8d047202e0704811516f9e5e115480a515ba05611547995133a2663df28abc6172379229e94e88a6a27318bc20751358c2e1bdc8de9133a36a130a893c4552339440e30283eca0b300bc3f95057874a0c4282ad0230396411a829d0451ef6121c8255051a2221e02822c48509063e0a48ec91d204e06fc80d491d8386072c80849158486243e31881b2921b408c37b904692170b9c09b49058c6e103a478c629081d1f2630187c881f343ec07c48d98c3648ea2dbc0590b6d235e3c891dc919f01948ab48cd80ca44e241cc3c91071230e02e807291831b6493048bf8bf6489245ec7af24710c5e1e1831690f71edc8cb415d829205720b1c14902c51f163da87c4831b05dc0c643d587820f521ebc3c107ad0f761e083dc82c305240b0415f8292057a0d2c17903490ffe1e183fe905b21ec416482190f6208240ac87b102922be46788cc9133233c457486d919e226240fc8cf103d1fde43687f6911f230c447489791e2225a449c8f1112520fe478883e902323c4408485b9216216a41ec90b10791fb648a87ec86b324541ac4895922a2252431c91d10c5229648288a49007243c401429d921a0a72006c90d0019172646c85c890d7235c2e445579182155a42ac8bf0aad1fb645e855686b321ac1ac429d90aa0a72006c7ed0019) (q (ReplayFast.packedGroup 6 0xbc822920103963dd2028c00306063dec002807b01260184209843f086a3dfc7bc802f208a18c490092091eea0c140e58f76805f01849208f2508aa449c44088a5232212fa001c07b087e0014030807b0826024c05f848500aa0f6c94f92410006418479d861f01ba46f44468809043a3f8c28a8ab480070f6c002806124824a7c05f80550126121403d84130c2e46f48d088db000603748cb80730c7a3d0c02086dd1e6a17c44854003812602fc242805500f6104c30b91bd2342236c44688eb114a20244458803223a0f6c002806124820fcc10e84351e56026c26185a7106a4a2c01786470f1a151427381551f7e087c02880c7000649ea0aac48500aa185c8de888b223a055479a8f3f24f6000c5464155890a015430b91bd1116447403f9127151a40fa017c61700c2490424285b50b7617c435d8de5005e40fc0a68154906b01ec2098093017e121402a8617237a2234452800507b6222c401880900c2087421a809b0986169c1f992411e564a7c1de924302ea2ad449981590a2a00bc41a8f428137018492086dd1596245431e809b207d2b2e37b890d1e623efc03f821f018d21fe0ff80ed8cd603b21edc09307b601ec209800500c202fc21a887f204e037c81d8055090a2b2c45092411e752b361cf83be914300cc22a85b3897e228c450911d234216ca565c09307b601ec209800500c202fc21a887f0df2409a43fc055090a185c8de888d114a2b2c566887f01be12fc0e5924122b52b3637b887e9597185c8de91a111b62b2c37b86470be2072c8154acba4824a2a546c055085e08a4924490d8dee1b7481443db817e01540498485000a018403d8413248610d492083db121a037431e8f351e76185c8de91a111b61b742f8879f0c8d24361938335065e2a3454b8a7f077613ae14f82da8193010404a40bf800a018403d8413012610b481e80c90be213ac94f9241209e3cdc30a9127223a237405f890d12171e4c32340bf80c2245448580be89d701ec216800500c2024c275890b24024152275c07b085a032481e80050826024c82a80bf80c22454920904b1e6e1b7406e80be80a33f7479a805109d52b260ef85e8921744a48f448d991ba191a10ec305035e04dc10f821c90ff409c3cf901e900f47cc8de46bb84521aea284c50907e11fde2ea86aa8c7b018448a92411e7d0c0e0028061225103b604181e0819310b421f9046817f449c22a904c80a74464323400580f600140298f731eea10fc05f40c38c5a414205fc1c11efd014e002807b0826024c181848500aa014c80880df087e10d480d90150c2e1bdc2f891bd111622348d0911d1006202445288db0186130c32385a70f1a15140a580be8187405406f8f2f22de01fc01984bf013a09ac063405380f610fc03d84130606024c8178891253a2234404862300aa1214002805301be089406481a5018604647eb405380f6104c1818093205e468446d8891253a222c88e862302f201541e18005204e03b47eb81c3203e014c8cb8435204217c43fb878d02963edc01b80ef24f61fcc27380b30a8a06940b9922e80a7001403d84130606024c817902700aa468446d888d114a222c88e8623090a10d4810928b0be21fdc3c686410986169c0a5854500a63eda076d02f111605e402a84850786017c80c919722e63cc40ac807f23a204d47db80ed20b1030e06180c8860701ec002842d087e45c217ed10f234d030e0ac890b034902f631285fb0dfa1962002c07b0826024c05e878d000a36947b9842d1ef621fc311843f086a3dfc7bc879f1eee0ef41a583490c7a3da406182fd208a0c0c0a58f67006e467443e86cb2342496493b43039ed21e341de834905ce0d2c14f86231b4a3c94893920d10fa14543658f85034a18b4181821f25420a443808385043619bc36740c388aa030c792463d8f1a0ef491a87931f090bf62f8878d1efa1bcc56640c3889a114c09d820b1f01001603d843f000900362d384b91595001605e878d00f6104c0498005090a01540068de12036185c8de888b100610d480a85f1206e3cbc379879f0f262b34809901d089a0ef41a482fd027502fe7da805389ce00dc93d400d812612143c6807b082640bc445888d223a200c452800d086a40ec81b8f3b1592416c105813b089a052c7e0803707ae139c2a285a702e612ec3688296801b104c049902f11224a74445911d0c46015424283f30f1a003402983bd06920d2c17381a50c8218f410f8291017e10d4061820b100e2b343c988d8959b2234452888b223a0f5425d84e70b4e151246cc45320c637bc92c48079bca49643c9904281870ef402a902f11224a74311878d06920b9c0d2821f052a08bc1a5888b1006030c16a8807206e1e647a048078f324102061d02f1116200c88e8179005e40dc7948f3f006e1c048ce84531e7900be88e805507863eec79a80ef00fe00bc3f940bf882610d47ee8f2b02963eac7f24053882640bc445911d00aa12140e1843507b640ac029919d006e052c7dc4053889a114c953813a801b40bc448929d111a2294404862302f20154242805f20324a1c009804102720b9c0d286410386087c11783db077a0c2414a800d01ba1e4c7a1400da50e010480c805f11b2499425f8f3f08a61c0479e400580f6405c049807b017a0014006842d208d003681e805320be10b47ef879f205a) (ReplayFast.packedGroup 6 0x2ec594520f838e024a004c455001146b608091ac9007199c9074009882a00cc25f88a111460024401809ca5ef1d043e74bc78dc62f1a97ac33d05bd097e024825ea5e7189436252f18c5e1b12977c5dd0d612a3603f80db09162a32976c6310d894bae33391b89447145451152e98c0a10c423483eca5cf01cc22052d9a5b21f3a3a6c74d0f9d4b961178bcaa5c7175435852e18e12196a96fc7b10cb94b76315865ca5b701fc06d809ca5b317f43d58656a5af239c8ac91a4a5ab046c0af487b8b0e0e2443d52d38c6e01bc7ea52d185a60662967c68d0d3217a2966c38f0b1e4a2c88f874125794b2e3dd866d0ad94b260c0817f04ad4b1e093812d00554b1629684d90a95097e16c825ea587077412e52c189f6151295fc57323294af634b868b0bd14aee3a387570bd14ae62c98caca56f175c2e58760a557205446852a984f203aa953c1571ed205521a7c6091ed20fbc0f9c0a902ad07be0f9834f03dd4a9620a8ee4a52716243a6928aa35b15e439c87c5235a49e2946c66908954a2e1c787cea4f3135c27950478af6411c8db519d8b1e467293ac37304ce49d293bc0690a59097e305819e84b7097c1b2825aa4eb07540f852738d3a11da932c8790aad498e44b8828a4b3160488f524989c203ea916c383223d486603381ae8a5714ac482831086630ddc0c38331057947fe303819aa3f31c94272482b905608d28f9c60703313f160808fc490cb1ed4670485386b22194179482b9056214a8f4c1a3046147760cc860b0c0e1f4a8dbc6810af61f128cec38f223d466e1a882baa32b111422f451989ae14628c8c74f0f9d15462a884f2a2f7069c8e951738d361a3c2f450eb871a43aa8b8c29f05bd45be2b1847ca2b718141f751538ace11f289ac38d225316043e7511590ce209a875c581210943a631881b0a1c7084c86cc60703394356222848ea19f03f417050a980ce00aa842c69f223d418e3168780a0c318cc204505fa22a0aea82dc369042941661b28214a0ab13ec2b650518c4a196a827c62b036141363058198a097112c2b650479232225c22f50458092065a821c33f0cbd41063008198a07f01b48a2503d813202dc1348163232a40de4088828a05740ac02d80591d3140ae76380571d4140763008f34a0371d843ad829f24f1405e07a82aa9fbf12942588fdea02b01a41ec500d89da49d2791c60d086220e2017c067005d01e603c8f229fcb01140cd4fe38c02469a7efd1a523fe3df27bdc60d1ef53d9e0248f669fbb003c0ce4fd78e460aaa7eac60d009a0f6a7e0c1b321ee48227dec04707d53eee21092729f73183402683f09f6b07841b74fab8cde07827d4c5050a721d827c2c5dd0b9a1d827c1c0f305a2043a7c0c21f22a93dfe02482d91cb13dee02683ee8a3f147c28d856c9ef3090490c4f738a063ada7b4c04b23b920e602388389ecf180435fc2d103391af635e85bd0d7d3d8e03691509e8717e48d24f418bf246da79fc4470ce53cf6314865a9e770a7c18946bb80d2454223dc42b0cb9083631b81b2818f07d41b740bf8596083203cc07b00f2031c854843f21d2070435d407980f2243c8714079818e42a4248847b219e02fc020843500f2018484281b90382418c87486010f62197c795c65d0c4a1c5a05fc0c721523d8c07080bf201a4354019845500f6031c8548413085a10fc86c90e900b21bdc0e085b31e56421205fcf6308f6433c06390a900be4a2486a807b082610b421d843f21b2438c87480e108aa449c37b8881114a070425f90850906121418290eb017e3ea279ac03f03353cbe030922a88f7031c854847b037e421223dc0c7215211ec0e590e89e570184241848521d600bc7d44e598c16067223dc0c72152396423d81c520c53ca621d80769bdf018410e4de5853e0e941894de18b96450a565c385220d11ee01f806108f52ad6300819a9267121489a420d841a065a41ac03b1185202601f807488f718ac30083dba41206cc0ce90f7033506d6306819c81930d9410c40c7a4d211ec842920121d601841ed8fa9036a436402a842f0916222c446911d101220d47b1807f121e438c06e80c7043e45ac874912701924352487c43b00f5242e387865a906b11ec35dd0850c7b018492045bb8c1a066a0dac47b210a10b40da44c38406066a206c063081911ee93483db1f5211ec7ea807b086a10b421d843f21aa436487190e9006e40bc445911d233a449c2268f630276080c0de9062890300fc0cb447b88f64364031842d249911ee01e8095210a01ec21a90d5087e43a421d90e307b63ea402a8617082612148de888b223a449c7b1803d0386433c0de906304060b440cb43db80ba01cc1ed908500f600fc83181bd087e43a21edc05d04824a32181c05d0439094e010810e843b00fc039415588f6157424040bf84a618c40db402f84a6243a002c3a70625000e0028061000600bc8948f7a805f00bc001800500c201ec209809300e6004c020803b1ef23c940708f75122a3e0c82280bf087e3dfa05fc61b0dba17c4893887d223a468446e91bd0c8e01647b48a6702723e1418287971eed014631a805081371d042f44051861a454a017c09300f6001400183031ef601447b4805900c2104c21f84351efe3de40178f77253e3e1428a920d255500be001807b086a3de421f8f7f012600141818f7b0826)))) (q (q (ReplayFast.packedGroup 6 0x31dc8c4832517e609cc85e46738cea0dd49ad891b10f219be140855d866a0eca0a9cd53000a460465a87d91aa24d146a8858d070e33fc2ae8b970d0202643378153064a31dc14f814f05bd054e0a98f568cdf19541ba872d0ea21d0c9ad935d12322fcc42392748abb0a046a886550abe0dd49ac8335076621d4439883f103619bc39687510e864d745f9855d029e31dc1c381a3039a06149ab82da8cdf14e49af8d408abb157c87b8bf3053e162469883870aba053c16d81851aa207340d0866f062a04440a2466f8ea228e451a87670efa495c6a081db0cde19ca9acc39507262fcc87b8c76a6af0da40a9821a800b354c65a8005269b1f646a844c3808a130a711c56708ed245e1c2810d015a055a307c3e10c1d1cc62f4925703520c42279c36904350ebe39888d4875b085c10d81d7052900166a98cb506ea28e451a91810caa4d14002867509e60d4c1c883af075a0e4c63b829f122e1ecc3bb877b267233fc8b98b97013207c4422881b028e03f41c382de922f0a7c33a87a326b60c4c48b81111157206c0a244f38a7e34c429c8d4109ae19d432a8e23172e09f427987b305ef0cd43b3827d06ea0ecc437887110e6218c421881b070e22ac63b812102864d9417b48ab8cea28e451a829f26720b7467f8185013207ba279c57906ea1cb49ad89171232246c455884710f213cc1d980fd064a0e1c63b8157053e023c16d818503dd388e1ba8a39146a1a3c34d8e230f6646245f9827324ae31dc19290bd876621cc40d90bca4af1ddc3bd85e8a3130a2c14083350766381443990f7103631dc85ec1210289388e1c284d70af219d41ba872d26b6245c48d88ab10f213cc07e815704220b6c14f8c771c3b0c949a14801813207c21e8c335266d00169a28655196a00149a683d1072a0ebc1d6839317e631dc14f877726c24d4c5cb8e230f7e423c70f838705be452c7758109250e474a1e8d345269a14e46a0853f1a6232d4002876706ea4d7c5cb827d07a21ddc63b8121064a0ecc70e886f06ae20021e8ccb506ea19549a2934d0a7235049af8b970a7e34c400283d10b961e2c9b1829f196a09f41d28e230f7e0cd465a8e1d1c3e074c92b4e2386ea4d5c9ac871b0492090c68e91d3066a45d48628fa3090a42f21e8c3750caa14e46a0935f172e09f429f8d3109ae15e40028767147228d49b08bf303aa38741928c770ef617a41e887bf0cde1c4424884c719fe347404c844503e2117c436c86d109119be3dd829f09ae19bc68e80bb23122d2c1d3925687a34d5c1e887109c3b15e43da8375076621c442183871c461efc70e81ed06b2061414c82dc9c4722a4711927906b24d9607e829905bd4d8e65a8b9704fa0a4419a871b08763b429b0c375147228d49a3935d0e221efc21d83351dd54d7e1c28281066a0ecc439881b028e051407e812105be0a7c63b534d996a4d143d18004909f052c16d40058caa0dd43d9872d0ea21d0c29c8d4126ba2fcc1ca8375269a00121e8c1d50af21acc3368d1d017608d442788a9122613bc8db83d119fe131c23b4005866a0ecc437887321e2206c9968145169604440908c77053e00129aeca39146a4d1c9ac5345996a0dd418d833d18ee0e4c9a288731036051409085391a814d6e39687530f8a15e469853578922131c9ab53598e261c441458491098e2e5c9abccff1a3a02643408445208d4d4e1c29352a6ab026467f5353851606449a8c1d704294d3e04c92a8a69b28e451a826304e61c4c9a38bf2a6972fcc9a4c0bb1a394d1e36086c30bd14d1618d934385020eca953c58d254d40f61ce903c9fbf12dc7ef48a1882a228299ec58926794cd621e92249267037c499520d8832483297ac75325e94b5630493348b8f184c2e351ad86f246b295fc495257d497e2cd92d4a3ef019492f4f4180623d0214ec04723ed05ee0bd829ca6570e249954f7980ce3de27a1c0391e854b4630592d0a01b00dc80651b786f646da028c52700a13eee0258fbaa68318040ce40bf808a02fa8efc3cb23bd22fe31588be862f016418b419f8c0e067a991c2c92645142630485088b7701342dd525987064962945c58f2515241603789049fc301347f0533f910e03fc109533da61a181c0ce933b8216055a97ac29f021a4bd299cc7770ef64b3a99bc37304fa0eca99ac3e9069f16341a7533380ba096a998c55f02ad461e8c38160a65f058c81b80e8a65b166c08d8160a6571d3c3e650a984b2097404090a8a0b70e1482d82dc89fb012c27e915aa6531aa43e853278b4e05d20cfc0450422067a238c46308e215b2992c60325d51ae633186b8a64703d47eb4509809614222e3c5ed0b8d4c8631387a50cb94c7e73d8e7d03823a1298ece7b037239e2588c11b02422c42978c66725e14c6e88e931688d311a435540d980ca03624e0c3b113814c6603391c4a383007c8e053178be2469220fc41f08d2221a986c04526194c560269306a6271b6c69952678dc2348a3fac7f524cd4c4621c87ab0cbd4c3e385862b25f14c36303821103352f4e2768bd2a48f1e9c923530b807e4c1a984c70b0bf61aba79ec70b0bf63cf2983c20523fd242e300890aa60b092406a51198c8e44648935303837a024a980cad525ff2a8c3f28ade841b01bc10652fd8766211c43a4933883224ca97dc7af0f9d4be62fd865aa0a31c0c8284b2995e2) (ReplayFast.packedGroup 6 0x20cea07833b18ee354c6a5940f067620cc4c481e3055a3d024c4c385031e0b4ca0a4833870a078c156818306d20a8415f82130142029c0158989106626927a0cbf3106709bc0d19417202201ec920807308263d14016804120ce17e40c6883322b23d0421d906aa82f09bc0d18ec0a82b01cca0a826f17e53a360908e8ca82b35a4a08941383fa0dbaa08cedf0f7e3b6aa07c031196a352ca06c385077d50266b48d6d039635f2a03c32702323a729fed3031cf9399e73e8e6701ba3b5a9acc11906523e3c4678feaa6970da41094d4b8062352c1de8cb4a663001403d40c7870a031c101913f85a24cc26a5cd5327fe0a3c6a5817f26960a7c89f83130c6a06cc00f9358a7f739e473f81c91d094d6614f83852792460c14f93fca27f4ffc6a9828f23064d2c14f94071a9601ac186916b03664fec2ec817f070a1ecc06a913f27ce4d648e19408a27f0e1410181f505b244faa05c0e9103b204440e5409805602361b7856b0119501e0b693fea80b18d403381b2a697352c90c9363269631dc1938e7ea80701740398011019d50068f392869a974ffc1478d531a96460c14f8311070a4f249e38a351472495a6a5cbf31a9631da162c2c506dd352e6a593f89fd33a243df8e869a974ffc6a98c7700f650047f48d4b00be0a8429c81389fd3068ca00828f269201ec1938fe91f12048402e80732486063c17087ab0a7210ec83b8d3f0de641d2a00c28f2305352e1c2805f00e6063c6a553ff806232d29fed3c724ad4fee1c2818f02120b6a9fcc1a3064e3b0a9acc0a726b1416e0c8905aa7ef22a440c53f3835209629f7c25d04ae18c40309208a777335436086c3268e4eae3dc9388a6b30e140a580a1271a0b6a018c3ab006246029a9c385278202b416882129ad70ea44694cd58d364d4a018c281066a00c414581d7055a001403d8cd71da235a40ba83a926ba3474350849f17df133476b484f814e084a417c829016e214411844f38176346a0bdc77d025e0c4a018c0311aa503c62c4935880634fcc14082ad000a01ec5f78bf3066a0e141ca829f067a4bd417383750f6a1b440f182ad076621c4439881b1ada3b446b58175074e0dbc42781d3275607d40fc84f31cd20d6496a8eb11dd603f40188ee30bea04fc0c6845901e220bc418817b11c617043424bef85020dd419a8cd507661f641ca8bee99ab4eec43a8811055a001414087d919aa4fbc68c53f5801e06ba9f9c2ad000a4db41408375066a0ecc43a881117e6335c9f8cd1d27df02ec9f6c49f01d14fae118835705e54fa605c859d265d352e01e82da9a9335246a54c7597e22d2417b8c74a7cf0a8407982daa7b34f6463a484f909e0dba344c38927b51a1e34f932a8b6b1a242da868689e70e1427982daa7cb1d3c94553e3811e02640ab858d19f94f863508216a6c347349b084991a2d4f7e9af80b9102531a634f919c8aab3ce468e42efa1e202dc177855502c52f865f081a318d14f763f18d4c9a97353c3f18d4aa7b71a743e853d983462fc29ebc39726bd4f5643790f126be34729e9c46f0e254f462ad856708fd4f1624f93c4a79f060c9c6516f88b242ba2acc55922dd4f361b182daa71f4e3c0b553cb892203a29e4c7bb03b60dba9e3c38503221d4416e42ef829243c442682ef10d14f1619193c387664e0407453c1815a4e129dfc1a31f11204e4098828a77b1ff4424448d893e0fd424653bb8fb22fba9dcc39d02c54ede15088d2a72f03349cb4caf995e1f5465841f3821207ca307c6990c1d4ed619381a31f1e486483253b3a03205aa339c0b7073a19ca9d8c4c7275f1a8438851c7a38e003c3c453ad8e3a1e443fa53ab870a0b7414081f503fa423c3df9090909f0e140fd884ea75301ac0d953a78eb60b7a459c8b30d094e96081810900554e8e2ac8156a74316748c943df87be05528e4c387239146562bd868123294e7e0eb937ea39f172c8e7539d86d20d7c564539b894a03a29ccc36906be0b729cbc0cb005531b6636811b16194e56151872a8feb1fd4806539385ba0b7c9c8c04903354e3e05880e8a71b0a84015538b8ea21eca9c4c38511a6442415185e890573ce41ce882a85df08c4177815ca66701849995387912a20329c2c58d02ad4e0e98682e2a7031ff443b537f84b24dc412e537d888e11240f0537b83ba0982564d10915920dba9bcc27304fa2d6a9bbc04515694db61ca936ca6eb2044074537380ce48429b8c06724114dbe32a8718a6db0e4c5da536b85460dba9b4c12302b94d9e2e785cb0f0d4d761c2935ca6074c0c5eb80b915e54c0e05b80bb1655437e87983b2a107420c98190de818f0e1415f80c6a6cb011c1f847258e4a17a29b1c061035d43e60eb838521f2084a9b0c0ad19f14d7e05c859d02c5245e2c28916a6bb08549adc2bf06dd35263ec87dd1a914d660868156a6af052c17153458176126407451958132462624c919490031a04400491b83b63cfa339c59b02c50f461c580ad04310bde05b811902b9054e43783b2800b30dc002855f1aa632d43ec91811aa219549a281530ce62e5c1e887b30a72350448d82f6a17b0e9c1b7491b872631dc14f83870d1f0b7c16e810923fd0f466a9855f0ce62e5c13e867506ea4d6c48c891b108e21e42c68cff013207c41a983d08ce719541ba8a39146a1a3c34d93590ce61ecc29c92571a82)) (q (ReplayFast.packedGroup 6 0x43ec2c689eaa54f1d4c8e45283a4ea3f9416d5263a4c6462293ac2db0c160b7a11ac031046a0e1c941919d251619d43a78cb517e62e5c6a88395066e4cdc438884324ea026467f93db27b94a0e0188235168e0ab45f98d53196a001466b839506ea0cd41d9887510224fc285ed34d19693d8614f90bc9e8f1df43d94be18e5a4a0a5a3d37928aa2eea45dc1d5288508d60b68b4b00622fcc45d9441046a4a2c3a78387288e02dc1cf8d5118ee0edc9ac48bb870e05b45f9943b046a4a2c3a3874f0b1e467443d87b700624f6c3458b9704d207545f088bb168e2c8c04c83392606038c405880f109a206c11881450342068c088940f161922ee1df870b02da2e5ca1d8603016e3d1c80d80ed117607840ab801904be490c9fd4f47816e09a417b8829104e20444288867105e4f625f0cb4b073e50ec17b882910220edc05b826928ba20be04c80e285df15ec33d87c4846b05b45a58031070e08d44198293077e0e7c5f980b7276a31da11ac16d16960e1c0b682ef289608d4a2b814900621a3c14c829f17e60754a1d82f7105e20943da837b06b108d60b682351695246604c86811ec23d5c73981c3012a3d1a11acbf3016e0e1c0b6943b289607541778031106624645f088251052209c408885110ce08d435992a7053e0b749c9860127d54a9e42180b703aa05241c38031105e1ed41bd880106b24f6414c82dd05be16ec0a593cb02a92f8605b815d05ee354c088829f281e50f41898635036601847f4491997e602dc1c3816d2876512c0ea82ef006220cc1b1839f05ba4e4c17b86011052214411a86b3076e1c4a420c0990d0207ba2aac827103604fa177c16d16960e1c0b6872d17e60bbc33a944b1082023c0788099016e0754134943b0c06246414f839f0aaa20a4428823103420c44a07871f0eb61df43bd8cff0b1a1a340ab91c123a1246605b81d504d250ec17b882f104a20a41bd891310a21f14118857917c1210605b81d504d250ec6a9837b03e2210442390f11232058c2a687c4869f131c1a74c75a6fa0dba177c16d16960bbca25809917e60754a2b838702da50ec04780f1016e4a9c63a829f073e1554414881110a208c411a81a10d660c4438f875b279650e263ac0b728760bdc414882710a2219c63a8c76a54f02dc1c3816d28764a9c14f839f0aaa20a44088851046208d40d086b306221e849f5d3cb0e214a9e05b82f71052209c408885110ce08d435993d9254e19542638710a7b331d462c42f785ee31da953d3cb254d31d608c81a3064e4faa177c2ef04c62fcc0b68b4b016e51642aa482f969231d49ec882e85df2fcc1c3816d077e0e7c6a98031172e0dec5a5803128762e5c0ea8269016e0bbc40580e2a8bb316459180b72769516e076836ea8b340dc0715457806220caa2ac27304d22dbaa29c78b0a4e51462d1816aa89f0c9c09f544d8abe15ac23b544b80622e5aa24d3dd1969511e14983bea88b168c097816aa8871ad441542ef85de31daa20c27504d22e4aa1fc1c920d950f614f940f280a0c4aa1dc39d169550e630185fd0e21501e7618ead03923b2a419c26f04f22d6a018c031251600c4419874f280e4f769ee8d50906720cc65a5437893202ec07354358c6a1ecaa19c4d7230f166c8c354318e3a1fd2a06d40d1db150be943924100c20c62a16c39b265d50ae0d58260a8534aec01581ad0256503aa13c05d00c2095aa12c335067232c2a11c3a702e9507e140826f17750b661c282d9283708440ab53ff8d3e416682c83bea4df1edc1c2919d0b1e4a2c16a82c324de055a419c83327fe0e14018941b283e07fc2c7928b28430b540ab541f80621edc1c2836f05864a2aa09c385057e504aa0dd19d0061503675781bd1d81501e6348030a7ff0ed441953fd87e23ee4023821290670e1441993bb87420a241df484f870a063c42753ab8bb2177c3625395870a4ca43db9394a73739fc73480dd1dcd20ce419828f00621edc1c29329076e4e562c7928b233a1a4c10587c90592055a419c38510660e8c1df4bed8c621b1a419c385077e0e7c018919d0d3e31dc5f9883303460c9c5f69064a6c318ac32c513f803206ba5f6c031036243a490c93630c562fb441993fc97db1a7c389483384de0a145f64031906600c41d0929aa1f322ac4134031806232d441983b510660e7c89f90f9243206bc9b1806b073e0e8c9ca8bb5161a02dc9b05395a72a4c0c9b05395a80e2bca9b0c26f1cf94d4e26f87750e864e5289fc833073e0e8c63b90f9227e2d2c5f981a3016e09bc7c3513f90660e8c06a50f9876e20ce41993fe9a9702e49cd48339066075c1c282891a9650340b6935326c218c40d5918b238a084c89f90f8a6c30cec1a0817f0512075c1c2920926fe007c03093bb09a2506c9d58191042a084c05e9361283b024c78681c71dad506e3dd866726b9506667f8499064e3b9a9d5d3ab2371505620b8f009a9720cc14491131aa650341a08d4b2305503e14f830ea81b20cc144940c9a9728e451a93ba906700c46a5940f106632d44c4c33b26c606bc035898917e631dc5a5826f1e83046474d4989835e01ac90c936302d6168c5f98c771a8209bc0908e9a906700c465a940f1a960cec419898918ee2fcc4d2c26f0346505c02e93031f0d262619d8c7717e609bc0d1941700be01747f3816b1f0e04842d180bb1a19) (q (ReplayFast.packedGroup 6 0x1d3c1a493db284a4fc409d8c771a3a3b443869418968b00141c493db13d600c48ce867510f62dbc64e8c8d013215dc6498499259246224f5cf41168a0cec0b689ea968f3b5c3798ed893d700141c48031168e27aa657d1c500d201742204b45968a0a7c002803101da163c1c487b72506055c0848103195e452c51c838907420a7c9bd940f0e9e1edc1b781dd221200ac098916ca6f70e2434787d2a507052c9414b4581da0e840028389077e098c7a0816d13d731dc5a289eaa663006400780ae968b2d145a5518387121d642c387d29e8303b41d0800507120a341df833b02da00141c487b727b603b4018858f25160b54161815706de04ec0ee80af23ce460c5a58f4118ed460e13c8b96a17b161423f85670a153d0e2098f4297df175c32c4919866a0c9c6244005800a354a417c6e71afd053e2b0816a811b1764316937b00550016417814f000a42f451a8a39070e03b414f833d02560e9401887731f564e4c0ca82df0206052c046482f82da053a1dccd830f7e35fa0a7c17501da0ee414680050062460c14f83a506fa1dcc19d93b516962e5c417868f2726065416e82df0c0216ec0a7814b0f661df42a1891908fe05542b5843b06de08eca208fe89233246467f482f874a28d451c8faa800b354c63b803117de0ee45cb8263105e0c6c68e9331070e0ab465a8393000a33fc66b93370b1a127c43a88731022206c07593c5811e4d540ab538783ba028c8df53318132465424c92c99136205495450cf87260eca7f8c0af02ad20be63b803117de2e5c1bd8d1d146a05d41dc826301da0ab41938ff101620594066882f072600149e28cd6905f00c441781211d3a433c0f980729fe32fbc1938d1d00622e5c1dc838702ea098c15692c902223fc467f8cb5000a16341c98cd7266e127c43a88731022206c075944f1dbf023c76f4ff1813212647f892a8a59303b41d482ad02d6168c0028d4100f6048474e50cf991a04ec04c8f2c9fe3203440788431226206c42091b7289e061439690ce97df05b45f74ca790224aa25f7c3b918ee2d2c131837d01da0a344f58b45a59234724f5cb451a2e0e6c08c8b950b3a02e4413942d287a206c24c808f289e3fc467c49bf8c0217f4170446da306354a1dcc46d07720cec19e823487730ee463b482f905e324a1dcc46d077205d4018831b172e26fc0888cb507264cdc4558872937f00c49f882ad137e04849988e9a937f34740188a3527e203b41568a39000a335c6a0807b093e27ac5f7482f80624fc407683a9137e329c2d1816b016227ac6469195270e20ba4f5c3a90b4605ac06680cb03e627ac015810324914dae3df81f0a593167405c84a5285931b6636812102322cf27f8c58d1dbf03f40ab43b99aa611b41dc834102da4b24a238031172e354463b8b4b0232510c047936b01e2042469887331dbe4a1c7f8544788da0ee40b692c900622e5c16a936b288731dc5a5839b023250f4a20c0b91a3950f60719435a06e05723c3c5dd0baa1e1aa10c81b104d4b2613c944a88db32bc23680ed006205d4a1092c9053e04ac1d2838705be0424081814b011a17449c9408d80564e5c0ee808ca8434b2451c829f070e0e943b98fab04694b261d2817f25920594a07412b825645ea9f8c28104f22dba236c46d195e46029f1c11128a127ae150836b030611340f989eb272d11b69f88caf27c611b4a10823501da05d4151944301da1b0c15082a303064d1c3278195272e50f20cac109032a0b82a10c46d195e4fc41b493e3046a03b412c943526fd11b6657823501da4fc4151875128424fc41b48caf02ea4f8c51c80ed006211b42ea937ea86b1924a1a543980d6096a9f8ccaf046a03b49f894392882178ca21c5d1284151060188caf02ea4f8c9f8838705be50e4076810302120b740be93970d864e4c2e7864f287b514c9c55439870e0b7416f810900621a3c55a8712a7e303b43a8874327e2508651a8a39268d4fc6657817501da0e1c9f1877300624fc29f5d3d902124faa9f8ca3908db4f643a18751070e17a432487130e321ac4237846d03e6055c9f5c103272e4b0c12d81ab00554f8e657929b01d94f660c0817f04b14f2e847901f03d63d229dac38701e204349415115a22a0bca98cc25d263209629bec0d125914de616d927503354dae047809902ae163467f53598c0e1ab27d5c29f0ea21d0c39847738f761dca6a4c5d50d5904960958125005532ce4c4806b04ad32be0768bf186fa44c25cac39b26bd2e4e3dc936a968f09e41428b929313097412b8631241120ce1c4919089e735246578cb2810f021c7d54235a17a354a076c83302ea13cc01883890f6e08d44c4829f074e0dbc2c78389233a4a2c0769420931308d441984f327ca0d22419c4f307121edc11a8031076a163c8ce928b05aa0b0ca2d815689e708d418d8031106605b45a38989172a2fc4659839506e60ecc43a88731022206c2794989906605b411a8989067a42f2279d35909e6038a9acc031172a0e1c9f1935581fa051a9a4c72f0fdd07ce2c6838703e526264c48c76934b490c9208156931300c4419816d17e60a445a382ad13124d8c90c93491cf926260b69331282d20ce018823502ea20cc1de83b506760e1c5cb8bf3131231dc0d189a5282e490c92081571e8a16349aa534d81fa0502981c7210eb505ee1d3817a93d7) (ReplayFast.packedGroup 6 0x70c7684a6194c22d629eac387271b44249c6836e96b34f545ac827914d529861408a60a877175c2e5875aa7c7068c83a53dd8aea15cc2b88cf0a74f49d49d34a6184da09dc53050478d020dec82353d584de099453153c5873a4cb29e0c84303d9496e2dd91f323b60552880c587231a1f3a7e2c11b0aaa4cb27a3c187181d34be1b782f904ad28ce08d8e9c91e7182c3ae4899913234bc61a48998e6a52b2320d47d0c8217a242fc02100263fc2426c38b0b1e52848ce483d86423db241dc05d2201207e72c819d0c0e1f3240ac01128b91d8e008800f01a11c960ce801b0b9e0aaa37dd0fb0e4a15b2320d1c1004a033a236cf891eee06f47cf42f7a2d20aaa177c2ab06dd0aee352874b0f9908ce05c8f76827f1c9c1554091800a30dc6a6828505762d2c0488cb506e20e5c19593d50765044e1c593c081230aec6a6809102264ca467f84b1233a19d4945858f0f6e0e045a58285146a28e40028c37065e04fc0eb828907420dbca578299011e029c075880b102a23cc0e88c7728da0a946a890a90c821bea0e8c11928a504fe0028c37065e12c41c08b4b050a2fcca1d80b7265e03a42a9854d101a203c44a881b278a117a089c005186e0cbc6a9809107020aec5a58d4d050a11b4119818502262fcc0eb82890742529463b829b0232514c405883b03a2073437981a1289e03a2089c005186e0cbc1c08b4b287602dc08982ef011e529419f8205027e4f040ab8cff0b1219ec7e28d30827f30dc19780fd1efe012409f819d023618047a38d408467001461b832f07022d2c142823303ae0a241d094a5042631dc04780ad0536046467f9453096251aa119cb4b17e650ec089808f05de0cfc11942ef800a30dc1978c7705ee0a6c08c81a3222908ce5f980b7000a30dc6a9837907020a141cf94a5046633fc25880e9265e20342cd89131a820bbc39c85331a6108ce61b832f1aa64f0407e813f0222046c6a0877d24a20c4c1b482a7043614cc29c86a71a62335c03d930f0ec61ce43218f1a827f04fca10815c822702dc0028c37065e0a14071943d1016203c088811b0232213441e8d4118ee0cfc92881a1039e1b6c11940919a9a02445cb8005186e0cbc945872d0b1e061c1bb83810ffa023c0ab80fd012f511c15e4091800a30dc5cb8d4d0ffa001461b832f1a9a2e5c6a987d51aa2061c1c082bb16960a145198a37011e026404b809119fe16340ab904502260cfc92d8c771d5e046401e92871fb1044e758807b007a4a1c039809508263f6c027805d00c6404c0898f77205a1fcc05c888b1ef90aee6a68285296605b465a838b296a1edc994928b19fe1cb425882bb1a621d349ee42bb8aee001461b8cb506560dc4080945b17e6075c1d4836f05320aec42e885f1022226440f80e924f204fc05893e31a81516e0028c37196a0dc4a2d83b310ea20449a28d1ca96b05b48c054b39a9a0a140028c37172e061c0b68cb5052e0cac8c0838f251652ac80f87af28911ff60c38285065e1ff2a58c2e703494cee2c4838b014e4ceaa57c1571efe084a85ecec9012606f47864fe1a09a47cc8ed8fe1208a42f2a56c733184d52ae82691f30f994fae921803d0036043a424c55502c11ff69f581ef108a212441e87fd03a21bcc95453eb8dce1bb40e893eb255152a68ed8197007e39a237dc6b30df5529e1c194a5873e51b2a51c3830e9952861058156a93f0dc415d549d8092084aa4dc37106e62d82a4cc16504c1417e82f948aa92f137c2b647758eea1de48b95495a66248aa110c22105e546a631991a8a92712ac0755491820249e2a47c39b18ed0f4635083d0a91b10ec926548b86f21f128fac5d723e952269de81f084a70044129548789ca52162d2856ca907029c0ab52f7871a4bda9bec023003a4df2a40c38d06dd51fe30386aaa8fb008c00e80cea8f7008400d80d29a5f1cdc69747298e52138415554798d3e27ac3e6547785360ae2a3ac4e30e554ca61c69328a8e72274a345471874651be1a383bea8db0cfc1df474d8b0e1d32a35c80b01d551a62228499091d519e34e87caa8cb0e4c63b5455a1e25152a30c58b28c1518e1c187cea8c31a8c3a587ca8137162c3e887cf0d221a8c04d545f8c5217a2a2ec00f01a551161d39444a8b70e5465a54578e3e4adc3c1545590de4cdaa29c39b10c643c4179815d0342513e0588256a89702e492f4087849e021aa23c147103e217aa21c3970765510610982378c0e08daa14c30b04ad50960eb9107283308549f8c045268113a611c84e8a7d720f44074237807e0672119c23706a608ca1efc4c707bd4dee42c82b8a59318ac9b841b5809a06d2898c28d22613d0642d8826968b004c00d807293d7086410a8757808a3962076cc771aa21dac6a0403186e607b2002c00525161d3c4f59449000a1edc945875710f603b44f5817507521d1c3a78f412036074c01893f1233a19d41c4858f27b64b2416a8157011e2d145cb8d1d19fe0dcc24c81f1277a4aa2964c0ed000a1edc945875710f627ac0ba83a90e8e1d3c7a0901b03ba0e2414f8773006244242c7928302ae04240818a3928513d064f5800525161d3ca248a39006203b400289eb02ea4a2c3a7834907124f6ca1287570e8e1edc1d49109233a163c95e93471e82055c9f5870d172e347467f809909323d4a7a0c005071227ac945919d0062))))) (q (q (q (ReplayFast.packedGroup 6 0x39749ac92d708fd397647c841324d2245c7bd91990b625494a98814b1cba37a46b38d69037e35b2a98c8f90826245c7bd91990b620d84a9286010a961eac1b582df02260662a92c7b10a9546662b5855f08f24c3423b4917922e23e4024934106d63d9c7bf91c8922f23e420991990cbe39749bb891727e139762b5855f1cba16ec23c870908fd466647c855f0ad254940da9198aa4b0d841b587530f620b7a72ec36d0ad60d842af86a108fa1c3c10c48f991f249a46be48f9883e49a472d841311f2221a72dcd75082e35ca47cc41f24d2104c6ba84171ae616ec0da89171ef5107e2099453083d23d61b68361032e0674303821891cb15ac2af93152a1a11f241cc78d0f2e1e4470a95351c6518fe72e87911cb5171633186d30d09170e71793591c0d107ea2f8d7d0c7e54c46b995190c5e36042b283cb02fa157c3dd856b0c1a46a46c294db1ace104c7bd84e7110e11340da82ad0b76078ca2f8d7d11ea170c2e2841f1af61b742808d830f221cfc47c88e30d0a20e220fc8f50b8a54c46b9817d0c1a536c6b384131ef6139c0da82ad28be35f420f88e511da19140e1873f1ada0b4c6c148f582fa54c46b9860d29b6359ca8c862f1b0215941e5855f0f7615ac8d48d8528be35f40bc84131ef6139ca8c8611036a0ab42808d830f221c7439f88f50fde198c41ccd7f03824c546b4441faa3218bc6c08887089a16ec0f1860d28be35f41b68361083e20e410c8d7f2a4a48c2a98c3cb0f760db42b587b90aca0d9c2af836b02fa54c4a6d91a90bd218bcaa1806d00d2018c6b1831904c2357c6b38d851b020bc41178bb6aa87550c0be953129b6104c20d94531ace05e43dc87bb079617a43178d810aca157c2b591a91b0a35ec30885f10782102c8a28d630a1a0bc4aa38645038635b44798d830e3a1dc448088d50cc64d646bf55479ace07046b45531aa86106c209952328a635eaa91c60b0c0e172c2f883c106ce0dac1728de1009e01b403780631ac6359c6bf8d831abe1864a988d810cc608bc2e48d852a720c3ca9145c982f21c7417885c92a8b4a740d25543a8be35f42099452a8bf05f4300945eaa631eec31795312a831c1c36255238f7218cca9154db8f761ee41e594da875f23841d786828cef19dc00388d4a9cb3dec28194e4aa7f1bdc36e8e10aa7b1ee431a87809f0701247c155398f721ea4a9c553b882e4032a9ac7b90f6e54d2234c7bb0f6e1b4437b86eb1af611a46bf55398c66148c3c055379c7e1e447204f23809a0db41b08f2291e71ee43db82d30f5e23caa9ac2d311e554ce303871aaa631eec1b683670c5e405412b86ce9e473c8c9748218aa5f45a48fb545f8f761ee41e5945eaa5b01141018788a6b31c349ac552ba9ca3deaa94c4592349549e280875aa6b31eec3db9358aa4b1eec3db86d10da635fc9acc20526b1548e291878aaa430bac3ca8c80aa3f1e7c3c98e26aa3b149481f551b9c2e016c6fa55198f761ee40be83c90c1a17a2a8bc6170c3237e2a8ac5f10bde38ca404c0611011544e1a09130aa230b448ed542986d250a2a87c6a10e2d22ee06088baa3230e242c0919091cf04648c983210aa91d5e169875687bb0f74473550d840616ea96bc20326ed23ee31188fa9183116401992d71181542e01c818caa1317ec8ce550799c24cac60d5505807a4892a81c187065e407aa80cec903763b9a75fc7bf1d7d53fe1ce80b70b2e4cbaa7ecc390e7234da554d4fd1552129c55854fd896a12bc66254fb9d763bac0dd8ecc87bb45641ee4aa5896612e4552505986fe4162a7cc365077d482e2b88593241649e2a7bc58302ad53d61c193daa8eb18a4204541b80ce45aaa09d4130abe506a499c05512650aee1c682baa6d30e6c9b452f5870e4bd2154c2a928e942a69ec90a88b6710542d9452b80da14aaa79c387274a4f3c17154f1838e06e483f54ef87362eda82dc5fd20b553161e5817f298953b616e8f6905b553ae0e581c51d7153a61ad8312a9a317fca6854e78b2e164c5a154e58a020b7aa71c59714bd53861cb932ca77301ac8e84e6f816e4ee206dce6701b6037c73754df81c2397aa6ec06d081d536e31b85e8a9b3011c1f6536588ea4d92a0dc38505a2506aa6bced91da6105c76a54a1a942142a7afc6811ebd535613b828114d1411e04c9046a9a7008400980aea99f06e4764527d82fa533a083c0130542041c9bc40f1870e03c226ec4dd24f9136e15184daa96b3dec1018154926324c4253892c96b352d45ac54d1808e0fbaa67c1810429322e2b98571191553362ba85711431532e30386b0a9933dec0aa54c79566129c55654c58c6e4b3aa61c88707d23adc30482e0a9834e4c2eb875aa97f17f430082dca97b17fc1f74e699cd23b440708ee6a9770e745db54b99cde3c3c22c8ef4a96f0e2495d87d2a96b52d40e081cb1d8552d676581bf1dd14bbe2e792eea9670e1c9e782df05ba05f49d254ad8b1a11daa50c88705c125c613e827312e149f6150927ca8db181c79a52e38b964b8a3a4c5bb0a15136e3a484daa0ab004400780ce89ff13fc82a516fa2de4302a35c60507d14d963029364a8bb0d8c1ad82e2a8b700f4171545380c620229adc82302c10b2e165935aa89f059407d5407a89e514c75881bd280d514ea2781c3280d513e75c8ee90376501aa1ec36906be0b8a5accec11db2) (ReplayFast.packedGroup 6 0x480a377c41f0f421ea4184855f0ad223cc285861f0c6a18b43778df71b7e3804276879926251bbe31688f3083e1e843d483090abe15a4285861f2a2a185c33d82e70f0a143447d888f11be1cea33dc8f30f26016ca8a8617083e19ec0e09157111e237c3cc86ef0c8d1e4ea8a8617083e1b2c46d873b8f32191c0e086ef8dce1b6c72a93591c2119ee02d88f32a2a185c20f81a50dde144446e911d0f321cec66c900d0cf51cee6b08dcd087623e2377c6b5121e360230fce2d1b924034276887d0d96468436a86110c6a18b46fe8e4f00b623ec7be850d0c3e1e1236ac7b90f021e0c286830711f637f2184c7a90f42107c35f82d10bd6172c303834706120c1c4878d7d0c2e1ee43c0850d07e640ac1ff888f11be20bc288461f85ce069435a8d368b6f447446e85118f32191a029c0530b6e1444368861f0f420f0c20f88f3087619ec6be8d830be21e4432388dd11b644748d0953b062e35846b186bf1f06139c377467b887635ca029c5b70a221b4430f87a1083e23cc0298e2d1072545432388db23420c5c6ea890b1ae5014e47986d10f4219ec485805309ce3e0c6c184ed1ac1014e36a85f10f421b4433d890b11e6187c1e1841f0dde1afc6c18d610f22014c80646ef883e181c6c186778be21c743c8864711ba447447b927b07aa1cec33b8d7e8dab1e843688a3d0cf71d9c1f9841f0aca15a4296867b1bb61454669467b883e187c2f886d50c8e236c8d0831700f6358a2dbc5b70cf51ae670d8e0d281206fc48b8dfc8cf71e8451e8e1b0ece0fcc2b2836706d615a46ed852d062614541768c708b6f19ec28886d10c3e1e8420f85f10b6e1b5432388db23420c5c6e9890b1ad916de368861f0f42107c3cb81c30396191c46d91a111d20c5c2db94091ac637043838d81085e1ae47c08d5e8b6f242c2db467b8f4238b470a81c31ae6245c6fb45b7922e3742288c5110f421e4c7168e4f0b6e1bbc70689d31c9a107c3db8cdb19c2107c2b5855f0cfa19ec5bb8cc9040611fa66dc41f19b91bbe3d08e2d0b6e39343dd86ef25da37f2377c7a10dde107c3db81bf1afa386c21d88f319b6373e3df8e508b6f107c3dd87b7261a181c3558d97089a00cc2db8ddd234916de20f85f71ca223cc70d87950b6e373a6eec41f10fa468418b8dcf9bb628f64858d7c8f27144430f841f0f761edc3c98a3d1c6217c46e78e55261a181c9ac86ab1b36384422680330dea014c8d24dcf8be21e4c30f841f0dce191c46d91a1062e377c4858d80900f36d471780550be2201a5f6c7bb04862fb251ec7930c3e107c3dd910f0d8a18c451e88db1b9e37dc2f886470dce1bd46ff93591be5373e3c9861f083e07042e186470dce243c6e0cd7f26b235a22e1c5f10bda170a51ec41f23420c5c51e81c10386243c2b5855f0f6e35cc6b48d6d26b2130c4798d7f08fe35741dc84591a1128f66e88d67121700fc21d919e8dab1d9c93488f32a3d144636a86db0daa144448588f31b82355a485c7a124d2355a288c7a11216172c3b3841f0abe1edc2b485110f661afc2858cdd1ab234dc2a08d4d0fbe32ec1a08c3929fa04046e746bf80921afa288c7a10daa23cc3c68491083e1edc66e8d59087614e429f85412812350c69b8d4d04c64d6428885791afe171c46d91a10b562b6c2178a3ba6ea232a48bc03f0876489236ac7a1083e245c72886d51c9a4d6470686e314751b5636a8de8922f107c479891726b2393436a8a3b99ba274e21d8d7c922f386c1b083671c1a0efc37183b11975242e3d0841f0f761ee40be8a3d0bd228ec47989171216276c726843b25c1245e48b89d29b831d9ca8f49d391e61e8420f8ddd08761b6c4e94a3b82fa1ee43dd85e9002e06748e087a11476245c6e08f291bbb4b846bf4dc1922e0ab41688a430f4249a420f8ddd0dbe4d646e08e072862384a51dd269002e06741568767083e38b4728871d0fea37241688f2914763934970d359281128ee36a87b3147528f63038a3d0daa37763d086db1c9928f63d0860b24d2181c2f5861f083e28f4726864711b6468418b842f1bba36d4032821d1afd28f63d0860b147a49a63c9878f1ca128f630585eb0f42107c51e8e511bd31edc3df8d58947b198c30f83c30c8e236c51e87ef0e3a337421d8d82922f1b4c521490b8daa290a47ccccd0d6a33723d0c8f90f421c249ac84391ad2180420f836d06ce41446f48d811ace09641138bc88f4323e43d08d7e91f310f403d47a19ae617cc3d0931111f210e432f48f991f21e946c248f99b0635cc20f871d11f235840249341055a0ee421c950691f31e346c1900d09da220c47683b90e751e866b985f30c02107c3dd87b90f6e05f438787031ad236044608d5d27e223e46c286270bd2242c91187a10cba14c43ad490b8f6e0ee421c89d691f335cc20f855f0f6e15a447c8f6705a6142c6b08d83077213b469e48f99ad20d841b38d6d077e1e541d88c870caa32fa20fc36706d6104c93488f90c02245c44393211b0a107c72e9051121618ac6b38d812a4a35fc9708d830f5623cc18895211ad954963dd87b70e121aaa970c6d50f6e1e3c3df8d590c92356a72ecd7b082a35ca485d269082623e4300865d0f6247ac0be87b90f7617a41b083670f6e242c97083bf1ad235b41dc83b1138d107e934841f1ae9245e47c84130ad6157c48b8f7b2332)) (q (ReplayFast.packedGroup 6 0x36cc6fe85f300b2092443e91a111f61434367862d1ca60c5c6ed873b11e60c0c72884410f7e331a39dc36706d60c449428d7c8c7f1eec00486c70b6a170c20f91270bee21f488e91a111ba18fa363c2430d7318c4367463f8f1a107c3dc86b911f6143431f90632a3d18fe3c685b50be2185c20f95350c7e0c0c2888d828c7f1e646dc40538b6a1b442e1800900a2466420f86070dde014c2fb8e0d0c7e36cc0178dfc8c7f16d402891990abe15a40df8d7d1c3601f435f8e510a1637242768cf28bef185c2f8911880a701448cc86ef0c0e002402986b90bee070431f8d7c8d731e346fe87990f3e380ca9a8df48c7f1e3420f81c1037e386c03e86bf1ca249a46e486c71ca517de7068df31ad2070c3cc8e0500fa384a2e1c055090a0374450409d9b6636a40e08da680a71ee44fb92ea801316d40289199083e1eec3db817d0012027436880531caa4c3430386b10dde366c70884551b02170c72786170be2449c0e581c1223a388470088dd00fa4a7c31f86468b871ee44fb917307af192c6644053801236042da84530be619d404e800900a2466420f856b0aca157c2b480531c9e1c54181915d0a4e222c88e80590612366a029c6d1083e1eec3dc817d0c0216dc2428052813b002402885b52332013c72a845307ae393c04e8e110de2340a04ec601009e395422985f3083e130c6cd803300b222044028d810c02130c6cd856b0aca157c2b4901d03c60c0c8ae80dd00fe02721ebc5b5001201448cc804f1caa114c1f9841f0c761ba46738cc5090a1104029c3031b6d002602885b52332120c1eb80090e7a013c72686dd19ce01448cc85b507e60f5c2418009083e1cf40278e4d0dba332c22084551b320c2431e873a809f1eec3db947e801301448cc85b507e60f5c241841f0f761ee42af87b70ad205f436885c3261a181c35886ef03c60024027917313a2277c22084551b1a072c6c786bf00fa142c0298d9d09da27ea027c5b509064c3402891990dde1eec3db86070d62078c004841f0bb2013c22a8d8d039607046c78d5d1b161afc03e803f0c6a014c6ce819d1b3e0ffe15693ac809f16d4241930d00a2466437787bb0f6e181c35881e3001217c41f9841f198611041ff91a5223a013a004cd971c1a038400443ff8dde181c9868037006636241ff8d8d0d7e072c6c7404f8906186c20f888b237a013c10e45c380a246642da871107af120c3dd87b902fa18042e186010906107c3dd87b90f6e18ac35c86ab0e7a37fc7be888b0e7644742618d99006611541eb8cc3234a193427385f70eb6395a39dc36d06ce096439d473d88a61b5c673473b9bfe383c372822717b11ae620f873a8b6b01448cc841f0f761ee43db817d1c5616d471686010d7238bc35586fd1c62120c50785e90e77192c66646b98b6a38b40288e2b0f761ae436886d725e638c235cc0511c561cf471884830e7a38c430d841f0d7223bc44791bd009e1cea39ec5b51c5a18043dc87bb0c4a470439dc21d1ae51ae62da8e2d0c0201447159199083e1eec3dc817d0b6e115c6c884c31c0e1ae430886250c5638c46fb866324251ae63dd87b90b87283c2f445b799ce330c4ef864b0bd116d60288e2b2332107c30b85b70b6a36b4293888d111e229446f85c31c0e1bbc71786e9256212fc6c884c30c1638cc3ce8e150d7235ca25fc45701ba12fa377c7bb0f6e181c10286b08d73107c985807d1c5e38cc3cc92b08b87107c0e581c10dee38546b98df700fa018490895151c6a20e432345b780a238ac2428dad0b6b0c0c6b9452780aa12148ab43ff8f761ee43db817d261a181c6cb85e90c961aaa184c20302750166019952880a7114c22a8dcb261a3622028c52700b210ec02880530bde185c18487a1083e1edca04879926b235fc3df86e70c8e355446d84c7234234146b68d7303860ffc6b3452780b210ec02880530bde185c18487a1083e1e34a0493591afe1efc373864711ba236c470911d11ee46846b68d73038654ec6b38d6100920ffc34185b50b82078c39e82ad032d0ffe20f844d08b235741018f792662357c48a842f1b01016603d805300a20c246b6841f0f6e072c03d8dc10f7e3382029c7a1121e35f2028c30900a61e8420f87b906ce1edc1b580511c5a386c7288e530c163dfc3d18dc90eb600dc27380591c9a17cc93d887d234216dc6fe88fb1afa14343774059a6b21ae2028c30900a217c42e181cb1c29014618485271efe182c30b830900a6107c3dc87b70daa389c70a8dc30f4600dc3ad84e724f621f48d0873b00a254f46e9850d00b20ffa39dc61707e6107c1b3836b2a360ffc2868d6d0ddf1e14485830e8dab070c2db890f1acd16de7bf89171b0a3584028813d1ac5149e71281c31b06245c701430991e60c244878d828613014c184890f1b090c2647987a1083e1ea429385b70d8e0c246e446c79c5a17dc33d8dfd00b6188c0bc83c30abe1edc2b480fd09da4034285887d0d96468436a88fb1efa18b42868e4f0f0a0b9c0d286b71a764d2469e467b8f7218d418387828b6f1b4447995150c2e107c184867b0d8e16dca9d46c7921e35ca33dc90f1ac1187ea8a8617111e237c28845278f5223cc3d0841f0f761ee42af85690612142c30f86170dde1e043c1850d0a4e0b9c183873b00b619ec47d86c71122087caa2473b9bee36fc6e8900d00b2) (q (ReplayFast.packedGroup 6 0x4a7c03e82d11c8238fc6e2879100a5171e6ba946d03c64c346c980330a2238e49ac8e09083e1bfc027844d262e220440292db1b5e00bc2e2c1c11bf114469ac86070e1214446ba45b5a5e638f2288ce09083e0db41b3803f087a4cd48288df91c7a09641138bc68853517c214842f832635f2214c17d085e536c30391ef085235fa217c3ff032637021ffc1c11ace064e214945280a300240be91991c6e517c72180511c8a181c37794db013f382c0e08dfa80a3027c71580091c6e517c72185f1083e10bc7248051032638641ff8e470b8e237488e80591b2a080c0e58e0a87ff064c70c80091c6e517c2888e428327002471b945f1c8610bc72480511c5617c420f81931bf6494c03782e7060e392c38e86150b6a391c48a8e0b0dd6191c46d88ff0ee214341ff91388b6b1b4c46b4193801238dc2178e49013e38ac2da81930fe235ea2dad45f1c8618640bc85f107820f2c20f87bb0ad61ee42b2855f02fa46a435f85e91c96371c317871d201a43bc723442f801238dca2f8e4302fa182ca6d861e813f002471b9199083e027c6ca83171c8a10bc39e8e48885f38ac22c87bf085d14460e581c31c1635ec9008dfa885f1edc66383ff885a35ea18bc7bb0f6e532a04fc0091c6e517c7218e2b083e4c3402291db1c8a066c156860b1c92014404f82d11b8e1b9c029409f801238dca2f8e43233218fa029c5f1201a1fd488e85bf11b101463c8879d1c9654e470c4009883e01448cc85b50012014c72186170be2171472483171c8a027c1ff8d95008a476c0cd863f05a2371ca9d887d223a468446e842f1c1607043758d7b1bf6191c94f91b2885f185c20f952d1b6210bc723910f0da2144231fce19039635ec1848e0a87ff01448cc85b50012014c72185c51c920c5c04f8e450be2185c1e1841f0f76016488e88dd07fe41141688e190386072c3ce8dfb1c16171c3638e4687ff17c402c911d11ba456422c8e490abe1edc2b48dc70a1613b45bc89e119e219e4435867d0e5e191a18bc41f261a181c3778e0b039607046bd8e191bf600fc94f86bf11ea392c1ff8dc6813f078c2da80510012014c72185f1083e391404f8e470cc61b4c18b8d9508b222cc02c4317801201440298e43008a080c70581c11af602546fd409f8012014472291990b6a014c72185c51c9217c430b841f013e36541018e0b039607043758d7b1c3237ec94f86311c9637ac3c88dd90c8e47c418b409f8012014472281e30b6a014c72185f1083e00cc22c8059110220146bd83031b6201fc04f45c58be2107c3dd860b0c7e382c37784c31c8a365422c80591102238c39e81e30b8a391c363861f9bf6070c30f473d8c16066c01f8d7a8c7f072c30fcd7b00fa3862029c00900a2466430080530dde382c30f87ab11e638640df8d7b1bf610fc96e461f80a2002420f91990c02014c30f8e470dde382c9868d95151a36c43dd87b70d560fcc3dc85650ad205f4724863f0c56019c90485e9002e067439e9373120e0cf47258dd90a5a1e3c511473d9c160d841b38e19077e0ec43cd873d136518fe00480511c92466430080530c3e391c3778e0b0b6a0db41b3855f0ad237ec12c8227037e38647b38dc70a1613b45f140538c0200242da80512332107c3dd836d0f720d9c2af856902fa39140298e470c36198c31f85e90c4e18ac7258dfb0ed236549bb82031c16096411381bf1af63864181807d1ece36c47248dc70a16122c5e9476982f217cc1e1845900b221f48d087ef11f61c743b48e490f56341a31fc00900a239142da8601233218fc2618d9508b227da31fc00900a239140298e471c161b6400b8ab506da0d8410c83670c7e1c5c70c83bf1381014e00480511c8a18043dd836d0f720d841b3817d0c4a17a400b8ab500a61c1470582190c7e38641df83b113991cf632a89c28c7f00242da80510abe1edc2b48f670eae371c2858e4909da1efc50c40538f764bca004c5b500a246643dd87b902fa002402986010c4a47042f48017156a187c362836d06c21c1410c863f08a627da31fd2411afd187e3dd87b70dfa1aaa029c5b500a6114c22a861f1c9a4c346cb461f8c3e00242da805308aa1eec3dc87930c7e4c3430387831b0e46e42428a0e8c7f002430f85b500a611543c9861708a618fc368841f1c1e35fc3cf81cb0382121470f8dff100e4a7c03e80790f22395a30fc0090b6a014c22984550c7e1b440289199083e1bbc7268d99098654b43058db51cae187c293463f80a246640278e4d1b321cf488784c280a700242da805123320fcc20f87b700a6013c31f8e4d0f421cec706802f0de237f46808cc5037e110470d807d1b9d1e860278e4d0f42092406b47a197da37f42f9841f1b66443c81784c31116365c88e80588c7f014c028919907e6107c3798cc5088200fc461805100a6466437980090f42443c67384c3090a18fc6c347a180a6002439ec7930e771eec1b683670d8a035c318825680a70024028919900a61cf498686ef1b2e1cec3c98d868f3f185c20f8db5013a36a431881cb1abe36ac94f807d1bd636ec6dc8da30f224acc18b4793805e1e4c1818d668f2707041818d688f0736340e08d8a8e7b014c02891990e361cec39e952d0606357239ecd870612357a39dc48519d9014e36880090b6a01448cc83f3083e1eec3db85c300a61c6c363863f1c9a) (ReplayFast.packedGroup 6 0x5c03a430385162b2a113c37d2a25064e2ca8a0e818f0bfc94a409f8b961754357409da6ca14240ab4059838e014c0e4908a80a742fc0e2909c809f1604a31404da5a6001e00381b506c20dac026804f08625392027c059009e014c7214059809a001c0da836106d610cc902952a80a7013c02c80531c910166027800723da35ea029c63b009a001c0da860d06c20dac39682df0a063ee48d588e5281101360278007036a0b4c0268e4900a6546402c86351c961e442f7871d0f760f243dc860d2372391c30882ad083e1b6c32388dd11ee1cfc27391ab1af5013620f8007036a0b4c02c804d25d210c448b87b707723382029c0072a320164315804f0b76014c7918e4280b3013c00395190b76014c79180591c86189421987b1110e543c32f4059809e001c2dd80531e46027a029c007036a0d9c06385ba809f001c0278051886a01ea027c00700a2013c306817d1afe35d498a945f01390146027800700a24c546bf405189221eec00383c90f72183402891b92a3218ac6be8d812a7e120c38c8d2280a3001ca8c860d00a235a423486e51afa18946c04051800e546420f954706da0d9c6b48d671afa189412c8d810906089c5e2864b17b1013e003860d02fa014c028804f013a01646ba409d9ad235f4a6d819280b3014c028804f1afa35a40c98051009e35f437480070cea014c248860d07921eec3dc91b90e2a36042418d22809f013c33a805300a212441818308809f001c2dd867506da0d84029821900a212442b28367009e1c5402c830304ba01f45ec8ab904de36a405b93b31659016604e8e3d000e10d4a29851080a3001c02995190c22107c31d945f0c4a18ac0288059075f10dc03d407d890a120c6db40599aea35a46c08d670cc6120c113921b1ef9014e00381b52a1a124447280f11f71014637886d71c1a1894708404f8dd21b5c72740098a623ee2003c05109224664004841f0f761ee40be80070c02517c7148d7500a6013c71d845300b238f42db8303062d01663dd87b90c4a27dc2f4404f8012517c714860100a212448cc841f0f761ee40be930d009e364c22a89f707ae17a2029c009000e517c0298e0900a212448cc86d10de2013c71d4053800e0024a2f8d75203a078c714860100a212448cc841f0f7605f437784c31c76364c2f9845300b2220447180530da21b5c2da40538f761ee49188e3d0c4a1c144f785e8800f00240038d751c7200fc03e8d9300e600240298e3b00c237e4a8b83d480fb01f41d743d580a20024714841f224e44740e188dd1c2e4ac447987991c7d0ebe0048e391c1237bc2e24317890e36ba184c71b0e75014e0048e290be201442489199083e4c34377804f062e364c70486d103c600cc22a91271102447440288dd25b636bc2e2802f1c7a184c32381cb1c2e23cc94f9536800f0144248919902fa001c029809d1afe181c37794db2a8d064e0e08d6680fb014424891990611014e00383cb00a212448cc87bb06da1ee41b3817d1c9a38b498686070dde365ca6d85e91c1a11546fe862f01c2393c12c822714dd001e04e80530796014420f87bb0f7205f46be8d811ae617b4374862f0782114c2f4860b1b0601f40c98d5d07fe4ac446e88db223a23fc82e900d07aa001c6b083af0b8210a46b381c11ad2080c8ed82d1038635b2214c62f24a601bc173912b0a1a148c3b88d8487ff35f430c86151ace36140378915242250220c9c4530dd217b48938881223a238c46e86470b7a18643428d6703d201bc48a8d6880fb1e443ce8d852a7235b2029c051083e198c36b809d1afa35cc2f6861308a601f46b481931aba449c43e8881223a238c45288dd0d064ac40298d5f07fe359c120820c87ff35cc1e0817903861fbc6b6872f11e6360a029c6d700a5064e0288d7308a61acc2489199083e0db41b384c32a5a172c3058d5f1b06121c6618193225601bc6b3826125c9064e29185391b0a1e44674407d80a202746b98453078235f430985ed0dae1acc33a83cb0922466420f836d06ce1edc1b5856904c610a44608715179e3574680807d04b20114a048069116e484485488f301f636146c182d10cee1ce460f409d807e1fc203ec2630d660db41b3825d041a2f3c114809c80a7121c25f405180120144029807d085e38e203ec60128be35d421e90510a2238f2029c05300a2171c0c98d8100fa35a430f83fe8b8f00244878d7480fb1eec317954080a7014431d807d0c7a19e4a04805100a601f431f86790da6184c31e80530bda107c6b685c711ba191c3ce87970daa360a2e3cd7300a617b420f911d00b235742e384c28cf318f430980530da617b420f867911ba44746b488f31ae6360c02c900d1aba358410195108cf3014c2f6841f0c8e1e34a9a87991b0518fe31e80091ae918f600481930876144601f86b3083e0db42b2836710124a4403b8df91b5e098402f822f178a29b40b580b915dd01f6028807d032614446b9461f8c6e01bc21391428a23014403e861300a61b4c2f6841f118214446ae87571b06187c88e88dd0c8e0ffc3c687910cf6361230fc41f201a358435f85c7884e548a288c2630c765022214c21f044e08346b3407d8012014c20f85ed1c5223046c981c11bf218f46ba40538012107c2148e291c76181c9ac8e090a2238e46ba803f033a0ab42e38e3d0dbe072c0e08e171bf2)))) (q (q (ReplayFast.packedGroup 6 0x6f46b342298796001c6f38daf097e38f41b6836704ba38240f3822912e523a63db83d68abf157c00f801700e6357a2afca0f079a0f242af831708fe01f43db88a107ae12fc245801f098e48ac6c04317879612fc03e836d06ce1edc2ef85d107921ab4384870d098e0974184884d13a224b405d898080fb12fc1e5807d1c8e38dc18b8db10916283a18bc01f004a23a203ec01f004a283c47484bf00fa0c5a447c36d111d22862d788a0922f106477948a18b6212fc0b8801f004a16b406890fb141e0c5c03e8e47091636c218bc4bf079638f418b8e368e0739746ba44e78126533c76b44bf897e28e40b984bf1472160c014801f002e22843de891721f6139c48585410a6e05bc03a81351376255c08d8d6289cf12fc51c816f097e28e42c1891721f622843de83cb0052007c1e4896f09ce150429b89db026a28bc381811b1bb2375420a8dd6922f12fc2d68a38914312fc51c860b097e28e448b85370a8216b451489d7097e28e42c183cb0052007c00b83c921f61c0c0b78969026a01d408d88a08e074eac1e5801f002e0f2438180751099245e25f8a39122e182e2d6860a922f139c4e3490b89ce273247dc3bd280d23de0dc81c71d9523d6003821291e741940de908c91cb00a400b8025071e163c9f28c690e9a043c7f848e3926212bc25a89ce91b3437ca7048c19e9e06f47a244bfa75612fc4fb857311b2253c25788e30e0223cc1d585a711ca16d41c0859711822924a5289af0c7e464a479c9f7129e12bc00b802511b6273434f897f015e09f404c8f4c91c7238c9d584bf11b223be4fb894f095e169c00b80250b6a293c477828f12fe02bc04c8f5e91df169c2da88c114920e041d58029003e1c6c0b688e5294a19544d7813300f6046475148e982da034230fc37d0c3d23964e6816d12dd23669d586ff11b2238e8ce88da91c327343f28a4891b323649d585a70b6923669d587070bbe176446c86cf070223045248029003e005ca529513135e2674039853f0a7228740878a2f0272040474648d9897e169c2664805929e09bc4c944bfa756177c2ec85d10796007c00b83c9097e1c0c26386ff0e0e1b3c46c919d11b623044ed8949149201dca6b8279100a25ea46cc7bd0fae236c4ed8a49129e17441e5801f002e0f2403b94d704f225fc402c37f03ae544c0ce8214897f4eac25f88c11492236c46c85df0bb20f341e48511100a1634a5684790d9e0e041e5801f0792544c98692410126201c2208995030e25da46fc0b704d23daa46dca4f0fbe273246cc94f0946283a46bca4911831f5c527482f8bbe174441786ae916f16542d548b38b2e16aa435c5d90ba20f2c00f8017079221aa450ce5d1bad223e003821490ff5514448486b8cb24b9a426ce5b1af920f6003836d06c20a2410a4839817251a220fc289083d20be2c586ac88d30df4234482b853e4de2404caa9095a2a92403c3c9100e3c3420b8ef4900f0f2c1e490d1282a435a402c3cd07921c0c37e94ac8feb16ac44b88ca8fe318fca704059912a4afa029c05900a51fbe13c826f12e51e8621c84cc8f3f15d42b989f08f3b16542cb895a8f370404473463f904616aa2f1c58d21f516de32a9241088111a61a083be885f14140ab42c38b6a10bc01285df265207842ec85d1003e005c0cd8293036605b403984690586178ca53879c85874a2c1c787b7058616da2f1c38f0f6e00a42f182ab0b6f0ed41b74469803e005c9459329052601cc2ec81b30ba2066c2db87ab16b110be2da919d2516163c1c787b70bbe17642e8801f002e1abc0b6863f08d2055c43f82110f361e7ca5281b700e61eac217479f8bb2007c3cf83bf073e06dc2dbc5d90ba2007c00b80730b6d1e7e00f85d90ba200a400b85e3076a0dbc15582f900e61e7632c842f803e0094067931f281a10bc4948271128110be142842e8f3746741c7858f02ae08443cb83b524dd1e5e9e683be88d316d48ce85df0ba21abc31f928b071e052c2e880290bc6141445e914d08d118fe8ce838f0bb21744014801f002e213410283bd076e01cc0d99395021e1d342dbc659280d16d62c7838f0796007c00b83c9233a4a2c31f81570b6a1c34385807308821e6a2dad4f52516467434f816d071e163c31f815714721e5c898879b08260efc1c8860b0b2214144a785d90bbe1b3c2da85710b6e16ac46290f10bcf25bc0b1935f016e26122dbc6d10bce177c2e885e30922128c25785b70e311e6e01480170a0a493c9f2810e8f2f4a2c1c7858f0c7e055c2e885e311790f6e00383da8f271a748ce4783871a1a7c3e64771871a42123b4c395076512fe2c584be8aab538408d85548a230f341e486a10a211d5e19693368e7b11fc38684788e5f21c499b46ef818220aa36aceb10da70ef475746c7823220f2342c0b71cf919f62c386798d3e48b233bc69f26a118fe00b802529ea31a4057463d871e055a30fc33b159918662c588328c2702dc9fd460b8f6e163c87d45c7853e0cec1cf830e8b8b195438d45c18162057a2dec81101c916d64ae89e5130e40f44bc45118b1a02b423f44e794921f6452744bf879a0f249394469a9f2084a21ec43d0916120c7c5443da10212147c644318512446a217c963016e2632214d09b204607ac7a5441f874246c21ffca430fce27321ebca3907ab290c3ed8a4e8773162c3e74309803e) (q (ReplayFast.packedGroup 6 0x35a203bc015003a01da4fbc1c11d7127c6819908f03ca3d5a4f7c381221127960bf817d2819278600a801d00e5277e0c0818306fe0dba4edc6a9071a49f24ebc3a3070644224e2c9d7149527060bf818320ad262e49f80b71315251e0b989469337132c9b749478a6e266c4e4894b02de274c4a38999065a0de44b589db145526661cb896a928f26644e089c512ce251c5128371072e276ea7090f110de4d0a4ebc7dd147d274e2a08015003a01d40bf817d25161ebc4e8c7ab280d273e00a802321d64f6c05749cda8aa4d7a33bc28b0ced271e3db838f2211270e2cb859d1a3927064cc832d138926ee1ad830e93670e849be49af874a075c12e838b06de0a9415380250142029c015499d892e43524cac4b50966126c55c40db9cce036ca6f8e82932712e42518b80931b3a8c748813d1dcd261e12e880704ad26160028aa6930309749ec88e092ff0a7c8bd497b8f6a15e43f64979a4660d1a4bbc0210036002a4b9c5971cdd00960eb8257220e0094109496fa70203aa4b4c3890f9d258e8b48fd685db046ca19420f83fa083c1b742e985da0ba483942eb9fe60bac7f3493b812224ea104c20907060a5a4aec419097646d48ab495b8baa0cf414f85d70b961cc24abc38d25ee0aec88f86930bbd178e316911f0cce178a4a7c06922892526333862f0bbd25062ca8b329263135c2c98516925b165c9ad85aa923b011c9b283f10c121f4a042c669010a112a005c00b2965242e00594f291f7002ca5b48f980164f3a479c00b271923be00593d491d3002c88048e580164e92092c00b02491dd600587748137002c04d48e380163eaa470c00b272d236e005938891af002c56448a180164e72435c00b215120be0059338900f002c975480580164c923f7c00b22e51cc600587308f3f002c9a3479d8016495a3cbc00b258d1c3e00592cc8e07002c95e46b980164b3a33dc00b2575182e00591c28bd3002c8dc45e7801646322f1c00b22fd177e00585e88057002c01545d986fa1e5a283c70b0a0d1746281921c8b6b140c8af45a58f761ae22c8c04107d50ace00385911bc637c41598dbc8b2346bc15882b51b85157e00381c71ac914463dc87b70c12549a25fc1b91acd11fe68a8beb0d6a350a217c8f917910ffe3dc86270f010f562b28569120e14b43d4867a879b172c3c042c38f6e0dba0f7c36906be0b6a0c9c18703dd0096005860725d5007e00991e4802f323c3f28d068017005c51c800b11b6238416183fe802f182c00f8017079a00942a0807513b616c40c943cd8b5e16b487d43cb8cea0f2604c857323110c5e2d192c485870e3c9ed88e483270f2c1e48702804b242c005c8a11472064c00583d502da12fc00f802501a2462c1614309850a03a2014c39f005106de19d916083670e8414491128327005c2e8819303660d040ce801f00e61764005837f051e529418481b7062e1954402940c862f007c00b8073032606cc005828f06120f2c1e489db0f622014a6b41b3803e005c039800b051e064c2ec837f294a0c240db88a114720efc2888c6902da0e440d9894f0f3a2d6432a88e30b5623148788a390f3a179a184c00b06fe529425f85d907424e7a0c9c8a11472064c46b41b38016228451c85110f3d064e45085b480fb4aac2d5402986763cea005c00b0b1e22842da842f07020c2451c85df0ba200a400b911f0d5e11bc0ab810f27ca0c5a005c42f0612124403e88a114720f2c00f8017079253340d9800b0b1a178c263894f0b2201d44ed85ab119625fc40881930e121c3413c94d683270f341e4847f011e4aa2005c1b30abe228451c84bf0bbe1744358894f02da169432a819300161c3a2d2c30911421332217c5a5085e0c2445085b509a11c3e4fb896f12fe40f44c9442f8b4a16241c08309223e4a2c237842e8b4b16944508a390e1e14fc46b470f8612228426945a582da01f42c490fb114228e42da870f0b491e8613c932e8e1f14cc46b46ad923a16de2db81c5038e06e483b45b791e606eca1f455f9142235c51c431794921f845214309914228e41e483170796157c3878155079a11e42c58309003e005c3d0870b25cd157e1848317114228e42af94f511ae0f2c00f83c90b6d157e18b83cd079252b418485df0ba21ab42af886b06111e8625f936f11ad157e1e5801f07924a2c92087ab08810c264ed83170612228451c855f0b160f522afc31706121e842af85df0ba20f341e484770d5a0e0c3f7455f8abe201a3f7c5d925b11e8618b83090e1e007c915470f879a0f2423c882f02a9157e4508a39093612cc502430993b60c5c1e683c9070252b4184894f114228e425a831729ea235c403870b0f623b5c89887ee87af071404943178bbe174418b86af114246741eb43179142177c2e885b50d6222844778a388453092c06341b391420f5a03ec7b7114201f40d9831707ad06ce03e81b30f6e228411484c707ad08a618483c9079621344ed41b38366228400f802511d208a4450807d11d212fc2ef87b70ba21ac4389831786c20d9c2ec85d108721c3c96f83be84530a3406941b38f6e22841eb85df0f6e174411486b100fa06cc45084bf0f421c4a0d9c22900fa001c45085d9003e0a3438781b3099a10ec47d4229879601f400388a10bb2007c00b855f1b5e379c18b8e3b11d2131c114828d0e1e06cc03b8e391253) (ReplayFast.packedGroup 6 0x540154077a44e1f3a011c44509190076949810e802b0054011894a802b00540c0801d24820b0c00a85e10bb6174c2f2807702da26cc320407780ee05f40bf931d002a0b0c175841f02da05a203bc077058600540c0801d24822544175837f077e0e7c19389aa80ef0b0c00a89e11ad20ed433b4027837e0714756401580ee258450280cf131e271c03b801d004e251c19e899f002a25540998119028500560bf8015003a060c039892b12ea35ac25f8a44828705fc00a801d02fa01cc74c81b91d2d033e03b8281129501de4e382c302fe005400e817d126a1ec40a18923058605fc0be86ad138e0eec32a807712a20ba451c877d1382033c4cc42e9866a0c9c4cf4143938e249c18d8923140a251c19e814312be28944fe89a1136e0dd42ce839b076643cc8c94143924e248c502894705d20cf418d80fd12b228644b38375076621bc43990f1103653844a981210285259e2aa896692b326d44aa899f0b3a0e6c0918848926b01cca0649278bb6007489582c302fe05f43568927126a271c4ac8655066a26c44da83f5136d26660b48e7c926b271c161895102fe05f435680770caa2562493c2c302fe05f4811906903764222491c16f14090ba650289c705d20074013894712460cf40b781329247271c4a3818302fa0e1c16d42e9858605fc0be82e913c25032174c2c302fe05f449389c70f561e94170831505d2251c4cf89231351249e3d889c692471f7c4d1416982d224d449180c1124d0606161818102fa492c175497d9d763c5c0de8ecc92d71c2c8ce493b87121d821ddc3bb13a625621ddca0f14690b0e4a589c9077624ec145828d058628140b7896b12fa282c4cc80b90b3a058c19a945493930eec49d828d139124ee51e893b058605cc4ac43bb877628ac51f8173127528fe1dd8a3d858628fa1ddc3bb051e28ae161898f929628142f085db0ba605fc00a801d0bca27244c78a2b02de251c320896b016e01cc19a8e7b1cfe068c19e89aa940b281451a43bb8bc2176c2e9817f0bca252c14883bd076e0eec0b691090c8205a46d38a3d037636aa51fca4b0fb628fa4e3ca2b1391250e14d8358927f43c44b942c3871e0b0c2c0894302fe005400e817d127e447c38589a780e6501a49fc38f134e0b0c4e9893e85870e3c4d387b7058605d414a83a92211269e3db89a685870e3c0c0818305860e3c3db910902ea0ea4634829092870ef44e38943127e2f4c8758349074a0a425e9c943138e0ef494b81749287271c4e983bd02ea0e9c9f28342927f008c4a1893f1255281650289c892a32544768409b8706026a5e7c7190cce1c6a5e3c18f11f1067e169819e978b0a949244b818c1a1afa5bcc28b220d2bbe1c787cc959b17f42fd87ca9597004c007813895930c1417c80fa80a7014c04948e3867a238a107c007041d2aa620d941491770d8ca14426b84d622ea552c37f277525de0098976836f0e7c0db4a8d887e5412293c4190a4d29262fc950a91430d94450408588ce0212447c361111d246e34a891a948b001c6b24a3d800e36924f9c03b285d27b61d28d2e811b18d40464731874a1cc24f2c38b295d277e1c3928291c70e9447149db840a52d2246c599091920061bd880093af54647ea49c58bf6416a165c007059522861b688a0932f0a9c395498b871e221435480ad02263dfc1d6498383ae0f42409c269102525c63db948092c3258400a801d00e625424b0c17f002a00740be81bf038a01cc7564959938a27224a8c17f02fa1b1e75881b91d8519de4ef82ea8c7b0c7414d949e84eb0e3433b416982d202ec05c895082d3260c05b895880471edc011838d2212008c1c6897102fa05a44eb83b5076e0e841cf93ff1492276c067809113da023c0a58a3d0c7a1b1c13a881312d51b1e013801d026631f44b0898b0d8e265a31ec3a1131d05a6011897118d22792011c015004618f44e38169015e05444b893db13cb283c0484169876e0baa067c01d004605a4067498b9316258231ec7b70c7a27944f94a0f941e27224f9c63d052225c494d89c685870edc16149e58706269a4e7c5972079269e1db91088c7b005400e80730b1e18f4175897502fe05f44d3940d1d823abc0dd89f31da21eb49454975850209e44ba49a785d625c4a1189c692e300742c089c7071e2a9452290eb139e055c8ce816f134e0e944b8947d151a490c06d870913c92a361d58290934f0e3c52293db21d605bc4e78aa513a6269a4f9c01d24862a324d3c027003a04cc4d383ab135625ac4be89f3023202641a48f2c948b29145524aa784164672552c17313912a361a48ed094df0ea41484a6d89ca412a522c9d31489293e1d28318949306040be838304260baa4ebc7b713ad291651f87e3148927b625784b913d9204e4b980b71025290e76381bd1e0522ae45588c8947b060c0be838505b5269e19b8325134d28e60bf81830efa0c42517c2e30f5e0b6a515ca4b0fb22912514c5972325288e13383b2927f1f8c49f4a1d8b16519a50cc3970726254a507c7e7147d28163ef8a4a93df0e1ca7b48b7894622da46fc58f0c790bae50289ef07420e7c1d1801d004e25f446f896a85d3283c17482eb1fd50ba617882e920c9283e84982e91fe528164f7839f1355237e0998119131e007401180cf11be252a4fdc72d251527be4f78015003a25f4039894b04f2))) (q (ReplayFast.packedGroup 6 0x1fe614487f89347128c2578ce2933f09e4a81499d97261e024ccc32727c51e860b687a093230a3c23447a18f4205d24c2c7df19591e866a087a1128b351c3ed8d428f431e846a38945168525b608c892c92cf09e44b0c1871d5d25162cb894518e2256e08c8959a326253619390f8928b0a341c094a5127b1f5c6a247a1927a2d0c5f58945051e2b3c1ce80b70b2e2e443d08d14928b2fac3eb8597159e251449b8d10928b0e04a528137294a2b3c05b80d5128a04641378f6a928b165c49b8c5c8f43128c3d0493d959e2d045f485971a2624de251892f816e0e74492c26f265d2476386919c917300a49dc81b6916b0bac47d43598b1e19e2110c825104e0d644338220912f167444b48b382d21c6a44bc6b501823ce489d899c905b004c272430b861603de07b882c90ab0d2c18a482d80d604e23fcc34117e11fd614794a48bc30e0c2f045578ca21c6a28bc7b30c9e265c06744a7922646da22ec08f01fa237a22dc32d072e27320c0c5a3030205aa1e2c6272a1219620b1c38f078a4b540b188de878f028c054802a878b012c7b4915b15dd0f0e042919c878313642c485310eb2460c08680f101fe142a0b1d36515dd05860b18a3702c2291c0b083c30fca1f841e08a4d13962904945816d29ea25b44fa8597129a12bc282845c87831f843f2816107860f041e383c5149a272c50d8a41233a4a2c2b894f50cea1cb44fa84ef115a225c492845a878721543eb8a4682c305841e18a4d129a058c51b84a70fbe272a253c3810fea058c51b85750f6a0f1c1e281490b2e155c41687db12e6464c5208991135a0cfc898412789c2049c081922887870f0c1c7816307820f1c8ce928b0e9a1cb451b89f5143615c434e84ef148222a446384a71396253425c816d116625b2253c1630fce28da1e1c44d02c60f041e383c5233a4a4c945867507861cb450d84ef115a225c22d8a37094e12544ff853913b111762b983c1078a117446f43c382c60f0c509857713d10f0e2b8857313c505863fc885502c2145c4e588b9123a1f9445a838f078524764f187e70fbe28543c98a16917315cc2c983c1078a253425785ab118e225422d8675233a272c45ac7df1499145e08d87f482c321543fc81610a2e1fd60b6896c8a2f1fe442a89cb0fbe1f94526838f14360f0e3a68a4682c30f0c1e385930a2e22e4416814902c20d5445a85730aea057c3fa8937017227e23fac96713ea2934a7a94a314821f845234509871e163c48e88df009614241f8860515dd117604787f508b91fe63fc8163127a293451b896d0fbe24ba49ec3c1078e21542c9857112da256c45488c70b5624944fa879314821f9c497c16d13952496257894c90ab058c51b47f982c60f1c1e28149130a166c08d895912c222e43fc882d02c20d5442a85710aee26f451889e907024f6c048893c82c705cc0b189ca91c7111c06748b5878e0f0c45a416382c6238c4ec416382de25b4492892f02c61f64504919d0d3a1f8c501416382c62532497c99f13ba058c49749398e820b0a492c16f11c6249429b8944924b26644928985127126664718a0d13b2127c4cc4965808e1b320b1c49f02c525164ea8945140e127c4b28163140d268675b8fbd29ed267e4a6816f11c62764255899992da28340b1c39702c5263e0078de082c702e40b149858b3625648c294e092bf21e43ff919b076505ee14f817a91c7257c0b7896c916b238c45a851682c70f0c1e2859d227a058a4b0c59b02920f1c1e2897b12c125d6031924092cf05841cb89ca92c322d44ac495f8a7614d42a089611152257c2cd8959117220b4a7081731395257e1e083c7142228844af8a270e6615e4277495f92be15dc4f3838f02e626e49ed87e3143d258629a89610b3a166c4ff4961916a2564516495f87820f1c4adc9fb09dd25661e383c30236145a4abc32f028d13de1be91ba89eb13d42a784f692ab255405d80b7165925565ec80b915e9248e0a5949d021d08d611a892312a71f7c3f28d5a924708d44918cc092a351143c0494983f60b2a4a3c48d02d524ae495816d02de4bd44a38949124600124a5c0f1021a0e1c9da81fb05b525264a3892b02da05bc97a8a9b0fae2a7a4a3c92b0fb224ac0b792f5128e1f7c56849478fbe0012495c0f1021a0a7c1c3892725ea356c0b78387053e04340788927128e1f944954947800a2b4a49ac145103b2074075492b82da0e1c14f810d01e23304493d1830eb24e0a491c7d7197d242e14f8fe505c523ee0eb835d054a08545bc8045005523a60eb828b13d52396137934491c70f141e387ec91c31a44067489982c616f62de882890ff0c841928c12905f01a447847d38b021f4a400c899186634b439c8d4e8fdf1a84218479f84d207548ca886d10011e764c28c188f2f335c3ed8ce08eeb01249a0473f83ae0982398c36322151c3e02d887f1ef91c0e3018669019d026e2f7873e802b005404d46fb802a25222f1c0150bc51ae600a89568cf700544d74677802a256a320c0151215179e00a88fa8bcb005437d45e1802a23a22efc01511c9049600a81248bb700543ba408d802a02322e9c01511c5123600a88e08777005441742eb802a1fba174c0150e610b0e00a879e830700543ce4181802a1e5a0bfc0150e1d05f600a870282d3005435c4143802a19ea099c0150bcd033e00a85de8057) (q (ReplayFast.packedGroup 6 0x28b603d8070945715d42b88ac4944f213c06a4a258d9e1c4a510c4330872055227ec47909fa11f250fc28104de2f0a50dcc9b01762f0a50cc071209e110250bc4b9094612bc67342c5800e0b12217c0d7085e3c4250acf0d15523bd2509c4b509463332329c64d0ca6033a508c4a3095e33b24a3c3a9128d182e30591be841f12d425184af198504fe0eb838b1246441c1098157041e156c507877d027d283e2968539141b47bc80a9112941728140674a09807a237a503c10f0056028446f4a0589be1caa4f3c02109c2412a4c5c84f13151d8605089e68d4b1a943b049f98ae227e2501c2a512e127fe0eb828b042527f625184af191127e62b98cf293ab2d5c6348b5093a3031c0d482eb107926ce39c87331601268e4d18add0fc22b624d1c7db0fae2b5a4c0c98116a61f845a749818fb61f5c5a6496396a21f6c5ab496195be1f5c570468596aa1f5c5ab467995c21f6c56d46139546067e3ef8ae0801b067c247800d02a6163c33c8acf04f22e4212fc0c70ff60b0c12c419f891e00340a9858f245a4a2c33c94f502e60e0c56789630c260a34898825f033e04ec4c089608c27258c247800d02a6163c916867929ea05cc4ea8acf04be471c986813b0c26260459e868517c9184ea7a868b077a4c244c08b3d0c262f924c0d4f51345097e4b1848f02a60034945858f0cf253d40b98acf11be097c4e889b3134626024e8c25f29ea0ef44d989a3185a2e3467a832f030e026479949b3934600124b1c48f02a60034945858f02e627544b189b3138e27424b0c005185a25845c649d1a45a1edc96080852909272643d8544938f163c1c192fb226126ce4ea8153091e0034a7a858f0cf2258ca699331026a052c9168acf238e04ec4e389b31cf9271e1de870d1319258e2478153251605cc46f896322d926066168b8d19ea061c04c8f3092c7123c0a9800d0706258c898858f25f5258e0a9817313aa2b3c6a094e7168624bc5f542e98036003c087400d82a605cc567800d05d1239e4b980b728b10ba624781530b1e48b49458603159e05cc04888e705d2237c1c187b7130227244e381ff154a0e8403b836f24de261c4fc89d5091e054ca5389629303054c5678173012227e42478153159e05cc04882e911be023c4ea94a329ce27fc465881101d5239e0a98173159e02444fc89d5159e054c0b9809129ce123c2c7922d05d2237c105808f2946239c5c889ff194e232a473c00d159d0ba60a98173159e0ba44fc809085d3054c47383a1029605cc4ea848f0b1e0e0ca5193e5251626049f582e925f60efa174c741245a180c1c18f7f29460e843db83bd13fa1a4400a82e92646452c4e842e983060ba40d480f5062a007c08749fd8c06027c38188d701ea521a4c0c28903ae2792473c0fd02a605cc4ea848f159e27f41cf809113f2539ca5193e5130212e459f8c2f11ce31ba4c0d4e71686260487888c513ff34ac2b885aa93fb27fc4fe815302e6123c2c7916d28c527f6247858f02a60e0c3db94a327ca48b4994928b0d2227f4087801103c20dbc7eb8293294d27fe4ea80d5159e26cc0a98173001a134423f80d71f4d27e64fc8d4493fb008407a8fb493f31f846a149e1a2ee255a4eac16d02a5003600689e11a7d20b6161871682a7123c0a98793091e27540a990eb159e32b40b7882d04fa2e42416c82d13f127ee0d48a4e93f333dc68a8b431722026424c93de93970a4438c41539a86054c65687e31a89054e656848f13aa2b3c0a98d0f232230bc1b8816f167e0e5c9af90f110de0cb44e583b282a732b424789d502de2b3c8c8828702a5266e88681a911ad054e416899b186243c41b8832d02a527d61c6874c93d320449a749d593aa3502474c38d0d3e23a43c149d593aa123c3c989d5091e163c8ce87710cea32b43f2848f159e33dc5c88d4504fa02649f28c311a2a4afc44d884b032507de15281f693cf029c01549e38556534c46f49e1894a34324eec32f028927663528693019d27566a089d3995a1f9c6a149cda2220aaa4e5c281050a32a24e4c28504f22e3a4e3c26f050a2f9a4dec5cf20710bbe88882ee936b172c0ce49b393662ca24d6c1f504020dba44cc7db0121123e2478d468abb01eca03448f936a1e84567848f0fb205bc4168b911686351413e8d15133602e4414881127da1504669448f8aba26d444c848e93372d0c9af8d149133213c4dc47fb8f724592247c55d136a1e844d687d90fba35146a1828b168633dc4168acf0716345405c859d088a12649af8829104e20443fd881b091e1acc4cd889919a6023c9f694f707624d5244ccd150172167424c8898905b0e5c5a1455d936a1e845f5816f137a2b3c1ba82731a2a2d0c79c90f110de15722e4c82d07dd05860b085c891ab058446a47f382c21fca4e0c59d125d26f61cb839515e126e63ee8d42936f20bc38c47f586fe1fd24c0ce6f23262eca181c3a90d420e140eb828b19aa0c0c5c9888f01560b0c9db8980936b1e840b98cac936702dc05c8bd4936304040c382bc8ab31a840568558935f167424c892e835b192c0d68638935b05bc3d0c7a11a8125de35080ad07bd213e14589828f43351c3d0898485430a2c0eb838b075233545c9884f058609744c08103276e0a842b4944e825707cc1c3829f067a45c409589770bbe12349c349ab815a4f824d4c08f01e1) (ReplayFast.packedGroup 6 0x32e45d8871b0d361bec0ff868518ba31c41078838976312443428c5d10712ebe50888398b2e16ac5ea88c521e222748c98baf10722ec265cc0db092232a63428ca798ba165c5ea85ab118a43c48c98bb69183328c8cb80dd1181328e7ba8f97037a3e1a650d06b037a4272645c39f0ff531c6220853127f92ebe2cb8bae98bb15d42b98d08975f25cc8c98bae985b30b44c045bd92e602dc2de4bf78fae1f845fb4c47988e1f6c63f93f917f5311e5fa93f918f130c6191828f01ad307e60f87d70fc234d2616c597185a24bc617cbfb0fb62fd2616c5970fc21f5c4978bf6983f34e43ed8d32916b069c45a836e98330e84144837f2316107c01281a717c919ee144841f034e19ea45ac2a7035222d260ac73716712f2e5e58c15163d221635488851efe085a330c5cf0cc1305613788e6982751149fa8180981b3b9c5128c071e1a18ac32e86010126071476b4c0783963b5a5f6d2ab01c92f9e0988be58ec2052c5e2c12917892c065d38bd51601283e4668a0e827f02dc09f4b4197ca02dc5a04be5966602ec57d4bdd8042004ca3d818097b3506410c4a259dce2f9c76b47978b4e1e5c66e49e5894612e469149d58f721a544474995aa02024a4c1c093130607240dd907e930742fc0de9074858f0b1c1b7488997ca34da321c2850c864272404c28903ae0dfc87184308fef087410946eb8b961fda32dc5cf0bae196a36fd09f0bb2436c36f90e08bb31b6437590dc827f02e45ee40538a720c8c09f85d90b1e4a2c8ce932918d20dfc2d384d510121ebc3d583bf06ca279410880528bb314e4191813f27ca528c8ce820b11be0ba41db93290d261edc9458c690f9203d4503801127d60a242c785090b4e135440487ab089610bc28f8a14827f14e409f44f58e322f3c367413f86462654147816d06fe169c09f82270682264406a836306ca0f44266807b01b6052c2ec82df04221eac38d413f8a6601ec1918995051e0dfc09f83bf06ca0f449ee820f0b4e13341c8816d2262035436880db029626345ec8111125a13d209fc53306462654147807b0fea05b41bf85a71112075c4c183a1027e133410786c31dae35ec1b787af0f521ec438d8f0d0d360bac0e081c705523b240498fdd147d2226191828f11121a8408983d113561afc0ed8f670b962892444c0d500f60c8c14785a7099a083c59b83eb17da2ee444481b10c56285227acb3b160a275427a8b2697db4f741078bd9963a2f245eac5970c7e25ca2afc55f1af927dea0688f713ee3ab25dccb3701b6139c9f890d90e3526561918bd902da14e43fc85a709a626545dc8bd497d31f6c6414be7837e3b225ecc3230a722f625f2c7db1a792f662d384d3132a2f625c8c37f172127361d0837f2316107c4e69111221e1dcc2f44bd982da0dfc5dc94a517aa075c1d0807b1af60dbc4e691690556175c888937e939b0e840eb89892316006c4e64bd581ae035403d8bc19dae3a0c5e08f1097a7052c4c64bc18dc625525dcc28901aa01ec74189550fb62d0e5a18bfe97673b5c76481c11e192e460eb8289154a2e3e1098b4f0d7d2e36a139240969f08643038212969b069c0989250827f0e8414481d706fe462c98c88cd22d204fc49193a28e5315a4394836e968702ec05b8b32968302e45ef4b37814e415406d432395de0c8c6348612965f21e41d9432395de31a41914af1817602dc59743238646169c11a482197821f5c5df432395de31a4191882115de326c2ca84a3198215d44278a1b15e12086993832315de208429982a127ba27f464d8a1b16531654578c5ab11962044576ca1f01d12086299832313fa4f741918af089eb1ce408083d309ea22c4410895686472bbc63487df1a5216542518b290b4e044c07e8b37187e05d40bd8533190634f4191857115d92cde3ef8b2915de213c5ff8d2909460dc405d839504e60cb49e14b29a64e1f7c6848aef1a522ca42ca8573095e1f7c1508bff04e616ac59b88ca96531f7c5948d08967b04042d582b70ffe234259bc81126892ca63ef8d290b2a14cc3ef8c3f0ae612bc4f08d3c95df2bbc5518b198fce2b6a577caef26522b5a56ccad90fca1f9c3ef8d5495af2b5c57ac7e70fbe3562577caf515a62bd457789f515ad2bd63f287e71aae1f7c3f38aef13ea3562577caef15a62bbc56b93e515de322c50b8af19936329460b859513c304044f085aa95df1f943f38d570fbe1f9c6ac93e50fce30e46918d3713f2285c2ca832d02022bb68bc85aa95b32b643f087db19792b6665b87d719712b5e65d87db19812b4e65d87e1197d2b166238c4307a63102540cac515022c62562c0b901762bb2561c7190e2e19241754ab98ab6388a558c26d14f52abe5598a85892a2afa2f3c58b0bcd2a0605b8bb8949f3dec10b44df871a156c26f87cf0d4a447a4cac4a3132a12e46654a37950228dc561460b8c1602940154a4b9ef6456c10d4a47948e128424a8ab0948f2ae42568aae943301c450c81b10b960fc243fca4b10fe291c62549b393662cda525c87f1495293609881290055292e19b832d180d291e1998c00948329046098cbd0e723282520cca3182a1ccc6064a3f8556175c904417b867a05ea51ec38b06de4f240eb86ce9473165455f4a3795ba1ce45424a3594aa296c3ec8a5c90ff0ca443f4a31853e0c6234ac6a70d2a033a305c60b0055)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240d78323051e0dfca52864da9c6137e52f8ac715121e6c549431793a229ea15dca7701822aea0d7c32306fe193410687f726520aec26c8587223e1f3c34981330c6a06bc4f680d522aa49aa0d7c64d05761fdc191837f0b0e447c34987cf026618d4a5180092652169c10681af0a621e3c0358316857700243fb93290b4e1344326820d06460aec40a89ed0f1e4554a0285a30052137a40ac20d24324d8c0d7854b001e01ac50c42bb80121fdc9948a470b4e1344326820d06460aec3c783a3110a4a3c40a941b07e214e450a8aac93db0024a22878e93ab1f34049464d80120c8c4ea87f702da19324eac3230012169c1de87f7265227542688a47132a47844c149d5840a46724e8cabf1e72297a442d445227e304a326c78f022602b444243b5880219341da45519032206c45488c90aa216aa4bcd1cb0a591fde00486788fdf2b6c3f08ade8f1f29ec56d8abf14be225c55943b58ef218e2164c887267e0852029d5090cad0026191805300120b243c783b5144e1a8441e87ef014a0e8414481d706fe0c0c066836f11f651c23c7c12d064600241bf83a1154a0b240eb80530f1e25e41a389d100a60c8c0048aa505920dfc14483a1025a075c3c785a712f20d643fb80b103661b0c16182eb169e5094047871b0922133429893dd0d0a165c5f685aa92f32a941d0828903ae0dfc66a883928260b0c98c89fe8fef2a948c586c307420a240eb837f0f1e30641758347107a4d723c7c7fb17260d1a164c32300122a9414481d706fe0b24321c113015a2e3a2afc1d70352275406343b5954a0e84144837f2316107c31889d503ae27b44bc811285930c8c00483a10512075c029837f0b4e1344321855f025a1d8c16483b510124c648e2910f00d2469c63843b58012075c19182890742169c268837f154a190c09682c900a620e4a0982130f1e4c62164c32300120a242d384d1142e0dfc1d08aa50c86157c09680530ec6075c1da834710124c6401782c8876b0c8c004828907422a94029926f07691e3e05e910f25e231c2321c1d7284e190a2afc32300120e84552841f231618c46f59451142e169c268828900a60dfc0eb842f13023a0c6bd8ed71d4602e44f682850232318226ac55f1ad10ed650b85a709aa0ed2321c1d7171a1fda217c7b7233a163c5d743b58cbe1e5c1ea86431aad00260048ba7064500263c78009076a2bdc21786a1098e1c6c21b80ad02a910be004878f2652014c191837f085e10e4578826f0b460e8c0b583bf02220c6c1ea8d27028a02eca054af780120ed43c7932900a62bdc263821895ef10bc1378e7d01760f5469343b580f60ed2578c42f130210e413794fe876b0c8c004878f076a1a84447837f07a2044c4d5836906ca0efc7b386bf0e26172c51e43b58f1e002499480530646169c217826f0872134c7ca8c0d01b602dc1da80ab014a06044c041b1836243a431587128f1f014c004932906460a3c21c812d18591b8e35a8d568873128c25c8d210fae347a1f1cc7b0fae31e21eac7e10fae356210cc0ad01b507fe1f1844080130024191821900a604b40ff861f0dc628441ac8ca883ff07fc4878219001204b437183d50e3210fc0ffc0530646086409680090dc60d643428b4101aa0f541bf81ff09222bc41cf83bf0f1e10e498f478f8d0a165c62e927f0a622f543af8be31d122784745878f16012bc62488359194d07fe19180d500120864029837f0e321c5c59b80db0c9643640ff82eb19160d1c0d88a1113291b8e06a85a709a2285c5a08fa71f2a1b8c45fc26f17f10f562d3812d00120c8c10c805306fe01ec266820f01aa036c45f87190e2e07fc6068bb9068e08341ea80c6917f083c5e047c997aa53bc496479585d6223a217cbf7185d0b268218bb2858f2bc45ed80b915ed0026191800900f60a3c50b805306fe0edc0968c2d0f6e46742c7928b041607e4301869302ae01dc3e482c91f5104b60b6832280130c8c5d38323077a0a3c50b85a709a2014c004812d185a467410288bf132904b60048323076e169c1de828f142e1344029837f0b462f74a22816b025a06bc4ca800703ea18041b78ee70cb2175c31382ab1e2a063c3ca82c680130c8c1db85a7077a0a3c50b84d100a60024616919d040a2d049fd4009851e285c2d1944502d604b40d79407085e14940048440858f0b1c623442f910e10bc2928a14903f2d443f08b5489bf137c29642c78f6e08140fa82c7103d2ebe03b89d884330c8c10c8ba782da0352401c59521a91f36a788ca08b7b34243eb8d06858f0b1c3e642198b7a18944018c3100a60c8c1bf80d723ea1b3c2e681db042a086432e93f110720c8c1b1805306fe0ed41ac814b0a624e9a41cc88f06fe4d741df45bd975e01ec21d8c311072035c5d7832306fe0e7c1df8fbf00f60c6c1ac91f5288a187c029871b09ea1a6c316875d046e2ec404785310b7a128c2578bca8b7b4f7434285970b7a2f8c4f09083174e1ccc5d44bb18d0a084c1b483191422165c62e8111115616aa5d7c83901ae0c8c2d3837f18620e7c1df91f5288a2ebc26686ff111e2ec45f28be7080601c431882f914792ec6447821906d228f43188b41263d2ebe38d80db0d36201c37d8be517ce01c241cc6b301ae20e403d8053064605b41ac853127ba2ebc3424839a3ea014c1918c3101ae1acc1bf816d06b2) (ReplayFast.packedGroup 6 0x2a1604c84af15b104ce14683a1026517068ce868b0d2e0e0c89887b7051a0e842578597001215cc2d588c521e2464c5b5833b04be2d941b489e10b822e2a099c13316021b0c3bf831921fe096a177c29900120bbc8a049e382320e6c4964331a32627a441442ef895e165c2b9807d80fa4d3a16bc68115750a662d381750b2e0bbc16b80090fde016433c83830f6e0e842b98299233a4a2c9f2809f0e961d0446b901713c50a660048a690fde016433c838329461edc1d0877d067e529c27484f706de0a645448ac706ee061c1978b3c85df0164542828d0ae60cc459b83a108d20bba59bc38129490cc614683a10b2e00244b087b7070644c48ce928b0d2e1a2c3968a6915be16ac46288c721e221648c98a930c3e097c5448369066217040808ac68bc30e948dd45c1851a0e842f08b010d861dfc18c825b02221702580c87b0bc206a41a348e98d8623a257bc0070e492b4e58d87df16ad29c619e8de490072b4c3f287e71aad1fde69387e519351d9619787648f37165c3cd47798162200a22fc8c521e2464c63e40598fee2f443fb80590ef22fe4256800914f62d7404c867f04fe117c073816d16811de602c8af716021fdc3bc8bab001229c453d8b5d233a19d455d4a71892a12bc5384b2f97fe1f6c5fc4b018fee016458080590fee2ffc1c08a7b00122d7404c8af70796165c5978bb72326209444a919517bd2cbe2b994a504c6249c29c8bc8960305b457d4af78fee2f443fb8a11001229ec5ae8af1895e02648ce867515b3117c9a74abb813209e49a793bd03252a565fe87e117f128465fe87d717fd1fde3fb857300b228440b685a90a9a24bc5934a118ae62aca3fbc7f7156601645088bd51575273e5ce87e117411fde02c8a9515b2273c0b68b33095e16543fb4ad9879601640b694e30b5623148788316952b002453484af17aa2a5255dc16d164d2abe0b689628eaf2e8c3ab8b9c952b05b45754a4782320ca44244a1998fa1f846404a1798721f8461e4a0f9a061f6c6844a0994122e6c3f08b9e94131f6c3eb8b9887ab0f546ab87db1ab527f624a8d2893db320c3eb8c8093a330f43eb8c3e939b06840db49898a4a4942493c07d29251de63a7935326560d04493817d0e161de43d9494b8fae34a2338c6710895249e1c1874f26561a1c234834106c61a3a03ac27500e923a63258718916b12bc52346718ce20dba3c7cb410f1d190e1c58642841f083ca6341ad880a06b244cc389124d058602b8160910b4c7473e4803892a200a2ecc6f10bb10b5e50b8a46858b0b5c162470f8c461c3a435c369129513de1cf84f689e72b64279481595ae46023f8c68711d11d5e36888988e5300240064425884a16e233bc28917e118861d2867682c318840b0463f8b361fc22fbc4190bed154e1ca839715f5016602c83cb94222aba1e4c7df1a510aae4fe82aa82870e240a187ce82f7125464a405982f60f243ef805917fd05ee0bd83cb0fbe154c6848b570c7e34a22a9c7e70fca1ca43ab8729102a14cc4fc85970b56231446890f110f23ce41ca93e518d230942a98b84902b340c2b98597072a163c2d5883311a230e443c832d06e209b41d94757802e15cc3f285970b5623148788f391a4d1ca65938b5516a215cc39489410b551ca61ca88d110f24f946348b0515d6154e196837114450f2e2a983cb191d18fe2b985970c7e3ce21e5c5730b2e0f2c2d5455382f62c6a1e5c8c521e23ce464d43238fca1f9c5fa42678aa62efa0bdc3c900b21f7c5ff83c90fbe01641ca8d091a520c8c5d1837304ce05ec61f832d076621d440887290c2505ee3ef83950b4e08d4156817b0c260c943949381266d05ee61f817b1905016602c8bd117be15cc2ca85ab118e2254191919d16ba0f2c53d405987920e5402c801719da165429989f90b56234443c832327ca2df45598757184101661e483950fca163c191919d0cea01644198815170a2afc612837303aa099c04c832d25fa07c240ac573072a1654435837303aa099c40a809929121ca240aca89065a20542d5486b872a29a45b282730b560cb41b88815965e234202ccd270d562b7c394809900b220323fbc5ab25561ca21e4cc9b191e0c8c1e4861319822f0c3cf8b748e53026413494368793323c64d85950ae616ac463889506462a8c8ce867507922dd22a9c7e11779117e2b9880d10222254465845f0aa616aa355c7e517410aae54a8495152d09d601d8a08825b1fcc46e4009864604b4004828906fe0e841df81d70c850026191812d05120dfc0eb8009055609d43fa861f28f2258213ac12d05560c8c144837f07420efc0eb80090d561ca416582748e530c8c096828906fe0e841df86ab068d09d613a89608d5704b415583230012089c0b682ef8a661932155c323025a0a241bf8009055652943f742ab864604b400487ef05120dfc1d083bf03ae0d0439489cd0fee45a43b182ef101221ac88791110cce0aac4b886aa8fef0e8414485a30f52283a392c1d711691a4e392898885df0e8414481d706fe10c441e82ef263119f672c9058835f14cc4b0412d864606bc096867d00121a4c4b0478f94f6297c0608abe8d2714cc096c323035e0024096869306b22582349c323035e0a3c30f800913221a1c1b28391074628ac1e8800914be2a4c08c892d0a72531a096c323035e0024096835912c2)) (q (ReplayFast.packedGroup 6 0x1644a2811b07aa539c2b985ab125a23241ce881b165e0a243fc8b370c41193669187db1a51137e2ef8156855731141fa8c40835b31943eb8c6280fb048408d8b068047016401187f1035a05b495c82ab27ca01f2155c05900461fc40d6816d257215cc00684df233a4a2c94986750e5a193415585ab0d02231c53e8895138d1a0639685730b56231c44a88a9292226c454c464d94c62d7c5b684af0589137e02c8023035a05b495c807d8ae619fc03e8612889f4d3c544420f9856249c56341ad80461fc49938059001a0e04a7381ad27ca089c1a0844f15762b4c35584af041e297c5498b3d0caa14fc08d839b104a2b1c489943317c246da227c22727ca0e0497a94a504c624f42578a5f15c229a45638b3d14f605241bd868109ae20940ea897b1086113c0f841ad80b20034a7385a70c9a528c8ce85090cea06b455d8a8509bd06b60bf8649233a163ca518381294e0cfc1cf877b0e021c342a181ad134a2d362208637062a2d0618882a50269193602c800d0702539c5a086ab095e083c29f864c8d5715cc2d5893d0d560c6c8984abb8ae62bac5348abb16d52d061c0833f294a44c4131893d095e2a2453d8ae114d22cf41bb818703aa1a049e08824927b15cc2d588c5119643c4408893d269e2cf652f93c514f524f65758a690ce62d723a7c3890e9e4cac19e829f0d1d1fc60118059127a1fc40b692b905de467433a85730b4e4c0425780990b56231c44a92bf19351fc60118059127a1fc4538c5a713911fc602c800d14e212bc2b994e70b56232c40888c910361fc2538c059127a467433a800d14e2539c945872d0ae6297c5348a8902362c061bb8333030e0f2c2d5892d118e0d449bd4a7197422a1456f4985918e29c249ec5a7046a05b48a094e70ae6258403ec4af00f9008e634802300b205b495c893d0ae6184c25785ab1192206c4c283b5189d2bc639c9490930b1c944c286128e4b0a2c3924985993615cc25785ab119620444728bc28e4b0e9c1c581d70e4924f64c28caa8f4305b411a402398d201642d3893d00461e8466087f515a715cc5ab8c8315c22aee08d839b095e24b224ac8c910360ed2011c05929ce169c3da87a100462b4c64d8573092a16ac46290f12896184a011c38b00b224f4a7385730fea008c898831b0d5629c61e585aa8d57232440d86ab076a2c52355c8c910361aaa011c059127a1fd409b94e707961e3c06a85730b56231446390f1113a29c418b8b151666048422280231b421fb458e853f09ae2cea538d19329764cb249ed4e70d0a24f46a38a711a5124f634294e7127a1f5c6938a718ae612542d588c521e2512c4b04a53870a3d824f4c27f16e5226614f810d113203c247ac1210236294a1abc1dd0bc10ade1c281d711ea35aa018c37104ee061c0188357056d271e04c9189181526c65b6809923123242392c7250ff61a6c17582c327e523ee8a7810e8e4b0a2c0eb83a707162de444780a10e4a0dbc12b80cd11f5249e2578573269e27845c547f1a69e2e8457583390d57046c0a2462182da0ed458a8c09023627721dac12107810b16080920a85331c048ce4195824204ce08d8b1480b304cc14c8059002e0b143ef87e71a12340c2c7838f0fe24a2c3a6883316fa1cb44fc8cf318420cb408083b5032a316c31e885910e24cdc55943b582fe1b0c0d483b5041e15440a342c5853204cc64741958726316a094c77d074a0e1c19e8621053e4d4c5388b4d0ee6033c09485d324ea065401582dd03ba0b12099c16d02650f06193814482670f04099829915662c9c68184b90b2e1f6c68494a327ca27e467989e118410f0609982991a0e1f846814133879601641468299026605b40048b3715662c9c5be8c5b0b2e09e4a1680b919d904ce0b680590532341c3eb8d09070644c43db828d156600245be83a1164e4a2c8ce85970cea1a2c34b86ab0b5627e41e0825f06d2077409946aba2620a341d088c5118e43c4421919318b6187c12f8c2103a61aaa1e0c3c1068d1aae1bb827903db061c0f644e996322a7214cc3cb0531117e69187e11a4d0a6614c845f09d22bc42b98abf25fe2a8c2ca853306e62b1c2d588c727ca4a2c42c8a890e5a0cb44d844e988be0a64004857305de14cc5c28b8b0b2a4f9455d445f853200242b986130cfe13a42d585950792117a33fcb750fbe2e8a14cc16d053113a64f488ca88bf165464d42d784f2064a14cc5a702ea0a6400482d7103e258c9f28aeb14be026458287fd16a10b5e02c82990012117c1138aeb138e297c2578b5705ae2c1222fc685233a19d45758a8514bd0a662d3829902e90cc65ba87e717390bbe3558b7485330a642578597001215cc1778331124e528c27493e515b2117c33f8a8488bf12bc2cb857308be16aa274c33100b2249ca5187b7053212bc2cb80090ae61df419f94a709d213dc8ce8675150a2b665c58abb93c22d92493c33105de0a64257859700121d5c493934f0b2e202c878919313c72fa463e492780121d5c04c84af0ae62cdc13189270a721e5a3abc5a70ead0cc61778059053200242e08009139e12bc2cb8331143117064e783d50f6e12bc8ce928b0cea180c35781df09ee2aec50b42ef80b20bbc4e38059051a0bbc59b83a108d20a642578597001215cc2e0833119060b5c60445c193c62daa177c29900b20bbc8ce86750b82) (q (ReplayFast.packedGroup 6 0x2d741bd81f325ea4de45f180fd0282205c40c881b21e2210c45488c9265a497c93c85ab06a603749b541b794f6046c3e484a317bd00a69a98afb002e0df4004893d073e0a7c29c877d179201ec0db80290a6608341e7806b0a424ea40f9858d128a45ac2e583ef109a15b249eca7b0aea2edc51490f1118a26c2191c3232895088e111826691a34d349bc4823864a2cba410c19f264d1f9649e8bc284cf099c54a801729ea2842191c823116d099e3f2832304cd1f9600b868910421f9446849bb83fa07ec0aa49b1916e2f7a4c2d329002d25ee356848116b121e6a7a8016833f067c43c816d182d24c647c93788aaf131c2ab4489891224c2419cad70b1620ca4acc76b152521e60b6887892a7128c05d8a3b116d21e600b89530712162c9ed883310f1254e0cf8613198215d464d8a1b09462ca226ec16509b921e643c8016928b15ac63a494387124ca430c93db139d24fe3f38c38906720cc56b493d8fbe2ffa468c7df17f51b8e3718d2690a734a435a8d5883b307648df419f90a6067c1d58221100521e69ed880290a7067c4a9481d8946319240ac7df187d067e3f3819e841f03f4089419f833e0eac00b86130c322a220cfc19f0fbe0eac2d3820f102a0c9461c420f802e1e4c1d58bff187e083c46588111a52128c05d8aec841f34a445b857125ea34f20cfc20f163208840cf420f8fbe083c61c8af5064b20cc2c58016841f083c11182211751088e00b861917fd083e1078c3f04431e4c00b420f802e186411088c911a2206c43c820f076a320a107c3ab0e5219fc1078c828443005c110861904e6320c1928121044616a42b88d3d01e20514047881c8447186445b8d28844318641d581530a6634f42b888b7079105760a4811904420574112822310a523661cb88d8924f265437694fa91cb26f42724123824644549b448e382aa458c1f288e2916b3b9c774841b1dc522761ae923a9133061c573484780da04d241ccae7030e2bfa3ffc62d019d12bea3584ae8fef0b5446f47f18722450a3c1c35d1375027e04f92148ef30cec14f94bf0cb24d8431381b68eab54248d341a383462f5a3a7cbf3034631da3a2c36f049a0c622f3c6a30bcd1cbe19690fd05411aae92283188d0f0e3ca55468181fe14043e5463f8c920bac5ec46218c9e0b0a2e0c64f0d361c6a0c9c1930656210c397444f889e10222dec17d223d15368c593190a9915ce0eb83a1051e0dfc34f8783107227aa2b7c29f05c515363b18808895f3ee410d44ad869617841a4444f929e0e421e5c1d7074a280a1c8c62f23de096a177c379128500c6a1083b48047048408d8b08802f008c00b8d0300621f9c6474031802e008c681805919ee283c3f08d07294633cc94593e50e5a308455981010972482a00bc023006215d468489f925260bbc01180310aea34244fc92931a0e0e3c02c8cf70a9e15342b78b2702360e4462d8899184216a400b83330f9e1dc455987550e8a2df413c892f126a2f440479131117a237a1c8c39b0ed6461a018c0230796163c3b88b7d071e447c33a87cf0e5a016467b839105de05b44199293191e3084679832d0202524445688b1108e1ffc01843918796163c1c787cf0e5a01640118cf7164e0e44647801729c220cc949882518421a0467943918046016467b839100460f2c02c85a7089e2724610444f80460f2c683805919ee2c9c08d858f0ee22df41c787cf0e5a164c58043cb804634243ef8c8f0b7a016467b816d07232acc1c08593164e046c1c88c21044e2f441e58bd487232acc4ac8c5b294a0a344ee8bd1127e205a177c16d002d0b16413881b13b905ee343874e80470164011817b0fce0eac2d389d3100620542c7838f251620cc3a6872d187234dc08088b524150a861968371076505ee0bd82c525264f94945872d233a19d42c787710ae601640068593130a15cc44a88a905424afc04788df01fa49e45c58099158d0b160bd919d0cea163c3b880230fca0eac02c85a71a8a0bbc1628391095e4c021c8c593075615cc2d588c7112a4afc3fb42c581324c02150cc252922342a107c32506e60e54511417b80460eac0bd84af0c2505ee01187df00b2351c0bd8b570b260eac2b985ab11962044107867f07564d3c309420f8ae61f7c6a385930b560cd44628863113a34a41078bff05420ea4392828b03ae30fc641829b0726048417981a104b2095c3598778841f1f7c6948d470ae6164c2d588cb10220eac472861282f71f7c2b989fd0c7d008e02c8023041e0e442c7838f2516274c40188330e9a1cb41628c11193e04040bd920a8723008c56b820f82da008c02c86210b1e0e3c945872d07220034107880319761d3441982c5895a0b12107c8b500b21884006928b0e5a539c2b985ab118a231c46590f1115220442e093e5294615cc1078ad92922113a2e0c05929ce207c9969193073a286454a85c10fdd0e46011862100b2539c2b9800d116a0e42340c8a929210e46945872d0b1e0e4440189f510660b1665282c5182d0e46945872d0b56231446390f111520e4440f93e513ea2c14a488b3a8723467494586030e5a1edc996925f23260e441ce80b10d024f944fa87410d560a240eb89868d572f8ca488baa8d03286433d8a948c430164a7386210d0215cc2d588cb102219e49a787568c431884340c4af0cf118862d3881512c6) (ReplayFast.packedGroup 6 0x3e5408c80b9035907be156800903e60254461825b06fa0e841df861f02ce1f44a3680bd0fde27944ea41ab86fa0ab400483a1077e187c0b3800b0b4e07bc0d5854483df268c21c81271dad06ae0f9858d055a00241d0837d077e1f44945814f0d2247fc3f782d50286237c200847508824d844f284e682cf002c24881671302268c60f8597024e15c42d588c5119643c44088a2907c6352c0d641678fa24a2c23787f6829f172c2e685e6825743b43624127850a09e463e8b8715d2264c07bc39b0941032e510865e80170ab4004800b01960c0c00b40cb801607bc1568009002e1fe441940a3990e1f7c670400b802e002c43d81ef0ea60ab400483a90b0a032c1138613078214cc25180f1021a24ac0f984dd011e049c13180a3063624d4088816b0ac2142c3d487b107ca11d423580f6824f002c0f782ad0012032c299853f089e03c4047892b10f6123c11386130782128c33f8753029e01ec18d8279126a3b5c76a812108de0fd4a088c52819707bc0b688328017005c15680090016033406581ef0752169c09381f302da177c24688f902ca03ec2b484e311de08ec2ab88328017005c0b3826303de0ab40048619070e16340958127001a164c0b682970cfe184c1e084a300160c6c0d5808f02ae03f40a3881b1192250c2d541ab8b264aa449a88110242232c2d585750ae231aa09cc46108ce1c42005d38703e6049c0958387075204e400584890c9e192438587050a9e0a8c4634139a70e07cc093812b0b1a0e1c1d487510e86066c161813902d6158c2b281ab04c20da445089df0c921cf41a7898287830f2464d41ab85860ea411c88f303560f7209cc2c3250a4f9c09c806b04c2501c32488a082cf005c1568009075207bc23485a70c32059c1c3812703e64e1c56b867f0c2609e41e084db0c8214849ab82a30aaf041c2a145218c320ea423486130a4201ec0308655098e23044ea4521824e169c29080da89b7066c30385570a850f062c683870ea21d0c16a878b0f5a0b0c9e9815682cf07bc30c82ad0012169c1c3812702ce174c2a14167875211a456b40f78e22136c16140a38b0a1d4c1d480a302d604342b083c081471d4c3eb83a90b0a0e1c078810d10d62e4c0b3850b014603dc2b3870708ed053e49585850ea60ea408681f310d616a41708cb30b76053a3ebc5bb0a060b820a7c14f0a15137626e848c89134e4c24487c9833e4e2a3d0c4d313190cee7dc833a8f171d443a187ad05861c62347c81d1521002e1c387b30016067c0cd939327320a8c161942b0f15174e083918f0e860a8c347455b8ab6454a095c29f07520e1c09587730ba51e5e3d582e08e93075c3214683807e516a2f9c42d0c7116a61c380cb019a177c498454f86d20d7c244d4bf27250cee02582e283df005c19d85a70d121e82051c0a303e60a2c98381690e0207ba083c4c711d205a42ab882c81ef0ea41c381f3276a21ac083848d128e03dc13043dd82d2231a0f7c14b13be07bca1588f8867705b440142ed8946348a118c5f30cc60f7434141278752049c0f9848d270e06020cfc5cf0b961e2a004c821001200a40cf833b0912187c131837d0b4e0a7c1cf8325002e143440989450a9e258c33c839d265a02dc3ab82ed105207543b38851139a08c22a7c81303e6163497a837d053e0d044ef937911720eec23e8521898e150a244c8210676067c014800901aa148408d85a7002e12242d4850d026e0d043eb854f152602dc2a184c71ede128c633454f81aa046c193878f1ed91486244850d002e16a43eb8325002e16a4111852114be1f245994489864a143409b874885db046c1ce82ed230e22242a7853f09121e5a3a4c9630cf202dc08d864d01ae03541918f710aea214a1e0c74905c101c68ef807086770024410837d0052067c4a5839d02364cb4413881b07820a7c19d861f12da005c1ea828f03e623424b6c879002e4ca4149861e87830024014819f1042252c1ce932d104e206c08d896d078227b24b6c0090a1a29c24a5c0170d0a53d440f482382422c443f08c7c90270a7c1a093c7073e0df408993c9030622e23ebc75306820df4078810d254e0b841b182a3077e130c9bb85cb0f161eca2d4c28f13220d941e84009801a0024411426b9296349a133cd3d0fae34ea004c8210052099c014819f00b253d44b681af00b253d4004826b0b5214cc8a089a9102525b602c94f512da28aca7a89610b2e2afc18b90f1118a16ac24d8539155925b602c94f504d6250e2ba85711a7909ae2cb8e6f21e22314a7a8489116e252c69385391999099e004894307aa19e429987570c9a09ac251826717a9250e02c861912861fbc05b8269073a165c737882910a2475c4b685a9125d25b62cb8e6f21e223145ea88b724cd231e79f80ce904700a40cf88c7104524f638b8719125b19240b448c780122bac52f826900b2186446389531665231e2998222904720840cf8823103d21360b490ec9047067c02c94f50d091f2613489528a432944571826f12a509960ea826523d112862b8896c891312d45ea40c1818202dc55e435581822a5a133c5750ae234d2111c5750ae22ce20dbc4d7023615c42cb8149094216ac49688c5118e0d54878889f0fda122492f40299756099c410819f04462bec411802917d6046c2ba80170b2e0d041be8a7b036e0a7ca5287f504c6)))) (q (q (ReplayFast.packedGroup 6 0x1d5c3948113015a046c07e8b9110920e7459740cd80b219e44f2838100b219e413c85970146033419f89e3285a02e432640cd855a016400b858d03c6155c0c3832f0cf23ac44d2805d04661932051c059019a01641ea80172652273c3f782790706162c3e7872d01461f843fe808f11be03f415e885d1022352c69340a380b20f5400b9329139e061c3f78279065e0ab434380a3043e057c369890f05da024a0afceb104ea01ec21f807300c24a1c487842d0826260c8098fdb205a128c08c870e8147016454a80a3019b05b440f40a380b20f541c187ef002e4ca44e7826903aa0ddc3e8867512e6209442181ec80b3088402c83c1014601640d68613094616542304059819a057c14680a3070205b489894a5035e059c247872900b2163429c82ad0702155c0b6807b03de15c42ba834f07ca09e436941ef9426089c2308d0b094622dc46588c91022206c4ab80fd02ae023c07292a901722b920b3c15f04d6005c0af828d02da03341c094a522620c6c0f780a3035e463c33a82670ae215d4111816718d5099e0ca89dd103623242c983230b56342c8d6868f02ce2cc20f7c0a302be01ec286813703de06be5638a5f0f362a4a066c0a304ce15c44b0810112ae206c46484e2814706bc2d38235002e14fc0518613096a057c427867f055a01ec1978279030e05d41e08fe11d5e0334299848e819b14341fa8eb101263ad43d483430e0e102c8f79145019a44320d7c15f035e09ae4278016835f0b14247853302be0b1424781af051a16241c083a1077e05b4342826b017245041c082ad0aae061c13c8f7510761b4a162c15f051a05b41c082c5294a1544286813707420efc18d853f00f607be0ca850d089e07bc66683c91d3615d413c8b82879322ac1e441ef864615d40f783f519c107be76a8ea1024207ba191c4a30b260c8c2d5849516290b162a8816d0d0a09ac08d82c5289515460af828d02da0e044b08a5f294a046c54989dd284228a2271c8b704d5057e2a8856102be31a43f2415f8ac226140af84e304e60e542a885a70aca08d2271c561130a15440af83c1198215d450f8952863b0c7427145618aa2158411087e48ac315442b082210cfd15862b0856304420e540af82690aa21596150887510ee20444578565035a15c445b83c08acb14fc05184b501d202ec1e04563844215440af8269198215d464d895302bd15862a885a7044208d22a8c0170ac615445ae816d0ac61544a7a82ad070216342ab8a1102be09e40c3832f0aca09e42b0456387020ab414786a102260f444d5888f00920da41b283bf1ece1c4c4da8a3c8aa305b415683810b1a155ca7a815f0aa2123c2b1858515d6165c49784a3170916160af8269030e0cbc2b2c5650da614e403d45659d62500c3c78f768ac753d43428597126e09aa2a8c15f055a0e042c685570ac61544575456382be14341348561830e1584369807b2806131c0014561830e0cbc758890f2806000a2abd1db208a055a2a8c11b058a19ca1e4c593096a16aa0afc15f002d0c5e4ac8ade82bf1e4c309816d14f6297c18b90f1118a0e744b083c902be154429c848e8aa3258451c811b0aa2040429f8ac68aa30cbc42443c9947216ac2ba8ae082bf0f2455640c1818229e2073c0e7206e057a2a7c0bb1f39151602f81348a4302ec9df450b8516444a195c37106564d0a1aaca6b06aa2952279c37106561da2271c371219d13766048a2916090af61bb8187065e0af226dcc390fb630fa259c35d29d112be65f876b189d128640a8c1682470e6c091449b9f7a12ba1bec37d0ef112362c38680885f0e2c217426587320992244c007135911be2bc8af088d7200ca2441d980522e92052c0a503b111a61b4869284bf0e9412f44618ae2278222fc5710aa101de3dc80768873061c61543e5830e30a218fc377030e0c7ca3b43e3a3e6024a1eec25d035222821e4c49b157d050e2c7919d0d16050a1a7c5750ae22e221a0d12327250c960329438860742dc28a90c6844f165c4a0408d811a07744ce4127a5c61c42005cc071e1900260058127055a002400b867705121d22093c127002d06de99888de8017002c99341ad994a1f7c69e4127824e002c15680090b4e06b41138174835b002c2d38175035a049c34482ad00120a3430f81b683df2a4413c8b68836f0c0c4f641ad824e1a24005868483570e940d38a30825306a451841278016169c0ba81ad0aea049c0d58129001a002c4b18679064619320d6c1ab1ab2049c0d581290682002c2d381b7021a4bd429f8137035a01ec3d041b7824e06ac094800d0016258c69e81b70c9904a615680090016258c29981290cf222241818c7d0fb607ba181c119129a28a20f7c4b901ee320a0d6c4b909662aaa0d5c325024f005c09383d482cf00c451441278016169c0ba85a710f6151409383bd055a00241d083890fa21a442c5814302ce06a43bf916082cf002c40f81270fde117c05c89e50b2e098c997839b1431049e00582ad0012169c093898109e60df41d083bf0c3e0c6c0b3811921f228a2093c1270b4e21ec2a5416787c61f843ed8c7e824f002c15680090b4e05d41be83a1077e187c18d812710f614c407889a31412123c0478439104609e449a41278b4e002c0ba81ab03e60ab400488c30016187ca00837d07420efc0b381ef1302268c21c81271fda) (q (ReplayFast.packedGroup 6 0x450c20480a5001e060235ac6b518cd23062578cac91731f8c66f48b7a1561bc487248afa8d6293a455d26327ad00768c8801c91330cb40808554911312d4146883290f3001425c48778b963522436cea71dd604f474a43c987920a4a095d137025521ae08d8121161d2176264871a90a3019c068483986d6001c16d483382ce12e23f4c3bd02da05cc25c80d502e61a1c0b6883310721fa44b381d8907309bc7578e7d016e0d52419c1730dab09d4002858f0702059c04887cf29ea04ec5a288df0a0a043a2b9c0050b1e05b42a681ef0ae60cbc36a82751186024434383d5030e20cc05c814090673ddc1de8f748ae70a14137827909d212d42b983d48dab07bc197858f01221b52416c27501291b560f7868707aa061c36a47f59386256a2d5c32105361ce482f4575a39a16ac24c85748d731fd42a845938b4e0c842b241ed8b260cdc19981ec8b271ae41968679000a164c19b87e08eff17fc302871a8bb3176436f86e50dee439a21bc35d2695068e8788f390c31010621b804107dd04a61d2877f0251002600481a28e9f00243a7482380122262400c00910011e76004879c904300244ae481f801231b240ec009291d205600494649027002448c48038012507a3fec00926d91fe600489328fef002489947ef80122a3a3f5c00914e91fa60048b5a8fcf002457944bd801212f23f2c00919f91f860048a9a8fbf002467247db801233ea3ebc0090fd11e8600487ea8f3700245da478b8012300a3bcc00918b11dde0048c508ee300246244769801231ca3aec00918ed1d5e0048cce8ea700245604751801233ba3a4c00919391cf60048d308e670024591472980122c32389c00915fd1c3e0048a588da7002464646c58012321235cc00919611a4e0048b608d1f002460e468580122a0a340c009184d19fe0048c0e8cf300246194677801230d2339c00914c919360048b668c830024573461980122dfa309c00916f5179e0048b6e8983002426044bb801212ea2e9c0091a3516ae0048d168b53002450045a78012317a2cbc009192516560048ab68b270024568458b80122f322c3c00917ad16160048bba8aeb002467c457180122caa2b2c0091845158e0048d188ac300245a44551801232d22a6c009169513a60048d4c89c7002467f44dd8012354a26dc0091aa112e60048ad4896b00245f944a380da017c2204265888214ec7dc423384ca089e11982268943337c3ec8ce0892b1a6c051446b8586228412e42078bf6081a230c7b90f76033a22fc335064e2a2a21cc27104da2a72205c5810d710f96300865881930d6c06443db84c627c40f381e91e650f560048b9687930f2457e873316050f2639a8c148447088c4f48cb68783131c225437780123d1c5b74355801220e21a7c00929350cc60048b6f04f22a6a191c00919ad0bb677380df1cfd0b163b08212856f1bf45ec429393662d4a144c75d0d3627aa13fc58f01230024048426b841e30fa134c1870441099e3bb899684cb356c65f87dd1aad08ce3ec87d51975089e66087e31ab1088e143827d173108868ca886d108106be2c7928b233a4adc04281ae81231dc4048419384fa064a107c7d9187907be0048c36800b002400241ed80122a6c0028c0e83ab1f6469d41af8e4205f20d6c7dd16a1057e004815e81db00240764167801202420afc18716cd05060048d1c827f075c1c282b7178e084a07bd2fb06290306056898b0d5210c204bc50b012e4c640d381a9002227fc5a783da8147075c1d287fb0586025e14581d7074a1fec28581a915ee0bac10a401594ba005457c4059827e0302014ca8106a9005e0eb82890a99005605d80b7166100262d38059002a002456b846b27ca24fc60b40098442005402c80090941005600480a302ce26140b381ad2946025c2cb805900524a2c8ce874b02be12e46158b6501ee15c400b8c09002a1a442d5833f030606a446588c9062a204440d8111255211740a0415f82be016461c4029812e016401489731052214405b81ad02ce057c14994a7035e2d8c1328c04835f165c25c892e835b057c02c8a1682cf057c02c84da82bf21e4004815f014705b4051415f80b2005c4e8815902be2d943fa872909ba046c413881b041e05020afc159012e01644e8815f00520a3459b84dd1052204413c8c25094602e4074415f8b2e005c04b826907021634497815f091e025c02c89d10a72284a0afc11b12e6209c40d81668147016458240979512016604b805901462bbc19840a380b2169c04b846b15ae028c3f38aa309720e3c945874d0e5a06bc65240cd865a257a051c0a300b2025c56b80170b16169c235946103c60ab414b8199071e4bec4cf40a3812e01642744097819a025c00b932902da2bac04b80cd0146005c9948a6929462e2c02c85971326118204bc0a3019a05b40d6928b0e5a528c04b84b902be2cec0d7c32f0202117c0a3415f812e06b425c859708c206b404b827f055a03340f186870146528c21c815f0ffa1b4c04793eb11bd025e05180cd02da0ddc945872d294601640d78b35030e0cbc0808096835f0334945872d014601640af833f18fa28a47a0831e82bf0cbc0c381ad055a03340f1868700b2267c149821f02bd06b605180cd29462b1c080928b0e5a0af4197944682cf239c76f8140819b01645578059065e19e400b8597019a) (ReplayFast.packedGroup 6 0xc8a1a7c32302de464458e8c1b11320d3a0dbc323036e0d3e0b98c86836f06dc25042d782de2c720dbccdf19a60c8c0b78b1d072e0cdca7090f110de2ab499b8b7721d6060e2138cdc82ff0e5c1ba87bd091e4cb4878886f0cde2ab20bec4090bae17540bdd1450032006c536409d82f61ef4368809d00ea46440b9834282f71ef4368809d00ea16c404e87bd0da201d42a090eb232217a43db817b0f260e3c94586870f561c64148817f264605f20bfc2910d0e0e3c3db88df29a63f5c0bed14b0ab905ee3de86d1013a05cc03a40f7864e3002066c89d01ed02768ce869d0d3e17a434b868b030602740bd817f0c9205f446f94d3036e4a2c0b980cd0a6e1ebc2d8813505ad05f60bd919d0d3e1a5c345809d02fe19240db8173019a060c2f4817d0a6e16c48e882d78e320c540c9c1a9052105f604e853d02f6467434b868b02fe094c34f81b725161d041c780cd030617a43db80d102fa06a429b873123a223120bec17b233a1a7c345809d02fe19240db853d04a616041c789a50d0e05cc3db81e114c20a44063940c819b05bc04ec0cd02da4674066833f0d2e1a2c0c194a70e161ecc3a0817d0f8e05ec34f870d076e528c1c1869d0bd202740db89a5032614e416b863711a20c8a16bc9890c71064e5a68542819b12e48ce869d02f60e3c34f81b70b1e2694945872d25261a5c34581830cea0b5c06681930d260cb43d78ef08327467434f817b0cea1a74949928b0e5a0b5c1a784e304fa02640c9835306a207c40f7873d108a0cb4080885b293d0b5e33f85e70e921b4c04c8681108a0b5a340c10110b60af2066d19d0d3a05ec945872d25261a7c17387bd0f1a1b441a780cc832709f404c81930d02259c4388673076503360f787d707aa138c39e891f04fa04042bb88ff019a1dbc45894908bd31a142f4919c8ce70cd4197867e8bd34a4c3de86d10bd201d434f869d02f619cc36285090b1e0e3c0db817f0c5e269422046c58f7a1b442f480750e02529c34b868b0306150c2c7838f02fe05d497d8631025e0c52342c64902fd17a62f486fd0f564ad22f4c5e9251518f67d68fb11f663ebc3fc8f648bd318f42f4870124b243ac14845e98ce61d043a587af21d646445e785e912f519ce37f919c8c7b1d2c49c4427884e1f746704427884e0a1c1d588b92322306c1b8832d11b214dc0a945f39eda3fdc7fd87f91ff117663ee8c388b6f14bc1f5454b8dbe176437986ed2149109e368816687870d5405c8565030e1862195c06925590a4e0ea829302de2002107c1d507860a4a0eac42714820754107873914820e5c2a590f110de0caa2a5d35f1a4907560ea8d38841f083c2138a40841f083c61d442782e620021e1c17110010f0661c87371aaa1ce4699437b80ea1ef411a427f86ea0dec2f3415f82be1e2a13bc8690fce02ec2b840ed8b820b0c561407589d21fd426e8075260209dc3f093e5251631a41a7872d01d909de3f08c6904ee19ca076c7e10fde0e4c98093e525261a141e1875280eb13743fa807501da154413f88150eba0a8443a881110e22164945872d0c7a03f446f808f01c509fe00281ee81db13743fa827f066101d626e84e918d213743fa85b709d225ac9458175000a247414c80ed02fe1e4c94981b70686204c28480050d0e1cb413183c10ece01d429c8427088249b4a03442784ea02542f94075800a109c03a88b4884f1d5c362879d0eee20541a783c385361cba1e0c7a3218e03747ad8ef104ea02542f9949481db13a4002868712d607b41a283c101da1e1481a90cb1de209d404a81bd20f10f06274928b0f6e168c1e088df084e152c1e184fe884f237c2d180050a6206ba1e0d28b000a052c2d1834503da25ac2c780b10f6e1d343b385051f0a094c927882d084e012c53794510a4a14741e08440884f1edc46391cb021e14b44f38421084e1a740aa482d84ea10b446389788117022c1b7474d8a0a0ba4a2b8f5b01ba3bc4a4690c68b0b165c05d85848e5f040439745b78662204c00286870686407c768882d00f610fc2db433185020cc20dbc38f0e9a1e4c17481b68c8305b4320496d82da1c4a4b4c09902da1cca3fac7f502da15324b3c895013215dc8c485648feb1fd43ae4869816e02e42c341d18736052443481d303a122de145912e8daf22dc36c86d72145239e08d81211615008e473802318ad0f362e783cc8e6f1cd439b8d3491af118446b4961865e25824b1c32f0e250f6e1ed93ca92c30ce433c495f940a0aa409a46ab874a1aaa4abc10112ad25769208ed092b71edc11949598f6e254e56d8aa30fba2b82352c6a515bd25362508c8684e70a1c1398bf88d4b2b6c3f18aa280ef1f3c88f80770d490e562a883950969252e1c594828107020c01548038f6a13723f5c8030fc209b43f548e18d4623822d5c1010b55251e78b86ed1e19251619a8339196d24ce4998ece92873a1473d81bd1cf125069948232927f19b423e4937a342149a499c1bd1d7924c621691d490ab28c442a456f870a15ba495c2e3053e0d2248cceb503923c0a48bc4330cbd23464688a151552245a47cc11b195923ce19a8339064e312a477d0b3218211547ab48e78046046459047d385b628bc1a446098c121f4a468ca151dee105478148cb8b965302464c3931c39231e26c84e1021d23161d2899a85cb16044b4418185ca))) (q (ReplayFast.packedGroup 6 0xd061e683408eef1dac6ab476f8dc21bcc37690e68ed3127c56d45579a8e26e465644598a7a15048ad44538efe443a1efc45508b23c3a147c4531cd50a3678684571ce106de4998f1881c7038c0b984b8834704dc00f91d1105505fe2dd92a3261a218209dc0031d61038e0b980b78eba222409d828f04c605b42c6838102fe055c04781b7104602dc0c380e30346202a0dbc28f0eba05b409d858d07020ef41568557051a0cbc758940307bd05fe14783810eba0ab409d858d0aae05b4444828d036e4fac0bf41b781fa0a3c1c0875d055a04ec2c6855702da22243b4853f12c20ef40db876f073a14c47e2800c8edf0d5475841b78ed20ef43ae82ad027614fc4b0828f070216342ab816d051a500c0db835507bf09dc7bb41b782da490c3b483bd0eba0ab409d853f12c2131c44480b7036e1c2c0a583de8ed301ec14783810eba0ab409d858d0aae05b4444828d02ff0ef41978eb1104602dc0bf475d90f207ba09dc173027621e419781ee827705cc43c828f02da1dbc1aa828d0eba0e0444483bd0ed21ddc06a80b71e4e04ec73f4777851e026430c476f851a0a3c3ae816d070205cc44483bd0ed218640b98889051e05b443c83bd0ede02dc3ae828d01321ddc8ed81970902415472f47778eba02640b98889051e05b443c83bd0ede02dc146877701aa3c923bbd1c7027639e23b7c64112d2258ca548f3302763ac23b4c879017603544d7864112c60d543cf8f77295615823aec17309c51d5e39493f90fcd1d4e03d834e8e9b103c1a7472f8d821cba3a5c62f29b91d26280834e8e8b0dcc46c42cb859606d238fc79308ed198e38f87fe875b0d94a2080c8871b0e344ec83ac82c3198c0b044398dc610e45354647a0f642540dc903a8827104c32344bd882612f225dc41323790fee20983fa883b104c25d4031883a00c2255c4ab0061127e24f8030893b12740184493892600c225bc4b70061106e20d8030883310640184417882e00c220ac415006119163228030800310640004441853e1102076c28b01d913ce7de88ae887309bc21c426d84da13ca3a0c7b70469081e37e820687cb18ac1f2439986c220e2020c5ff00810b96172887882bb0e640ae4737874a1d12234c36308d1179623085e48e5f118446d472d9a0e1f6468440599a4e1f64694401580b20052374d08b211e1ba48464715a23e24ec3e5470f82a648b424746c5869e14d429783e88d3f019493b46718c024e4232bc1d706fe0e841b744438ce215b2176c7150a962b6a16cc2ed1da106be06f8e76813f0d3c80a8718810b160456685ad071e4a2c3d58085013e10ac3148657028606bc215862929ee0ba48a1409f810a142494587ab233a05bc0b98581159a16c43db84430a6a10fc34f809e818b065474e409f82a6104c8d38659018a027c9b092b703c60b6415686a50d8a0a54273870f0dc70a04371470f9da63b747608eaf1daa292424191a31ef91b1636290f7069204dc383cee51de2145474e469fa33a1a7c385864b028641041a587651da253545ba8c17133e2a8a221c0850a124a2c3d5919d02e616c4018865f00f61a7c38584430a0b1414377c27905022dd2282d4d515450216945919d071e16b43db850509fe0214a7b445b80621d941a5807b08b50aee16382bb14b51b8e142826f17791b7e7c2844a8d8b23cc87b87648d2f1b8c5fe468b8c6e18ac1a7468588b600c2340c7e311f22c6a254c4a9006119e622b916e8c13440c30483ec8cdf535c01843f587ea00c22f4c1c71e65000625d88211146000498d45c7897205b442783308b2b1dfc1f844ef862e2b3a0f3c69903ce05a2275c8e922550dee0b7837a88531e14778828111810dee368837a83d30ea44668cb283cf1184a4b41e58852079479b81e71eb907960f281e92091137e3b483210cf112867ad80e1218d11de5708adf0fb22a8a1bdc16d06f511b6368837a88b73b9c9528ee288a3037c0708f2688873b5476b84151da5110619e94ec884f01b495643d391de3d442298f5283db21e43438793013a07b425c84e307aa02641a58f33076f061c0f743ab8f264a2c2808508870715b4044816a869f1104468803086470f4c01842bda88e0af216bc07b1d6108ae1c384de836f06dc030805d001e3e7437984e9051e065c23641b780c6017c030805d001e42e47cf907705ae098c0db8175111208bc11590c9069e1b441478707217e01ec1918485082602dc3fb434f82ce1654377870e8647065c1aa903085af01747cf908d121e42fc06f84850b2906de7fd800502ea1c3c2e381190fdd060e27c8ab882ff035473f40318706321c16b8ce100620c8c0bf8cc90a5e33442bb81b703062ab404c919d0cea22ac666417f85ae33840bf879319b905fe0c182d719c20c8c45c919102fe306a16bc7bd094200c429b8322836f0b5c1914183836e2c745568183064600c41d58b7721d614dc4a642df8d4221720dbc16f064505fe0b78b1d155a116c666403186460b5c0db8031252633841c1817f190d00c6669832319a20e0c64380311836226416b403199a606dc668834f19c20e0c64383750af2219426b83230b060e1c018829f067a05bc58e87dd0292166ca708cdd104a22a448987ed08860edc07e84eb05be3dec39687c509de19d42288cc9099211da1dbc3350aa900c619182d718aa00c4a70438382e6) (q (ReplayFast.packedGroup 6 0x98c12888c3099239a2128c1d7102600440078763076208741c5821282ff05fc16e842904a249042a0825484a305fc1bd82dd00ba05fc2a0842902a623cc12844298a6a05fa16ec17f0a6a05fc16e837b8a820d2216ec17f038215040a988f305b909463c282511f4a037c86342dd8f0a0944863425591e60d240a987850942094614084ae838305fc0e0825104aa0dec2ba853f08d909560bf853b03830704128c2630922094473441c18382094612a817e83830704248825102fe0dec2a0853502a60b7403280691d3a3b9428a87851de10b7616e837b815a0cc216ec49104a205fc2a082dd128211520e0c17f03820956409854111e507060bf825501c210fc0e084511eaa017410e85e8838310fc06f883500763e7c04a81c11f1109560bf825508663ee477481c71d610956248826304aa0d3c9298b5884ab098c2488e6904a205fc96482550fd60cc443c81750752075c9f881512226085437e857484ab10ac77280810a8214d42d685af02a6233474e85151de2189c9b38787089617920bfc26300f605fc12a837b04a210a42278e691dce3ef4771841b082a3ba435d8ee4889f0a0403d825506f60944227834302de10a41c389a109fa3bd446684ab1d3e310c08c8b1689fb01ec12a837b04a2113c0b78429158a13f44668ea302322c5c1918b3a89fb12ac24f8c88885310a4227c44f099321e41a1444f86f609540bf843780f63b9c255849f0fbd10a603d837b04a209540bf82630a7a0d247348ee7096e12ac681852f08523b8c04f882f082a3b92214c77f29b10dee2d884cd04ab05fc03d826304aa1fac19881d702ea171c269837a84ab05fc03d826304aa115437181d70b620dea1d8ce69027e0d0a1bdc6430761095603d82630992094412a901506f614dc4db437b80f61324128825500d2098c0bf83491cd20b76040837b01a1095603d84c90afe05fc13184fd0d321a7412a8349085239a42cf80ff08ce4c340f385d70a5e1d6c0a5877705c210da12ac26300f6095453084c904a20b74227807b04a2175c9b882630f620d3c2dd89f689fb132413184fd06921ec438d44fd80f61324128817f04c639a4040844f08520dec2cf80a90a5e2174a5e8ab901a21a7c31386610cb9113e03d817f02de14dc09b8153050201f474e425584c605fc03d84c904aa0d0c1d8c0ad1cd10956264826305be543c31282550cba0d244e2425584c61324a8782df0c4a01ec12885c10502095429b815300f61324128817f119e0aac090826f17590aae3d88e9c84ab0954397417f8ffe0ec4479881300f6098c29b8153089e1324128894f02fe0b7c0df832725920aac763417f80f6204c3ff844f0992094447987f70636098c53084fd05ba0a8c2d6817e85bb24f431087f482ff13240bf8567088e0b74324864f0f4a1d0e39580ce85bb15ac2b384c9013e11c442e417f8afe05fc16e44fd8f561d0c3fa42dd85c20b740a5836109f9113e37188f3102614dc0a983b100f6098c3f6844f093e0fd42d88f008fff23cc409853702a61fdc18d853d29860ec403d81bf064e2b14762925305563bca3fbc28101ef0cbc07b47f5813e1c643bf82c28fdf0ea42d093b284a309443fa82630fde1c6c13180df1e1a036c986920e8fdf098c3fa87ef013a094406f80db0f621eac16c8f1307621fdc3df8f0f261a0f5a3fbc3271899094613187ef05023a0c3fa826304a20b640e58e850caa127c165c327188909463fa826304a21ec438c425185021fd413187f7263e3a1492990e9038e0d3c1268251059639e23fbc09d1d06195437e87ad093e3fa464c47f584c6115437181d703d21fd43f787f7035e14dc09b47f78dc6115413187ef03ae07a43fa853702a60a0403e41e984c60ea40f4816b27de16843fac8790fe906be0d78ea28feb204c1a182d88fdf0d2447982d88fdb0a1464a47e189b607bc39a84dc8fbb3bfc20a8f0a8eef3bf478484151e2517de2fb87188c2f40941a745f78e360b7c812946b069d17c6482834e886f0a04520403f807600fc21b45b98e4e1e02077c0ef19210f061e08287148114363bb8c7c88ab0a04142827916e10fee140855087e7011c1a740ef8646322201bc16f10f100ce2dc803308763aba019ceaf0fba409c2dc842d2046185c0198535000610d481080370a82024c41a8f3108aa449c43e86cb01de00bc808805b00ba01cc9478763043e05c491781a4806f16e4019853501261f748138eaf086a10b4001902120461ab441a802f1e622434814845500bd00ce2dc8033204610b475740338fc2408404987dd07e60d3c01b8003006620d479840338fba409c22a8033005e03be486902900bf120c00040338fba409c893887d0d9600cc30b90110d5a016c02f85f70f1a4a3c43c821f29620d1a02fc7dd2022409c2f88fdf097100de2dc85390a6214343f087dd07e60d3c81386172042024c1fd8f7500aa149c906888b11223cc494e803b012a40440bc84b900e62d14002805f021e25847ec8fb7203e00dc07783470fe60b9c05981a487f716e428687dd204e185c41a8f31224e483443e805b234240441fd802f090640a23f0c5b9086a3aba2dcceaf0fba409c48780930836106481085b920451f768f08eae892f126424b8ada897b46d425e47cb801e0fba3e3c30124651e8e3f18c8e8f3f2df43cec4e30fc6340c3ec90eb1a11) (ReplayFast.packedGroup 6 0x12643ec80090b52161c17a82f3039a073c7c48615023a04540c4818b082602cc09641ed8ce60d0c12581231dce4d8c4cc84b4834310dc25c415f82da05bc0af86d30ce612e40e0834306ee00fc091868f063a21c442c86d100ea0684309831f0e7214c43a841a182be00fc0b681e302b9057e0b7816d0ce612e40e0834306ee048c36880750512092c25c81c10ce6422c145827f044223240d088748247092c368807509721de42d3849921163b9c0f681230516226c326815f109621020f6c5a709721e6c947854e807f05bc25c83770da201d43de816d06860704339800d049600fc0f687fd03a221d440883b50ef2169c9a2879a876b092c25c812105423b9c9428ff883db1dc42c282f702423e740b28ff8807f092c368807502da12e40e0867303da00fc145822083db1b4403a87bd102a07444388873112a206c1da81238da201d43bc85a7024612640f6437782de20ca07bc33501ed08862f383770b2e088436945718ae23c3a320c34b0eca3b42310c033076f0edc1ea461989de424a2f4cab1154510e621c828315b5057629a853902b917662bf92988ba720dc25d45c7896e12ac68145c19e1e3c4c78887bf10a516be5a187d91501164e56d859315b90f061e08a368b271f8c55045758ed234822b8cf05082a3be22b0c71906560d3a286c92b069513f6a2e8a3089973a4c20c8e8e89933b9c771841b1dd1131e19b874486e30dc446c44bfa2ea49b418843758f621e5a196c37511b20cb42ec41ad835a2d5a257cb550fc62c6a253d061204a40fc88644a188363c4a240c41b1e1d022e045856c88df26fc170943b0cb911b695b91ea88d3024c01c8ef488a314346a143d391de19e41e9428d851a3c5a227c5630fb2174a222d0bf215e105c85b44318666137a214ca45097e35a21d8c1d7074a43dc47d437b8b924b2a1acc42d0856501a1aac35b24790c8624184851f410bde36984990b2d0a86271828989320502125c017099907b6145908a82bb1b4c3cf87da8163159424c868e802f07b426384cb10f212e405880e3002e12440b6838104960d6415083a10176075c0ae8c8b0d661bfc1448431107a44c40478b8d089e50442b042a1816205b426584b9092215340a089c10969092e058816d099621e40f68961098e038c00b84b90922092c13b80d51f1e1fa425a82f70ba615844d787e48497124426584c70972005c058887902da07b407183a10542092c107803307860bde3de80e9101a1f8427184a707a9092e25c88790495097e0c3803284970e040b6913109ba1edc36a86872516467401987090c060f0c12f8e7d04965032150c38128dd07b62658879097202c4071801709221b440b68b3700ea07b405d8269841e00cc1e1835502be03a41cd81192869083e8f9904d090250420f6c4b904ee035421d8e7c817705b40ae86ff08d102c626580170aa212e424888790ce602ec10781ed03ae31a40ba83a90e4a0d0c40a81d110ea20440748ed101624fba0f6c20f099621e42638673002e09a404e834b03da4cc44ae42698996131c25c801710f20762107c4cb10f2131c00b80bb0516247425c81d987aa137427181ef04d205020d0c4b9102203ac1ea809909c502ee2658879098e19cc00b8551017624741ca814103a2068427141d185420ecc1ba8676834312e443a8811268a12d205dc4cb0282132c43c84b90ce6005c2a8849108763b441a5809d072a02ec05880e9102221d426e8375076502ee25c8e7d017612d201fc3a9097219fc1978e051da206841c5872503ae4fbc1b7803f1185068633f85e70902267a091c5a70ef246543264017802e132c2144017802e0ec426584b908a2098c3928097874a0e2c0eb8096802f132c43c86d100ea0ec425c84c709220dec00b81230b4e1de422281a10f360574823864c8343132c13784b882470dec0b684cb10f21b4403a83b10972131c09185650d1e1c4c5ca8825112a4654349815d030b09bc0ec415d82da1282091c4cb07621b4403a837b02da005c09184b906420a6c1bc887908da04645ca839b104a209c42c886728ee06e41794123898e132c190829b0da201d41bc801706f605b443c87b504c61f7c2b8815d0b0e15ec1d081d110ae2444a3b948b236e061433a861905ee085a00bc37b02da132c43c86d100ea0ec425c81a1024615c40ae85870742005c13c8618834305b426583b1097209bc13c879b09421932091c12309961d72091c37b02da132c36880750f7a0ec4107848f09720c8414d887908da02e409181a104f20f540d9874e88db12e4236846f09430e8400b420f89961b4403a873506f61ef429c820e88df09e4320420f899621e425c8531041d05763da85a70aca164c14d837902b90ec626584b907621142236c26f0fcd114613784b487630ec41bd86ff0d66132c25c84c704c6124443c8451166e09e41ea846988620bde1c0888f03ae029c32b8215033a11a42e782f688a3098c2148431111e023c2a688790742098c1c083bf0972113e1a3867b0162270c072814109c651cc405442989720fee13c83d4876305b41bdc4cb07f612e2198cee101be3c5216ec3a503ae509a12ac95727ee11ba128c3f5093e3c020f4ccd5014505fe0bf85b107f507060b783fa82ff05fc3f5833103ae07040f48174838305fc2648251106a07044668bd284a305fc40983310fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x441a072c0c903ae0e941c587fb029603941194123899e1322072c50b05861a6c5bc40c982e6001205dc61d0906016c0c24027804e00cc05d8ed0804f009c36340bb83763b0205bc6ad046e2d6204fc8a50981025e98693770e3500262dd940c800b12e404b800907aa048c0028833016e0edc13c815e812f13740c3812280eb43649a0871a801300240588833024602dc03a809704ee001425a826f1cfa027c03d811312ee4faa04fc0751066048c05b80090162062c04b8277096a09bc1508f94812f0e7c1bf809703ae19ec36187fb0f2901d6091800901620e7c1bf8005106602dc51380d50ec6065c04b81d710121b0c3fd88c3238a0bac1618069284a0854306834e8013048c0028075068e00240d78aa51066048c05b84b501aa09dc1378f8e80eb055c29c8157106602ec3508675024605b405b807b019214cc279807501ca027c1a780db24a64c344fb407590661b4403a800502461ca44b6873316760de42bd85aa8193176c1bf864905d61ec41df83630f56281205dc157024605b4419837f000a02dc0c4807b019202ec324864f0f4e1eb45ec836903b6282a05dc123000a20cc05b871b029202ec091816d0e5220cc05b81b1282e1f9a064c12300f60dfc0028833016e44c41df9059036203249f8875701ca1c6a0abc12302da20cc3688075000a02dc40f813702ae062403d8ea70f7e150c754933b0f5e19f20c4c0170b89055e091816d0a9a20cc091816d103e04dc0e68017000a02dc0c4823706fe074400186550d4219d400681572482052c031863d103a4cb4412891303de20cc368807506f20ad43e2857b09c5055e006859b1066048c05b816d103e04dc0e681890cea1b4403a837f000a0eb41df831b103a212407e81570b1207020e8ca87106a084a0c4c0170caa3a6c0c48ea30ac2038429f93651cc1073641986a10d36048c1bf8005016e01ec2a1933b267a0fb474b8e9f039a03940c4809f1d4620bc0e7c4151d4107364198123016e3a6c0b6800512c6071c1558ea4838307bc8d6873c835f10c426f83290f1506860349148832f092c268418b82da20cc072854c831306bc74d418782e615ca0c2c4bd097502060448081224906067f686f31fdd05ee25485c715b505d63968c8e82cf1154534827b15b5050651b81d5079104762d8834e81cb092c25c80e30922052459b875d023a203440c814109b602e419980e502f6051a08ec24b29ea13741bc811d06d20db40b3839d02ea195c25a411d86f2038c125801709220f4408e817590b2038c0a48b3710f2092ca7a835109b61f8419983b70571059e07180170922059c08ec879138612e403d83fb02b24cbc08e83c30065059e1b689c309720564248865704ee249425a414990f2092ca7a8803138612e4071814902b212443688075103a05d4412816707a2074c0eb8277265e0614177826f0f35059e0b383d482f7023c07e8381270905d69af91930b4d059e25c827909721b4403a887901c60564248826882bf083c019415d8b5e0b1a09dc5810b7904b60eb8a0d04ad048e0588174822b147c1a7410186760fc2059c57d0a76140c27c85012941022e0458442816305bc004c879001100fe7a4908b01ba3e3a01bcd7d12522912004c377016205b40b780090f2608d401b8539001a00fc0f740b182da00240b783770f2600dc29f8234806f05bc0b68009016219cc08980fd097200dc25b849f09d2165c2b2884f0b0e0404136403782de05b400480b10ce612e403d803703823b9c1a5834310660e9c08980ad097216340b68793109e1a842ac86b9072a4a640aa81d1009621d40928811271d02c6004816f097200dc92d80b10126127c0a040b182de0eda01bc16f02da12e401b807b038202c433980b31da20d0c1d381150c4204762dd90410332065c4c7866e822b00244d581131ece2e0435f866f0b960602059c16f02da12e40e0800901621e4c33980b3072a0a4408980fd0aa20744080c8731036051a059c0090162213c0b7816d0f2619cc11a83d509ba07bc1db80b30e7a040439c82bc816702c4386816f02da002401b807b0ce63f8416b8ebb0f5e3afa058c16f09a600de0b780171065002601b8008812305ec2eb8408801305bc2718009012251140b7816d09720704058928f118609d40b3872503b102c60b7883302da05bc3398009012202c408a80b3069612e40e08ed1023a1d0409785a3074e048c2c783ab25160d3c28d85310a3e0e0c36f412382da02cc1a5816f0162045425c86731dce126422782f6823b05bc25c816d02ce25ac11a4115802e1342059c0910a7202c6004816f02da12e4339807b09561334773834b0f621ebc789816d0ce612e477381c11dae20cc04e8114812305bc05880b301221522059c16f09c502460b680b1069605bc25c86731066005c11a81ef0b1e0e3c04883d523ba061c04c813b1d6220d479940b182de07bc006800902de12e41bb80b1016601ec125809d02da07043398ed71dce1ebc3d88f13022b13746bd87bf1e1e04541db83e2822b0e2c10281f9018e42f2059c09d0a7e00fa058c2a1097100fe26e82550e7900260b783770da201d40b6834309720704339803f0496048c0d0815f03da02c417b831d10de21d4431883f00123b4414881e302ba12643ec85390ac5002603a84b9251e4d8c00487df0a42162a004c3930536) (ReplayFast.packedGroup 6 0x3ac145842f046501de03a807d071600740eb92090bae405c8a5814b031501d6064804907160dac1b3814b018101260028583071601f44d28077003a075c024854102461ec403a4049800a0074064809101ee06a41d2816f00ee01f48e88583071626940eb853d0a82048c024836b02be0c4a024c005003a01dc48283a50b060e2c03e89a503ae0ec48a780a7009203ac10d85b1261e0d3a048c0050b060e2c03e89a5003a075c29e8541024635b404892090b621a2a048c005074a160c1c5807d134a00740eb914f07621d840758049043616c498784c880fb001403e82e901920074037801b01ea16d429d809081eb001403e853d05d101f600280c9003a069c07b834300c201ac037838b03ae044c77285b1131a01f42a0816d082a3b8a03ec005003a01ac06481a70686018408985b1131a03dc0378ee5001e03d403e841924723ba203ec00501ea007403081130192069c0b7853b0a1201f207ac005003a018408980c9034e05bc2d8806f08b60d3c042807c80ef001400e80c90716160c03b94f70226252c07a85350a6e16c42db845a81eb494c0378be480ef001403b852f05d101de0028077003a03241c5876101d60a2c11f8537000a030451f82a7035214bc0878049071a08ca075c38b03ae052408589228183075c4b8836f000e055a03bc01d01920e2c009801b09c203d408280f3018248241d280eb0efa01da0abc9ff046503ae00283130a6e0d2a060c0050b3e18d431b852c80ef075c90483a50ff60ec446b895b0d360a2c44740758b6217c201ec15300ee023a00ec0050b620014060803d003a03240b7807510fe0d14075811300fa055c297875f08ee3b9c77784ab14821e741494157800a044c0b78137131a11dc74e84ab004501f6002834510fe14d40a981371d3a048408d807d16221f6458940eb803a032403a834510fe03ac060803d029639a423b407581d601d40ab81d7071602b40c5c213009205220abc00503ae01d4091853d05d205bc00e8537026e03240a9854101d6030401e838b03160d3c3d287ab02ae18fc3ba82a90589062e00288f1081e17dc375814b220d01d6002816f003a14dc09b80c902a6150429e80eb018200f42c18113129601d43d885f702af06b408e811b1d4501d60028537026e26340028541023a01d4013411d8b8e254a075c00502de00740758537026e032407b83430516030401e811c824700142a0853d071605b402580ad14950476002853702a628cc0d640eb8516032401e82328183001401e80c900f61504060828b04650306002807b0a764fac01e8541019214d40a9843f087600740b7940106861ab4002834510fe0e2ca7b82110e3603047f586e910d503063af83c11ffa431486686f110d5014e8019007082e402a01ec01d007a014c06080cd800a14d403d40c1800a09d4064834510fe0e2c875816f02a604dc3c2808f00ee01ec039853b05d22a9ca7b40778f0a04dc03b8fff212601f4143886a80ef04dc4608451032a0a1c7f54053819200f40608053000a01dc29d8509010a028608e800480ef001403b80918b62116a047c31711ea3ffa029c0c900a600f400e842b068a2d640648053007a00742158345233a0814a034053800a0074064803d068a21fc06090eb00ee023c0298122811f001403b834510fe43ac314812280ef00141c585092676182201ec1af000a00f420585d501824a4c3db85830a6e16b404840658b62001201ec00501824a4c284913521d615043d584cf0ea5007600281d702de0e9401e80c100ee4a4c2058509003a09d43b182610c4a18bc08e401d800a01dc01e840b0ef64a4c8ce83cb074a0e2c0eb8583003a281ca7b820b04ae01940664077800a00f41e583a503ae25c41c5808f00ee53dc3b08065154e22ea03bc005074a075c01e808f079643ac1c5858301421d5413091f70a5e01da050c08f007a03243b2834b03ae0e94050800505f616c42e8853b09910286002838b0b0601da047c005007a0e941c581d70b06023c4a5810b00ed023e002803d21d603241a58315078a075c1d2838b0b06023c46185e304c1023e002838b0b0616c4894842f00ee18cc3a4403d800a0e941c581d702de00f4a7b80a1011e142c1458495056e095c10a883501a206d4034811c811f032411980050a6e00141c5803d022653dc04781d7074a03240b7815302ae06eca1282630516254c075818b032e12641978335181506ee283820704b1055e0ab81b180f606be2a0800481d703ac40590f1035a512ca708c9a835b06b458d4157871600f408981d702da055a0cbc18b093212c461c8c9506e22cb20c5cd03094a33ac58f832d191105ee2e3817b156505b6002853d0a82126a0abc0050716075c1d287fb02ae16c40764157800a00f4089838b29ee03242d8800503ae0e941a7854101ca098c0ab8069094d055e04783a50716075c3b0840f054a1dec1b789fb0a562564088831b0b8e24d2072c2590656095a01ec00502de03940ab800f007a012c0b681890f6216c42a09145069d062629b800482db0014025803d02da14dc00f416d801e0c54928877b02bf00142d887a50a821d320abc3a50716057c0b6815682bf00141c5818902be03920c4c00501ca0e9429e836b23961ea418c41738a7a00120b6c0050a7a03920afc53d0761055e1d891cb06d60c3a0a4c1d721c6)) (q (ReplayFast.packedGroup 6 0x467478d87bf056a30fa0eac26f0166151c13b81d483b7076c3b183ea83b71d8c8e280d122b6076a0a6cf7b0ba20e1c2208546809302cc13780ff1ef6151c13b83eb0d9a456c02485d1029a1102024c711058a0324089829700910b1619e82e0857b39b478080dd1d010ace14b873f05290aa6059854681ff03fc058813681ff09bc059816304de4a240c480ff119a032413241bb81c606ea143c10502ca099623b834911e64e6a0cfc46328d503fe059826f1ef609944b28fbd08ca052c07f919d033e062428e826b86d60d841718347056609ac064834711e62904712420986920ae20cfc0b3029603ac02383ef0b9e0f3c7de89651ef604dc2a3810508e6067c1b5836104121eca10ac287042909be8be951d069d08263e98342839f35f420d8d72821b073c74f40b381920824048814928ea01940a4817301660d2c43d8091057a054a059c1730292082403280b300f609bc342876511e60a7c0b981490cbe019407891c9021a0e1c8f582db0c4a4b5c986871684df0524104809128e9082603280b3029201ec0b98091069e095443d8209099223cc14f826f06b603c408693b505b64c34101871b046509be14f89050a56503a104c14900ca01ec059834f23be08240a4806502e601ec0598255070e04340788349053e21ec048834f120a03ac01b8409207e45142ea89fb003209bc089844b09fe14349868711046509be148826e84130524032807b0166024430b411d81c61c62059c0c900ca14040a4807b02e6047405982a910f612348ce8a1d0f9e0d2c3b282091cd21a92154c2a9012205240b982c5036a0d2c3b2807b05ad0b160a4807b02e60b141a488f308ee016424f8ee6858b02cc15485030a0205cc14f82df05c608cc2dd82c503990b7e0488153029205cc1ad82bd0122052448291df207e28c2059c5030a0205240b9888701660d2c1c3850c816705240b980b30552024403d8765110e0b5ea038905058f3b9c77284191dd10aa604881530a0614040a4807b02e6047432f85ff0cba4c842ea86250c560b1c4439239008e0b5c059876505520b7c8ce87cf0e160d741ad8e6906220c5a16fc17508ee12ac4ca42d786960d24286887b28ba50f42b7889d0d62007c38b949905210b1e0b981490cbe488404881530a02287415e42c5aa1a03c215ec07b00b2094423b42b980f6016423b849f13290a8615084448187035c06186aa84f309e476b42b787a62df2158c36707fe09b2155c34b0eca3b9a150c2a1082a106c85c42a98bfe4c8477842a1a1621064856429b838a3aca13cced3082a3b52117c75f0eca02c474e8eef03cb046c1e4418387c205b20bdc21703ca29a2070c17b01c20a6a0bdc17b01da08bc032857105423c140c487a50e1e09e403c85151d4d03860bd80ed045e01942b882a11e0a3c3c90284b701c206240b987b10f561e943878f7b297a3bac1708f2100f2145475d804705623a9c2ad847d18722b2c22386490a2d03868ce806502f608bc2b882a11afe038402394bd030603ac23940e180ca3c3c24f822f0ae20a849028e7301ba03847438edb055252f40488059020a0ef4a97886c85531d8c082805882f708bc032857105423c3c9028e95110e48e46f6817b1d76011c28081731ce63c8415a919d055212ac0708edb01c605d2154c21301e229fa150c065045e3c1478784191e2d08be03282a1045e120478b42a181920a8403294750312467402c849f1e1d0a86a3a818905374674149c0c908ed08be1178ef91e2e17fca3a9151001e02441f7422f9df208bc0488f7b0c7647bc4be422f920a3b3403282891e1e05cc2808f21129e3a1ca8e91df204a3a9c03c8f1f05e21e44117848718c6129c5ed4289a28a10242e587ca850f0a1c20c841b1f8d0a1e7e884151f9509fe2658e9084f305cc0c494bd04ef02c400f407580f609dc03280751e1509de03d8f1c84eb1f7478a426f8e3208ca136c34b14620d22134c34b09fa0d22132c11d01da3ef2096d1ef025903e62b484fb01f1097e3d5864f0e8509563b2834b0991085610a8fd28497106480242379d463a7c20d8ea4846b3c6c2508efc84431b7437b90968437425437290d2842b3f3c20b8fc88427127c2498ab280b3016464d421192aa2b6a107c61d045e121c0d288a70839081e2528d0283f312743b441ef81da44120f6c0db08ed078e85e894301ba39c473181bd1cc90206a1d923e800b0204002413b827600120edc5d9000907668908004816702cc00241d588b200120e9c7ef00090216042800483a3218400241cd85be00120e0c6c5000906ee42e8004832f0994002418b934200120b8c9ef0009013e027800482df53dc002416da3b200120afd1250009055e2cf8004829314ec00241238a6a001208ec57d0009042e2d08004820b05c400240f5898a0012079c583000903b62bf800481d716b400240c1800a18c42bf8807127e033a053d27124da096a048c52f0009020e76a8ec100fb016c31181a480ef3bfc78a841b1e3901d620c8f14808703cc3e380430105012638c82ed0a9611545ce825f18710076002858303ae0e2c064801d00fa269402494f70226252c3b08075074a1fec15283cb06de15a45648d6d0eca00142d8854101da04746bd4075800a48242e585b10d160fb429d83f0809301d4064804900fa0e2c00e81d700ee0e940d4914f0ec2) (q (ReplayFast.packedGroup 6 0x1d601887b100ca06bc03d8f0c80a700c43d8802d00ca06bc3a9402d82e606bc01887b100ca004c03d809d0f5e1ea40c4878d05123dec01a86d100ea053407f80531ef63c246ba8eb51e0603ac38e81770c2a071c76a848f0242045c08f876d1202240c49087d70f7e03849b2915b0c0a51ac2388e6d005a17243f991e300fe3a0207fc04b00a70634247404b94863ad2020d40d11ee3ad420c8eb8802700c43d7928b0162004c0c48931008206bc0c4801302e6012c8ad805301de019401887b103b608da077c06500621ec4171405380ca00c43d881af03120cfc137848f00f6065411b404b835e06240079144802701040d88065035e00c43d8834f02e6456c02588fd033e4d940c480eb0026252c4729146808306c401887b1035e019407080410dce251a020c1890082019401887b1091e06bc07087af15b609fc69087bf1e363c4c20c8f088083062449881af031205cc0208289035e0384376806500621ebc3d885750f7e08d2020c1af01c2019401887af0f6205cc16b80411e1a08d477a86e70f7e340c1918d34808306bc01887a900ca1ec403b80e1031224143d7812b2a3a08dc78682351d92170478885ed02c100c60328189035e014ca3a804103621a1419a8053031200c40d7804128ea06c434280c902a6117c13f82ca8063043404e80ef01fe01ac0c4830b035e0104029947503621eac3bb86850192054c3d28031066a04443df80e1125a02c44af41119542094464c410d80a603fc31581af00820624a3a81b10f561ddc34280c902a64be4070919d0f7e254c19a827f193103fe0d780410312014ca3a80ef03621a143d280c901fe458419a832f182d03fe0d7804100a606c43d287ab006203240b9836306b60e941dc80ff079e043414a89530dc609e2086c0530f4a00c407680410c9224b4876825e81ff265c32d8ab90d421c2c530827881df06bc03d81af0312014ca3a8041021a1e94064815303aa06240d7805328ea010406481530f564a2c08d8031029602c40e8815504a6159c133892d0359014e02080c9035e0624029834f120a054ca8e82370236048483080b1062a2c52029c0ef008206bc0c48931006a014a077c189126206240d78041006203240b982a1027a08540b193e501de01840a580b102a605540ed82a1022209dc47388f507ea127c0e140ef835e0104150813d249a0852018c0f3006103464358c6f02322cfa018c0ff035e0624018817301a2042c0be40d181de03440d78189006203248308905062a054c090813302a5076e16d855681ff06bc032803103120104a3a8931039e35ea077c031035e5472068c1af031200c402082c51262019411b4031835e01040688065006201ec0864031819206bc0c481730162054c08d8b3b00620c8c593403181fe01940588173031203240a9811b16761eac94587a501a201040d7803100462c942bc80ee806301043d281890192054c0ed80fd016205cc08d8b3b09ae18ec0d7857709e222b4449807b0061076e0ed8515215a04f47e341dba16a04f47e641d5856a09d2077c4d70c760c5425980ef09e222b44498031151a0184920816e806309d428a803081df03f409e816f1e5e1a12029c0ef00a503fe0208065035e0a841a780d1019206240a980ff00a604f410a924d00c202c40ea83f50387435c0e1907c83ab046c59940ff842603bc08d80b114ae12ac58f40ef855e092c80040d1808203240d7818902e60344032815301de03de1098ced09562afa077c685066a3c0477a83f501dd03460c480b1003e06bc8cf4041835e05cc16b8065008216446f68eb701fe02c40ea4041835e01ec068804100ca0b5c0d7817303b603dc38841db8082019416b81af02e6076c07bc0f722b5076e0d7804102e63dec0ed9406829b053475041db81a20194020871b031203cc07581af02e6076a129c8e704fe23d20edc2430c621b3c8fa85cd06f503460d7807b01a1058e174924c81a301040ed82eb05ae01940d780c9031205cc07f814b04a60ba4058816301a2054c4a982db029a0af2175c06500820b8e0d7803481ef012c07b41db808206bc0c481731ef607cc1c383ef08821f2207bc03501fd010605881af02e6019402081db297901060b9804103aa481403281af297a011c7bd83750f4a03240c4815302de12cc07b939b11ea3a7216fc4e508e50b6e08d81ac85af06240b981af05110b160c481af28e904360868ea2856b1a144c682b50219076e00781da856b145409e8e8e855f106c20a900883ab062400f81af02e652f40ea428d874604da125c24b00a509fe1fa849f00ca3c0213bc3bb062907ae2238449019e101c015412b81da18bc09541d580ca00d20c6c515029b3a9420c8ea281ff09fc163898d027a3a9420c8ea0813f00d40c4834b0eca0c4c29182c6806b02cc1378f7b251203fc01a81890a4a058c064809f009311dc24f8058806b09bc94480b301fe01243a58f7b006a027e7868093217a072418282c6806b09bc94480b301fe01243a58f7b006a3c0c75a8919037a0b1c1828ec6806b09bc94481d501c201243a586ed01e61c3c05980ff029a09fc2a38f7b07ea106475c80350bea09dc16382af056a25943668e71051a004c0f591f7031a3a1441880dd013d0ad63d9830d0ab909de137928901663dec75c81d501c203fc0a680490e9609fc2a387af067a) (ReplayFast.packedGroup 6 0x1487a404584b60e9412c836903ba43fc4fd404381be108406f804301f60474022815f0ad6070c31b8013085a0d640ce8349069649744fb41c381be010c0b680fb023a011407a8695024210b41ac819d0385071e14b8647038e2b6c3778033039f06f483341c78442086a08ec6290846057c0b684470ca6485207dc0df0856037c21080df023a004c021804501da057c0b6844902d25314202842d03ca501a021c975015a03240e7829101be071c00980fb008a03d40598421024649b4a03803706920d2c1d2829f0d12076430782c30e2203d4009842102460e9414f868903b2183c161926d01da119c0b48633080a27ec1e780430ada50f40858caf04c10766936875b28760f3489584a30631073e06f81c70026032407d80ad008a06341a58689024649b40b9940c838f037c02280ad01f603242168297024649b44fb41c3852e070ca06419d877a27da08ec0f5023a038c317810709e90646142827b14d1063e07680cf109a196207dc42b01bd02fe0a581510a19011602280df03b6071c2dd8b810225011606f81db038e02fc2e58401080a0114986815f08921afc31b862f01ea03b4009842d01f608ac92d40fba61a057c2248567037603ec1a58349031e504c1809217005503ee0d980d303b24c7a022c6bf01ea05b4a568ab9008a11240ce819b002600ac15f894901f60c041468348817f037c07a81cf03b6071c00380cf0c0e05b405f8013024644ac938819124da07ac4dd841f095907ae07a84a30246004c92d80c906920f340d5419181be03d40ed81c7039e033c0919271085a08340c880c901620a443c7931e832303d43038013039e06ec0c8834b039a041498f86c90a9608420e7c0ed039d076e07a80ed0c52108c30080cf039f111c876930d03a1071e06480df01ea004c2168421024649b45ac8153038e05b426180b10b960f3489584a3062a23cc06241c781be03d4210842d024649b45ac81bb24b607cc98341bb840a080c0b641af80ca047206fc0c9037606bc0e391ef28a6037c00991df2a3a0c5447980650991037e00982a902ae06ec00383490696037c29481ef03e6293206fc1bb035e071c1a582d105a60d24a29809123de477c13681db074e019406a81cf263e0aec3228ef71d963c6c7498bb31db2089427680df14e5073e4ed8290837706bc8f7801323be54740dd807b0aba0d241a5826d03b60e9c06a89430576191475c88f7281a0a54032868901dd06ee08281c7035e004c15491ef01da01ec2ae8065217a073c28f81a112860ef4a0688f703760aec3228eb883770e840f5839102d206ea0f5d1ef0722096c12b910f11410796115834a83b70e9413641af8c5207243008065035d0766082878e8393004c32e41af838e4544007801b28ea3d8c8f781af1e7a52b40aa801303d6197c2fe950901c6477c0a58269057106be314840d23de139c00981af0cbe0034a84849f0525071e0e4842523de07940e3862f03b201940ed9407077a47bc85e90250312467402441db8c1a3dec26188e2838f01940f281db084a071c8f790bd0e2207e43b78d22838f47bc07684630c0a4c5400980b3006a3eec8ef81c706d61edc1b38511063209aa0f2c42523de27dc0edc0b31ef5076630286fa83871bbc0e18ada83ab1b8c21c41c9802648820e3c0130166147c2a341c3a17a503447b86f71d7106c60ec8232835f004c23d418d831a53ac01981c91db106367588ee9038e3b42068c0d1031906b65a386f90dea3c320cfc0c9002605d20c0c1810df21bd4805418d8f0a1144755417d8c06198a0bcc1790dc21bcc8534179a13a1b6c85040f78b9e2fba02cc69708fe1dac22886b5176d0036064817702f22afc0bb878d00b202c40bb8c6901ee048c64d8b851666003413e84c681ef31a40588177193633b407b8b8516660cdc04c837304fa25bca2141798f1a1e4c02c41778026349a0b9c6ef08ed058e0bf847682c322dc12e92c306be02bc0b7414d8aa62d5419b87d9266e2d5c6348aea8283085c0a04149890a3db20a0c3db056d026e3cc86f3013616fc209413d80261c7c55940178246004c3b28b450a8a05249f58153085a10d421f88df1076004c3af80170da2047c01481e5218a3d6406e847682674b8c97787808257121c7cd41278906122c7ce40239eda3e74011849911cd0486091926c823f3fd47968ff91fee170c7b640299f3e3e8c3cc8140802b0aec00a87d90051045e8fc808a82230a4427a410d8d86049a07fc47501b503be02490bc813b004c2368689010101fe5a987d916a901de24c847680eb39d478a80dd1d15015e22b828e80a71e1431687810e4e0c3a016c0311a4600b4018c497040e2aca016cabf096233b2009c06500621ebc3d487b1063606bc0c4878d00261b4404e802d00a6241403d807700ea044438c8263091e03bc11b810d046a03fc178807f1af235dc02b8f1080ff106c6b88d6f1df6015e0bc871d0c2a1db4480890911aa4a74137823700fe015c35b81a4822306bc0c4902500a504362f7823481ff3b2420d8ec480eb06bc0c4805300ea451203fc1790e3a144c28782f10eda240448188d511d6248433286bd0f421f5c11687c30f8249941d94075802602740c4848f035e00b403280310f62014c03d80eb0f5201dc482806d00d208dc03a8ecb1d0a0bc408d90251e32121c599926118cd)))) (q (q (ReplayFast.packedGroup 6 0x166059867500b24b5c03e8065007a532203ec0130195016633a86010026000405289170cbe19641f291a7010605b407a81230c4e01f49f893770dae016c1be81b300b23b72052c60100260194795803d80ca10cc01e40838c02004c00089170cbe19641f291a702da03d4091862700b64fc49bb837d036611445d38adb06623a2a03ec6010da21b64378865f234e03d478840798c02001c009800101c203d40918433007a05541f2924725ae4fc49bb807903f6017c041828500fa13ba041c1230026114403ec4f700b5017e05980011db6017c7bd85bb086607f43218b5880bf010c0008ed500fa017c032803d04f101f61a780f50cdd017e009865f00be03d476e8ed70906499a01cc6d109220d3c02f80130cbe00cc76e8ed30bf200e476a8ec11fbe02ea02fc013017a3b6a02dc00b03620d2a001c0f500560004005834b06920e94214829f11a6010c1a7800302aa4ddc10f82e7089a059c0198ed31e8621f436580828007002c1a58349074a0004015829f01ea010c1a785fb017a4854001924706320594022402b80160d241a5829f01ea000414a8297074a00ac95080550ad6074410594ac80ab0a541d2829f2542245c01b402b874a03d412182410352069c48d80a50d2a033c0c183e1015652b4015856b03ed00be1a789d70319002e02f8001008603d402a8765128a016c005812300fa00bc8e791a7035900be02a876501ea0004021805f00b6002c091807d016e00bc39d83a5049a0a7c1b780c3871208ca03ec29f052a090c12390630621002e4a2876500160a5414b807d21ee35d42418d8080fb35ec87b400b80fa030c512800b1dae0f941eb40c389061b9476a407d9dba07140e581bf1d7a3c641f28ece80b70cd419c8c9680ab017c1738001008603d42268ee71dca0154776807d09063b443728c9505022b6a02acee51dce016c76880b7005e0b6473f848500aa1fe477480bd08660f947758ee31d621bc401c85b2816f2d647f1802680b70a541248243043e016c73f8ec3090a188c2e981a480bf03d40008043089a23cc02f8295052e02dc12482431dca3b9c02d8e7f1d861214311818509764e6c446820304162294493841c816f23cc00080431dca017c479800100fb0a5407a844d1dce3bb4241861b00b612ec44688a50dc2107202dc05b00aa3b0c1208e7e80bf23cc02f816702fe2b6c1418a9f15b64ca43ea859280bf3b44000c0b1019a017c0008b4500f601f4059843501d6139406480fb01363efc947801301da1e4c96586cf0b9602dc0e68f3514c2005465140b785221c04056816c813706bc9d889ca80fb03ec1d7803c80bf01f400091e101f6017c06b81790192075202fc00123c201ec21a807d251e03ec0218adb0422113406b88bf00be3e5a03ec00101920a5202fcf991f223e5402f8f9280bb004c154403d8026192c328818e800301ec09180b110760324000807b087e004c5a28545007a03ec021805d0076490404a805180a2054c006807d0e22091c029831511e601fc04381491ff1021e28a8303090a3e9203fc1951fed01f60b487010c721cc48bd878480bb000403d84350166004c01e80fb02aa017414b801702d21c0434e81f3070e025439888ca80bb0004009828b0d5208ca028c0ad052d00f600083bd00260d240008051035200f2028c01306960d2414f83a500f6048c21a80fb00a20a5c0b4878113e60552028c8d30d2a513201ec00100f610d42e58051007a06ec79a4051802600fe0f9834a807b004c1a485cb01d60d2c14f83a500f6048c0a980b30636230c94389fb02d61d9c31682b30f260e1c006875b0a1a03f4012c025197e155403f4025828e205c44f90f10b3202cc0128b1b0236512c28c8ac6804b15543ec8b568007096c1d283dc80030144064807b008603ec8f08123002611340018155007620d492081d3012a096c251810701860d244798005211a421c8448f8f21161ba42428000800b054c0bf88f50be5000e03d804301f64784009821f007e02dc1568003106a017400280df043a490c1d4813f0d5a27541a482e7004a0d7c1c482cf04b2041c226911702ce17ac019811d1e8621f4441911d0d9623b446e803d037a41c47e184ed013500f603e9098804b010c07d91e100f6004c01f800300ba0874356834905ce275441a81d10ad6001405b80df027e490c059821f089a143425686030e061d6c04386110d12059c0e3803302f23d0c43e88810d96229420e8025037a069402d9098804b41a4241906e8007010c8f080fb00f6004c01f80b7024611341aa825b004a0d241d2829f04ae075ca3689d5000600f403992410d06180c1618167023a328c3528f4301ba21f47a589371e9d00f607d807b00864784091803f002600941a483a504ae075ca36800313aa0c6c12d866706aa02dc0a980ed089a128c0d5862d02fa178c0b489510a1a059c05f80fd023a328c7a1887d234200f406e8f4b0a4e3d3a01ecadb146a06040ad8fc4804b00fc12d835500f603ec8f0812300261ab4a36930d043a0b743508025094623cc3c283a9007902de1a580b6807f03ec059801301da0184920815f033a0d2c3b281c3039e0d7c12e8987100a1a6435386a302ce424401f8a36839f03b403089a483870d6c4d2419d83e602520afc095002202c4428407d80fa41b208ec1cf0c8d03ee07a807a81bf) (q (ReplayFast.packedGroup 6 0x34032800123ea026c0268a6105223e6473e8483081a3e4a026c0ad0d42044c902816c8083010c01f80c9001a0104009812302a6012c634804d0932297c56f8aa3098e29a2026cb27191e341c2638b7c809701dc0ba4043807e004c06480d500ca048c0a9878f0082010c634847701d2202c40890f110ea497c0a68b1a808729841488f948083287c2f4403f81aa0034032807b007e084c3c78e82807f000402e8189007e032403285cf0bae19749d78110807f47d4000805d002601ec064916700ca00fc36787bb0b9a19b432e806501220fa408a403f8b96189431781c080730d244798137018900dea5c80571ce60f7c77c403580ca025c0b786712a664e42017c34b002d00ae0b7817106961e0a013c765002b003400a90b7024e430a00ac321025642ea005c0010b9e1972004cd230fc6326a003c4b703f2347a002c4af16a1000e00180010f72175c0c6834b06920a8c0028305060e13d438c83870e6d0016a068003031a0d2c34489ab02e5000e00080f70012002c0038015009a16ec0da800500061a92002c12300020e143dc85d7004e00bc87b806b00ce23cc3c282d9000a1862013c55f06910056090834e800f002c00080f7000e0632005c00900020a5414b823f047200741c28b928013002414b80010f7203dc14a800b0402173c26181d70246054c00a81b5054612b42f0848911e61e1409b82452736023a005c1d70016501a00ac1d700021ee41a781bb06b2002e1c584ac8013000407b8b59000f0d2c119874705c9000e06a82188003000402180030142019406480270006004c00080090056005400389f7022616ea003c00100260024013802b00160d241f0800704660d2c17f803501aa02cc076871501fe1a9201ac29f0352030c46b40158026009c004800b06960f8445e82cd00260ee41194009800e009c1f0800300260004021800d00120054a038037009642f41a4834b070e12144a180d50586178411d8718802b000c00a8719002a009c001803e802b009c1f080030586201c060871b015a0a42004c007004e0f842dd8009002a02b4060401580064ec2004c003276231a4001801300020b0c06a8009002a4c7a004c2c301aa02cc0098c690eb61a84000844d0986044c35f813d273605747f48335067232f2003c0270246054c1f08003002600040218035001200e400385bb036a130c0fa8c692762294c83188f306920a1c38340398006009c01a800902160f8409180b30072010412189150182169400d82de8083009c09180350072000c004803f8026000404d871104821a7423a805904c900e60068003002600040219407009642f41a48483090a0e9c4a1816504da418c0db400987c200040838719039a1c6c5308807001100d608580270002000c02181ff0246004c076800b00560d241a583a7006a05ac01c803f128216ea01fc4d5002627dc03380d304660e241144039821602cc010808909ca13542b64035821602cc00083cf060a049421481ee804f000400180b31ef600fc0c680430072135401380c9006a02cc009804106964a0417c8233029e0e2499487d107de031c4708691002227ec0f0403f807202cc7bd800300260004021803f280e0ef41a48055069500fe064805d0026256c0208295052e0e940d481a70486090448d80cf07ce182c87b82a5013d00e60598f7b0006004c0008043001a00e4071803f0082013c388805981c61a840c98168809f012c85e848308323c62020c8f306920b1a01fc03901c602cc7bd80410c6200fa020c00d0006004c0009407217a0d2c24f868908ed00fe12189150d9e003c2e683ee8073000c0598f7b0002010c38c80270c6222ca013c04109cd000e0648003007a02cc04e8065009e004c0008043004e1c143128a1d0392487c2e6827900b20d2c3678cd502e5009e001803d016601940278013007252f490f862b004e1c2c8ce803f0571009e001803d002600e490f86270c5602cca5e8011240a534402e8157013a0034032804f0002010c214802709ce0d241a5850d093e50f4a2e889d04b20f3c09780d908e22214242817a8073000c01e805d02ae0034032804f00260004021803904f2016c3458169157201641a48307120e14b202dc27909ce016c75a81b91d8d016e24184151df50166342829b038a024c20a8eb48073000c01e80430166027400080650eee1b440278013089a1c2c0708155233a1efc0248f1108d23bd4118814b09da3a42001c01305fa197c064800b069603d448b802b009e00040218233029e4d84273800303aa3b7476a848303aa03d4015800109ce010c226805b0cea00e4691404f8026000430080a5122e197c32c91a701ea048c313805925ae06ec015807d0332066c9c88877009e04141be801f25a21d8c4c6805f00ea4e6c228832706721294631405f95b62b3c27788f50dc2403a02cc6010026029432f91a707ca0164000805f00f201f40418edb00164ddc1388285036629ea02fc6010026029432f91a707ca245c02c930d01561aa407a80130002017c05b800303a902de00981b3174e036c56d827114ee1f5453c40ab8c02004c052865f02460f9402c80010332066c02f816703220df40828acb01a1029602c86010166004c000804300ca00f4070805d1ef64c8498686a10d3a1c2c0ab827903a206640cd85670a5a05cc082861f23cd) (ReplayFast.packedGroup 6 0x11c1a780eb0ca21c84235402180ca23a4961835708c2114c00fc651069d006e01f8065002a23a400981230032005c00180b10036008c010876500560e3c259952f003e01cc16c8476805700fc00b80190162008c010801d02a6000407989a500560c4c153813b009d008605883871e7647440d183991f81006e01f8065002a23a4009812300320f3492a85b908c2006c1c390f72725006e009803f0246019400a88e924aa4a2c2dc8781079a006400b8003000200743b2819902661c5c38d801b23a609343fd81510866050200dc0b101e600fca97813523a2299c1aa885e802b004c0918019002e000c058803f00ca0a2c00d802106961d9400a87050486008c1e680530332007c4d3402396822152010c03f0516006400b8001016203cc0328387134a0084011802b826a00968e8885e80470a7c1c38001001a00fc032885513f6452c0a1804b1af500861c383cd0042177c026890b015e488c1f9402180220084046401b8026048c00c801700060004058803f00ca1d8c8b4883b04760904a9791c510aa00ac1e6801b06960b0491982cd01e20b5408082b1069d006ea0780b3021d00660a9800101620034032834911e604dc3c2808f00fe006441d80388033021c01184851ff1005e01f806506b60d941b383a5095a23cc0178245048e0052001c0b30032000401f800305164cc40918153002602c400680650da2006c41d8017004a0d24479878500fe021c21a811e804b018400093310056215407e93eb0ece0a7c02b8024802f0184058883b000200fc14593312516237c14c92370e6245ec00b401b80020064091801300ca006c0428509069d006e00080f3003603ac0a980b1001a00fc032804b009e00e46bd8387053e045c0d54019800200fc001828b2662006c091801301620194a97854500d600643828299032e017a00cc001266203cc00d800f016603ac03580b10a8a54bc00c803f04c21cc41af836d03be022c22583cf01f2173c94583f125de002e0328037033d000e01f8013024600bc0d380010032002c360844b00ca23a4059803b0006215201dc001001e00cc01f8013024600bc0d3801b003202c4032952f0a8a128c1aa86510dfa028c8ce933103d900ce0328594805f054c058834911e604dc3c2808f02fe06547f5400b807e0194474800f0032048c0a98013000202c438b933300164a34017834911e61e14047937f002e39a40eb8788805f069c12c836903be0c64001c0eb0005002ea97801f064a47440b0400381e60f342f24001800600fc427800b00261e4c03280010b9e175c017803302460724024941c80670334001402fa4b607cc0cd40038016004c058800d00ca00f4020805d0086000c41d83fd0066025401d81f3005d00ce01987cd1946121483481bd2131000e0058043002602c40328002808700fc427806524b60e1c01a4041807e213c009879302e500f601f884f00261e4c0b9803f00160174083842b23c2054c01f800b002602c400680650c8200e41c383a50ff63b5476b8043049e121473e4029807e0c6c8e988f2801703ac005402791e6132200bc065069223cc00a400b802e02a40598013007e01549c3806502a2009c1218095047e08e4014870b0c56481ca56856b095a002c215803d002a2e4c3b2402981e601943888139053a1a2c1a781e70821009e00b806502a202a4059801300aa1e4c01f884f01620034020807b086a01cc80c91e107fa048c0a980270e0208f412394ad0ad612b41b78053062a014439182a311e601fc92d8029090a260a013c3fd23c2005c054806501e6052c059801300aa1e4c38881390d324c1c98180268083005c03280f302a202c40a5801300aa1e4c01f844d001a087c36880590246054c02d84770072000417383a5054e1ee41b7823d0082501c09c87210a190106215843300ce01047a1887d0d9601c403a8e811d8e3c1c05a820e80eb10f41fc83f7034901c67418f0109163c42020c0411de9019e829809280b3005c009805500b2016e26185cf0001016602e814b015200fc9c3879300ca01641e38bc50411016603282b900ba00fc1a4834b149a01c40d54017802600fc02a93870f26213c0588017070e01340b880fd00b20c6c1a482d10582069c02d81ab0ece0094091852314590096058800d004a054a02fc47700ca078a02dc03f0692069c8fe806502624abc91a805d08ee00040f1872b08661c2c9e84059816600fc02c88f3074a069c4bf9161053e04c41a0405980ca01649cd847680b3019403d843500c605b43808014802f004c032834b0eca016400b939a80b3004c23b4057807e0c6c8bd88f2804f019405f82e1004d01560098057007e090405893050ec61e4c42780650166015402c8ab5297a02740aa80bf05710166032871080ab015c058930500ca1c4405881232a5e054c03280f300aa004c982803f0476015c120824510761d8c427800d08662ad4325803d0ca205b42308151095a2e4c3fd876500fe3bb4241899480af00fc120824501621d8c385930701d602c441d879300ca004c02b812301dd015e03280130d321a34058883b01e60174a978055069e118c00094070bae17941364055834201a421091c508f1005e00b807a809f004c1a580b3045d0136079822a80873b5c76a84831db9010677d84831de500fe058878f00860324020803f01aa))) (q (ReplayFast.packedGroup 5 0x54c05880250002000c0028d27001a00bc01b80079052204401f4001a652048c0008047000a00340038d26801b0e5c65f4007a7d20032000c001000e0032018c001006101360c3800c80974cbc0064049800209cc0064047801a000411140458002089a021c0e700190106a25800c807f0c24006403da7ae003201dc92f001900e66a5800c806f4d7c0064035a3120032019d337001900be05c800c805b0264006402b800232ea014c00117f1009e0008d36804b00046ab402380021aba010c00118f9007e0008c38803703ac2b6401980022e7200bc4a5001900560008d02802343dc00e400d8002032400986a480130034004400f8736291a002c0010009002e0008232800700b4000c0c9007e019407980b10002000c03d800f00160a2c0eb801d19aa0b24009805d002a04b4292801106c60d9c02b8407095a19742644015807e0004001807b001e002c14581d70592004c00e8cd518d2003410980b100ca0d3c76b865d26421b0c315804502c500460ab812d0a361fc41b3801a801f0e1c00680010006084c03d806500260aaa005c00d0002000c109807b00ca003c998816f002602cc7b982e900160174009807b007e01948ef852500d2101c0d5814304c9003e001807b000202c401f8065002602cc02e818b001e471400891ef07b245448ef85250e62443401483490991004600180010166062c009800d042601ec03282ab069e4ddc0a5808501021434237400f80060004059818b00260034109807b00ca05bc007800b869e02140b9800b0e163b5a007c00300ba004c03d8001007e01948a191510a4a043412a928b0252042408191fb004d000e00c80030026005c1a58387002a00fc1a483a5053e1dcc008828b0002003c036840508064cc40d580f1079a49541f8928b0d62002a00cc013002e0d241a5829f070e00fc008828b0006000405880f3024644ac89689fb004a211a00ac0f30029005e00180130162005c0918018803745242b64019807e0e9493680192a5e109c39884be803349b401f83a510aa474c31985b8802f000c00980b107fa048c01c8152802b018c4d24011800600fc00880150006004c01f806d080a01bc20180a7005e0e940298854802b000c0098001007e01941a4834b074a0054034840500c601bc20180e503ae4cc40a181ec802b000c01f801180ca048c27540038026000405880f3007e048c00b80030032005400d834b070e269400891c5004600840f44011870e019447480f3045603c400883570066007c23040238026006c1a58387002a00d401f8123002e006414f877301e6000c4d2806511d2000405891c50042177c22580af0a1a) (q (ReplayFast.packedGroup 3 0xe940118b750a0a1774334866b005a006c80d804309b21a02005c001233a19d43f1833926522dd42828003002e00bc2ce804b00720d4c1a6880d101e210c40d81f108ba051a004c0010fc6313c00080032742209c40d811906720512003c02b0026000419c80030b3a0e5c01e90f110de00cc0038021001600643db9329002200c401d8028800f004c0008339072e000c01e90f110de00cc0058019233a4a2c3548675002a001c0138759003e0074024831c800f0004001803d104a22542ce8577001e117401a4003800203240044001816203240098005002600940bb8017000200bc00380408003004c064800b009a) (ReplayFast.packedGroup 1 0x192004c00080b100090006064800700020114009800101e61f8c0018017005e16740ac87b7233a4a2c301800900161e8c44b8bc30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37740 : (runProg 6 (evenMask 217) (s37740,get4 s37740 0) p37740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h72 h76 h78 h80 h84 h103 h108 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,Z7353,(R u1 Z3 1)⟩,⟨Z1132,(R Z4629 u103 103),Z1132,Z1132⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7608,(R u65 Z221 65)⟩,⟨(R u20 Z1218 20),(R Z4831 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1976,(R (R Z5706 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2754,(R Z6739 u4 4),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z475 12),Z3852,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1392,Z5244,Z1392,Z1392⟩,⟨(R u108 Z2176 108),Z5812,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2870,(R Z6848 u4 4),Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4384,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5484 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2358 109),(R Z6016 u4 4),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3046 u127 127),Z7090,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,Z7502,(R u65 Z28 65)⟩,⟨Z1149,Z4683,Z1149,Z1149⟩,⟨(R u108 Z1846 108),(R (R Z5624 u63 63) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),Z6520,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3689,Z7663,(R u78 Z281 78)⟩,⟨(R u93 Z1286 93),(R Z4857 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2038,Z5735,Z2038,Z2038⟩,⟨Z2776,(R Z6770 u4 4),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z522 12),Z3889,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),Z5279,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2222 108),(R Z5833 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u113 Z2927 113),(R Z6875 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z936,Z4490,Z936,Z936⟩,⟨(R u93 Z1581 93),(R (R Z5507 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z6105,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3080,Z7124,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,Z7528,(R u65 Z65 65)⟩,⟨Z1180,(R (R Z4719 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1867,Z5653,Z1867,Z1867⟩,⟨(R u20 Z2646 20),Z6596,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z320,Z3741,Z7707,Z320⟩,⟨Z1336,(R Z4884 u72 72),Z1336,Z1336⟩,⟨Z2054,(R (R Z5752 u63 63) u127 127),Z2054,Z2054⟩,⟨Z2817,(R Z6806 u4 4),Z2817,Z2817⟩⟩,⟨⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R Z4036 u72 72),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44)⟩,⟨Z1452,Z5301,Z1452,Z1452⟩,⟨(R u108 Z2285 108),(R (R Z5856 u63 63) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2973,Z6956,Z2973,Z2973⟩⟩,⟨⟨(R u20 Z996 20),Z4540,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5540,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2499 49),Z6188,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3170 64),Z7209,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,Z7555,(R u65 Z117 65)⟩,⟨Z1200,(R Z4799 u72 72),Z1200,Z1200⟩,⟨Z1954,(R Z5683 u103 103),Z1954,Z1954⟩,⟨(R Z2680 u84 84),(R Z6715 u4 4),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z369,Z3811,Z7808,Z369⟩,⟨Z1357,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2848 64),(R Z6827 u4 4),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4238,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R Z5964 u4 4),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2996,Z7022,Z2996,Z2996⟩⟩,⟨⟨Z1091,Z4593,Z1091,Z1091⟩,⟨Z1750,Z5567,Z1750,Z1750⟩,⟨(R u113 Z2517 113),Z6352,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3281 64),Z7312,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z7364,(R u1 Z8 1)⟩,⟨Z1136,(R Z4643 u103 103),Z1136,Z1136⟩,⟨(R Z1812 u103 103),(R (R Z5597 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z6460,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,Z7634,(R u65 Z233 65)⟩,⟨Z1229,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1229,Z1229⟩,⟨Z1990,(R Z5717 u103 103),Z1990,Z1990⟩,⟨Z2760,(R Z6745 u4 4),Z2760,Z2760⟩⟩,⟨⟨(R u78 Z502 78),Z3857,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1396,Z5249,Z1396,Z1396⟩,⟨Z2182,(R (R Z5816 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2878,(R Z6853 u4 4),Z2878,Z2878⟩⟩,⟨⟨(R u20 Z897 20),Z4404,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1533 93),Z5492,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6036,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3050 u127 127),Z7096,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z7508,(R u65 Z32 65)⟩,⟨Z1158,Z4688,Z1158,Z1158⟩,⟨Z1851,Z5636,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6536,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3708,Z7680,(R u78 Z291 78)⟩,⟨(R u93 Z1299 93),(R Z4864 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨Z2780,(R Z6776 u4 4),Z2780,Z2780⟩⟩,⟨⟨Z554,(R Z3996 u72 72),Z554,Z554⟩,⟨(R u12 Z1423 12),(R Z5286 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2230,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2230,Z2230⟩,⟨(R u113 Z2939 113),Z6903,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z980,Z4506,Z980,Z980⟩,⟨(R u93 Z1593 93),Z5519,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2449 64),Z6124,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u108 Z3088 108),Z7165,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z7534,(R u65 Z69 65)⟩,⟨Z1184,(R (R Z4728 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2659,Z6620,Z2659,Z2659⟩⟩,⟨⟨Z325,Z3760,Z7719,Z325⟩,⟨Z1343,(R Z4889 u72 72),Z1343,Z1343⟩,⟨Z2070,(R (R Z5760 u63 63) u127 127),Z2070,Z2070⟩,⟨(R Z2836 u103 103),(R Z6810 u4 4),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4044 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5305,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5863,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2982,Z6971,Z2982,Z2982⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4550 u63 63) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5550 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6212,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,Z7249,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7569,(R u65 Z127 65)⟩,⟨Z1204,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1204,Z1204⟩,⟨Z1962,Z5688,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z6720 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3818,Z7835,(R (R Z378 u4 4) u16 16)⟩,⟨Z1368,Z5218,Z1368,Z1368⟩,⟨Z2145,(R Z5793 u103 103),Z2145,Z2145⟩,⟨Z2852,(R Z6833 u4 4),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z758 80),Z4248,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),Z5452,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z5984 u4 4),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3002,Z7054,Z3002,Z3002⟩⟩,⟨⟨Z1111,Z4603,Z1111,Z1111⟩,⟨Z1759,Z5575,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6369,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R Z3285 u63 63) 64),Z7321,(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7489,(R u65 Z20 65)⟩,⟨Z1140,Z4651,Z1140,Z1140⟩,⟨(R Z1817 u103 103),Z5604,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6480,Z2575,Z2575⟩⟩,⟨⟨Z250,Z3651,Z7640,Z250⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4847 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2030,(R Z5725 u103 103),Z2030,Z2030⟩,⟨Z2768,(R Z6756 u4 4),Z2768,Z2768⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1408,Z5255,Z1408,Z1408⟩,⟨Z2206,(R Z5825 u103 103),Z2206,Z2206⟩,⟨(R Z2887 u128 128),(R Z6859 u4 4),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z927,(R (R Z4419 u63 63) u127 127),Z927,Z927⟩,⟨Z1553,(R (R Z5498 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2382,Z6064,Z2382,Z2382⟩,⟨Z3054,Z7108,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7516,(R u1 Z41 1)⟩,⟨Z1169,Z4703,Z1169,Z1169⟩,⟨(R u108 Z1855 108),(R (R Z5642 u63 63) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3715,Z7691,Z300⟩,⟨Z1322,(R Z4872 u72 72),Z1322,Z1322⟩,⟨Z2046,Z5744,Z2046,Z2046⟩,⟨Z2785,(R Z6795 u4 4),Z2785,Z2785⟩⟩,⟨⟨Z558,(R Z4016 u72 72),Z558,Z558⟩,⟨(R u20 Z1428 20),(R Z5290 u103 103),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u108 Z2270 108),(R (R Z5846 u63 63) u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2952,Z6947,Z2952,Z2952⟩⟩,⟨⟨(R Z984 u84 84),Z4514,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5524 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6140,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3098 108),Z7180,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7540,(R u1 Z99 1)⟩,⟨Z1192,(R Z4769 u72 72),Z1192,Z1192⟩,⟨Z1930,Z5667,Z1930,Z1930⟩,⟨Z2666,Z6664,Z2666,Z2666⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3764,Z7733,(R (R Z348 u72 72) u103 103)⟩,⟨Z1347,(R Z4895 u72 72),Z1347,Z1347⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5773 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2840,(R Z6818 u4 4),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4198,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1473 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),(R (R Z5867 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2987,Z6982,Z2987,Z2987⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z4560 u103 103),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1712,(R (R Z5558 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6244,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3208 u128 128),Z7259,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7575,Z139⟩,⟨(R u20 Z1208 20),(R (R Z4818 u72 72) u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1967,(R (R Z5697 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6725 u4 4),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3830,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨(R Z2158 u44 44),Z5800,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2856,(R Z6837 u4 4),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z813 80),Z4314,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1501 29),Z5460,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R Z5991 u4 4),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3023,Z7064,Z3023,Z3023⟩⟩,⟨⟨Z1119,Z4616,Z1119,Z1119⟩,⟨Z1763,Z5579,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6392,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,Z7340,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z7493,(R u65 Z24 65)⟩,⟨Z1145,Z4668,Z1145,Z1145⟩,⟨Z1824,Z5612,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6504,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3677,Z7654,Z263⟩,⟨Z1254,(R Z4852 u72 72),Z1254,Z1254⟩,⟨Z2034,(R Z5730 u103 103),Z2034,Z2034⟩,⟨Z2772,(R Z6766 u4 4),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z518 12),Z3877,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1412,(R Z5260 u103 103),Z1412,Z1412⟩,⟨(R Z2212 u44 44),(R Z5829 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2891 u128 128),(R Z6870 u4 4),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4462,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),Z5503,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z6084,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3063 64),Z7114,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7523,(R u1 Z45 1)⟩,⟨Z1175,(R (R Z4708 u63 63) u127 127),Z1175,Z1175⟩,⟨(R u108 Z1861 108),(R (R Z5649 u63 63) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2626,Z6580,Z2626,Z2626⟩⟩,⟨⟨Z309,Z3724,Z7699,Z309⟩,⟨Z1329,(R (R Z4879 u72 72) u103 103),Z1329,Z1329⟩,⟨Z2050,Z5748,Z2050,Z2050⟩,⟨(R Z2809 u63 63),(R Z6800 u4 4),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4027 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5296,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u108 Z2276 108),Z5850,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2965,Z6951,Z2965,Z2965⟩⟩,⟨⟨(R u20 Z990 20),Z4531,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u80 Z1644 80),(R Z5534 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2493 49),Z6160,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7204,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7544,(R u1 Z103 1)⟩,⟨Z1196,(R Z4779 u72 72),Z1196,Z1196⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,⟨(R Z2676 u84 84),Z6684,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z352 u103 103),Z3774,Z7789,(R Z352 u103 103)⟩,⟨Z1353,(R Z4899 u72 72),Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z5783,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2844,(R Z6823 u4 4),Z2844,Z2844⟩⟩,⟨⟨Z724,(R Z4222 u103 103),Z724,Z724⟩,⟨(R u29 Z1483 29),Z5420,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R (R Z5871 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,Z6989,Z2991,Z2991⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4587 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,(R Z5562 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6264,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3277 64),Z7308,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3619,Z7586,(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1213 20),(R Z4824 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1972,Z5702,Z1972,Z1972⟩,⟨Z2743,(R Z6734 u4 4),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),Z3845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z5233,Z1388,Z1388⟩,⟨(R u108 Z2164 108),Z5807,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 Z2860 64),(R Z6843 u4 4),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4344,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R Z5999 u4 4),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3033,Z7085,Z3033,Z3033⟩⟩,⟨⟨Z1125,(R Z4623 u103 103),Z1125,Z1125⟩,⟨Z1783,(R (R Z5583 u63 63) u127 127),Z1783,Z1783⟩,⟨(R u49 Z2532 49),Z6416,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,Z7345,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z7354,(R u1 Z4 1)⟩,⟨Z1133,(R Z4635 u103 103),Z1133,Z1133⟩,⟨Z1800,Z5593,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,Z7609,(R u65 Z226 65)⟩,⟨(R u20 Z1219 20),(R Z4833 u72 72),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1983,(R (R Z5707 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2755,(R Z6740 u4 4),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z491 78),Z3853,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨(R u108 Z2177 108),(R (R Z5813 u63 63) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2872,(R Z6850 u4 4),Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4390 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5486 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6020 u4 4),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3047 u127 127),Z7091,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z7503,(R u65 Z29 65)⟩,⟨Z1151,Z4684,Z1151,Z1151⟩,⟨Z1847,(R Z5627 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6521,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3690,Z7665,(R u78 Z282 78)⟩,⟨(R u93 Z1287 93),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2039,Z5736,Z2039,Z2039⟩,⟨Z2777,(R Z6771 u4 4),Z2777,Z2777⟩⟩,⟨⟨Z531,(R Z3982 u72 72),Z531,Z531⟩,⟨(R u20 Z1418 20),Z5280,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2223 108),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2928 113),(R Z6876 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z941 20),Z4494,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1582 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z6108,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u108 Z3081 108),Z7125,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,Z7529,(R u65 Z66 65)⟩,⟨Z1181,(R (R Z4720 u63 63) u127 127),Z1181,Z1181⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u20 Z2647 20),Z6608,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z321,Z3756,Z7708,Z321⟩,⟨Z1337,(R Z4886 u72 72),Z1337,Z1337⟩,⟨Z2055,(R Z5753 u103 103),Z2055,Z2055⟩,⟨Z2820,(R Z6807 u4 4),Z2820,Z2820⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4038 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5302 u63 63) u127 127),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R Z5859 u63 63) u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2976,Z6957,Z2976,Z2976⟩⟩,⟨⟨(R u20 Z998 20),Z4544,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5541 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2500 49),Z6192,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3171 64),Z7215,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7559,(R u65 Z118 65)⟩,⟨Z1201,(R Z4802 u72 72),Z1201,Z1201⟩,⟨Z1956,(R Z5684 u103 103),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z6717 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3813,Z7810,(R (R Z374 u4 4) u16 16)⟩,⟨Z1358,(R Z5214 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2128 109),(R Z5790 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2849 64),(R Z6829 u4 4),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4240,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z5968 u4 4),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z7029,Z2997,Z2997⟩⟩,⟨⟨Z1095,Z4595,Z1095,Z1095⟩,⟨Z1751,(R (R Z5571 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6360,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3282 64),Z7314,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,Z7371,(R u1 Z12 1)⟩,⟨Z1137,(R (R (R Z4646 u63 63) u103 103) u127 127),Z1137,Z1137⟩,⟨(R Z1813 u103 103),(R Z5600 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6464,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,Z7635,(R u65 Z239 65)⟩,⟨Z1231,(R Z4838 u72 72),Z1231,Z1231⟩,⟨Z1996,Z5718,Z1996,Z1996⟩,⟨Z2762,(R Z6746 u4 4),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z503 78),Z3861,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1400,(R Z5250 u103 103),Z1400,Z1400⟩,⟨Z2187,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2187,Z2187⟩,⟨Z2879,(R Z6854 u4 4),Z2879,Z2879⟩⟩,⟨⟨(R u20 Z898 20),Z4406,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5493 u63 63) u127 127),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2363 109),Z6052,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3051 u127 127),Z7099,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7512,(R u65 Z34 65)⟩,⟨Z1160,(R (R Z4690 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u108 Z1852 108),(R (R Z5637 u63 63) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2605 113),Z6540,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3710,Z7683,Z292⟩,⟨Z1304,(R Z4866 u72 72),Z1304,Z1304⟩,⟨Z2043,Z5741,Z2043,Z2043⟩,⟨Z2781,(R Z6777 u4 4),Z2781,Z2781⟩⟩,⟨⟨Z555,(R Z4006 u72 72),Z555,Z555⟩,⟨(R u20 Z1424 20),(R Z5287 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2235,(R (R Z5842 u63 63) u127 127),Z2235,Z2235⟩,⟨Z2942,Z6918,Z2942,Z2942⟩⟩,⟨⟨Z981,(R (R Z4510 u63 63) u127 127),Z981,Z981⟩,⟨Z1606,(R (R Z5520 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u44 44),Z6128,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3092 108),Z7174,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,Z7535,(R u65 Z70 65)⟩,⟨Z1186,(R (R Z4730 u63 63) u127 127),Z1186,Z1186⟩,⟨(R Z1920 u103 103),Z5660,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,Z6624,Z2660,Z2660⟩⟩,⟨⟨Z340,Z3761,Z7721,Z340⟩,⟨Z1344,(R Z4890 u72 72),Z1344,Z1344⟩,⟨Z2073,(R Z5764 u103 103),Z2073,Z2073⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6812 u4 4),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5306 u63 63) u127 127),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5864,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2983,Z6973,Z2983,Z2983⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4551 u63 63) u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6216,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3205 u128 128),Z7251,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z7570,(R u65 Z128 65)⟩,⟨Z1205,(R Z4815 u72 72),Z1205,Z1205⟩,⟨Z1963,Z5691,Z1963,Z1963⟩,⟨(R u113 Z2714 113),(R Z6721 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3821,Z7844,(R (R Z379 u4 4) u16 16)⟩,⟨Z1369,(R (R Z5221 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2154,(R Z5794 u103 103),Z2154,Z2154⟩,⟨Z2853,(R Z6834 u4 4),Z2853,Z2853⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4250 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1495 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5985 u4 4),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3009,Z7056,Z3009,Z3009⟩⟩,⟨⟨Z1114,Z4604,Z1114,Z1114⟩,⟨Z1760,(R (R Z5576 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2522,Z6371,Z2522,Z2522⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7332,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,Z7490,(R u65 Z21 65)⟩,⟨Z1142,Z4655,Z1142,Z1142⟩,⟨Z1818,Z5605,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6484,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z251,Z3656,Z7641,Z251⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z4848 u63 63) u72 72) u127 127),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2031,(R Z5727 u103 103),Z2031,Z2031⟩,⟨Z2769,(R Z6758 u4 4),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z513 12),Z3874,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨Z2208,(R Z5826 u103 103),Z2208,Z2208⟩,⟨(R Z2888 u128 128),(R Z6860 u4 4),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z928,(R (R Z4420 u63 63) u127 127),Z928,Z928⟩,⟨(R u29 Z1554 29),Z5499,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6068,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3057 64),Z7109,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7517,(R u1 Z42 1)⟩,⟨Z1171,(R (R Z4705 u63 63) u127 127),Z1171,Z1171⟩,⟨(R u108 Z1858 108),Z5644,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z303,Z3716,Z7692,Z303⟩,⟨Z1323,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1323,Z1323⟩,⟨Z2047,Z5745,Z2047,Z2047⟩,⟨Z2787,(R Z6796 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4017 u72 72) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1429 12),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u108 Z2271 108),Z5847,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2958,Z6948,Z2958,Z2958⟩⟩,⟨⟨(R Z985 u84 84),Z4516,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1627 u16 16),Z5526,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),Z6148,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3100 u128 128),Z7182,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,Z7541,(R u1 Z100 1)⟩,⟨Z1193,(R Z4772 u72 72),Z1193,Z1193⟩,⟨Z1936,Z5670,Z1936,Z1936⟩,⟨Z2668,Z6668,Z2668,Z2668⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,Z7755,(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,(R Z4896 u72 72),Z1348,Z1348⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5778 u63 63) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2841,(R Z6819 u4 4),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4206,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1474 29),Z5310,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2988,Z6984,Z2988,Z2988⟩⟩,⟨⟨Z1042,Z4576,Z1042,Z1042⟩,⟨Z1723,(R Z5559 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6252,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3209,Z7266,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3616,Z7576,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1209,(R Z4819 u72 72),Z1209,Z1209⟩,⟨Z1968,Z5699,Z1968,Z1968⟩,⟨Z2731,(R Z6726 u4 4),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨(R Z2159 u44 44),(R (R Z5801 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z2857 64),(R Z6839 u4 4),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4316,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1502 29),Z5461,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R Z5992 u4 4),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3024 u63 63),Z7082,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨Z1121,(R (R Z4618 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1765,(R (R Z5580 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6404,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,Z7341,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z7495,(R u65 Z25 65)⟩,⟨Z1146,(R (R Z4671 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1830,(R (R Z5616 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6512,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3679,Z7655,(R Z269 u14 14)⟩,⟨(R u29 Z1255 29),(R Z4854 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2035,Z2035⟩,⟨Z2773,(R Z6767 u4 4),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z519 12),Z3879,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1413,(R (R Z5267 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u108 Z2217 108),(R Z5830 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2892 u128 128),(R Z6871 u4 4),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4466 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1565 29),Z5504,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6088,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3065 64),Z7119,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,Z7525,(R u65 Z62 65)⟩,⟨Z1177,Z4712,Z1177,Z1177⟩,⟨(R u108 Z1862 108),Z5650,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2628,Z6584,Z2628,Z2628⟩⟩,⟨⟨Z310,Z3733,Z7701,Z310⟩,⟨Z1330,(R (R Z4880 u72 72) u103 103),Z1330,Z1330⟩,⟨Z2051,(R (R Z5749 u63 63) u127 127),Z2051,Z2051⟩,⟨Z2810,(R Z6801 u4 4),Z2810,Z2810⟩⟩,⟨⟨(R Z563 u76 76),(R Z4030 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1440,(R (R Z5297 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u108 Z2279 108),(R (R Z5851 u63 63) u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2967,Z6953,Z2967,Z2967⟩⟩,⟨⟨(R u20 Z991 20),Z4532,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u80 Z1646 80),Z5537,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2494 49),Z6164,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7205,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7552,(R u1 Z104 1)⟩,⟨Z1197,(R Z4781 u72 72),Z1197,Z1197⟩,⟨Z1945,(R (R Z5679 u63 63) u127 127),Z1945,Z1945⟩,⟨(R Z2677 u84 84),Z6692,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z356,Z3793,Z7803,Z356⟩,⟨Z1354,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z5784,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2845 64),(R Z6824 u4 4),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z741,(R Z4224 u103 103),Z741,Z741⟩,⟨(R u93 Z1484 93),Z5426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z5872 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z6990,Z2993,Z2993⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4588 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,(R Z5563 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3278 64),Z7309,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3620,Z7591,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1214 20),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1973,Z5703,Z1973,Z1973⟩,⟨Z2748,(R Z6735 u4 4),Z2748,Z2748⟩⟩,⟨⟨(R Z455 u77 77),Z3847,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1389,(R (R Z5234 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u108 Z2165 108),Z5808,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2863,(R Z6844 u4 4),Z2863,Z2863⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4364,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),Z5476,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z6000 u4 4),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,Z7086,Z3034,Z3034⟩⟩,⟨⟨Z1127,(R Z4624 u103 103),Z1127,Z1127⟩,⟨Z1786,Z5584,Z1786,Z1786⟩,⟨(R u113 Z2549 113),Z6420,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3335,Z7347,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7356,(R u1 Z5 1)⟩,⟨Z1134,(R Z4636 u103 103),Z1134,Z1134⟩,⟨Z1801,Z5594,Z1801,Z1801⟩,⟨(R u113 Z2554 113),Z6452,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,Z7625,(R u65 Z227 65)⟩,⟨(R u20 Z1220 20),(R Z4835 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1984,Z5712,Z1984,Z1984⟩,⟨Z2757,(R Z6742 u4 4),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z492 78),Z3854,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,(R (R Z5246 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u108 Z2178 108),Z5814,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2873,(R Z6851 u4 4),Z2873,Z2873⟩⟩,⟨⟨Z883,(R Z4392 u103 103),Z883,Z883⟩,⟨(R u93 Z1531 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R Z6024 u4 4),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3048 u127 127),Z7093,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z7504,(R u65 Z30 65)⟩,⟨Z1154,Z4686,Z1154,Z1154⟩,⟨Z1848,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6524,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3691,Z7673,Z283⟩,⟨(R u93 Z1292 93),(R Z4859 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2040,(R (R Z5737 u63 63) u127 127),Z2040,Z2040⟩,⟨Z2778,(R Z6773 u4 4),Z2778,Z2778⟩⟩,⟨⟨Z550,(R Z3983 u72 72),Z550,Z550⟩,⟨(R u12 Z1419 12),Z5283,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2224 108),(R Z5835 u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u113 Z2933 113),Z6887,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z962,Z4496,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6116,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R u108 Z3086 108),Z7126,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,Z7531,(R u65 Z67 65)⟩,⟨Z1182,(R (R Z4726 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u45 Z1873 45),(R Z5655 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u20 Z2648 20),Z6612,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z322,Z3758,Z7709,Z322⟩,⟨Z1341,(R Z4887 u72 72),Z1341,Z1341⟩,⟨Z2067,Z5757,Z2067,Z2067⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6808 u4 4),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R Z4039 u72 72),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44)⟩,⟨(R Z1462 u76 76),Z5303,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5861 u63 63) u127 127),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2978,Z6959,Z2978,Z2978⟩⟩,⟨⟨(R u20 Z1000 20),Z4546,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5543 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),Z6200,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3183,Z7243,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,Z7567,(R u65 Z125 65)⟩,⟨(R u20 Z1202 20),(R Z4808 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1957,(R Z5685 u103 103),Z1957,Z1957⟩,⟨(R u49 Z2693 49),(R Z6718 u4 4),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3814,Z7813,(R (R Z375 u4 4) u16 16)⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨Z2133,(R Z5791 u103 103),Z2133,Z2133⟩,⟨Z2850,(R Z6830 u4 4),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z755 80),Z4243,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z5976 u4 4),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2998,Z7037,Z2998,Z2998⟩⟩,⟨⟨Z1107,Z4596,Z1107,Z1107⟩,⟨Z1755,Z5572,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6364,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3283 64),Z7315,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z7390,(R u1 Z18 1)⟩,⟨Z1138,(R (R (R Z4647 u63 63) u103 103) u127 127),Z1138,Z1138⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z6472,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3645,Z7637,(R Z244 u77 77)⟩,⟨Z1236,(R (R Z4841 u72 72) u103 103),Z1236,Z1236⟩,⟨Z1999,Z5720,Z1999,Z1999⟩,⟨Z2763,(R Z6748 u4 4),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z504 78),Z3866,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨Z2189,(R Z5823 u103 103),Z2189,Z2189⟩,⟨Z2882,(R Z6857 u4 4),Z2882,Z2882⟩⟩,⟨⟨Z908,Z4408,Z908,Z908⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6056,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3052,Z7103,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7513,Z35⟩,⟨Z1166,(R (R Z4691 u63 63) u127 127),Z1166,Z1166⟩,⟨(R u108 Z1853 108),Z5638,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2612 113),Z6548,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3712,Z7688,(R u78 Z293 78)⟩,⟨Z1307,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1307,Z1307⟩,⟨Z2044,(R (R Z5742 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2782,(R Z6793 u4 4),Z2782,Z2782⟩⟩,⟨⟨Z556,(R Z4012 u72 72),Z556,Z556⟩,⟨(R u12 Z1425 12),(R Z5288 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2241,Z5844,Z2241,Z2241⟩,⟨Z2946,Z6921,Z2946,Z2946⟩⟩,⟨⟨Z982,(R (R Z4511 u63 63) u127 127),Z982,Z982⟩,⟨(R u64 Z1613 64),Z5521,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6132,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3093,Z7176,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7536,(R u65 Z71 65)⟩,⟨Z1187,(R (R Z4731 u63 63) u127 127),Z1187,Z1187⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨Z2662,Z6656,Z2662,Z2662⟩⟩,⟨⟨Z343,Z3762,Z7724,Z343⟩,⟨Z1345,(R Z4891 u72 72),Z1345,Z1345⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5767 u63 63) u103 103) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6813 u4 4),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1468 29),Z5307,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R (R Z5865 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2984,Z6974,Z2984,Z2984⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R (R Z4552 u63 63) u127 127),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6220,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3206 u128 128),Z7255,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7572,(R u65 Z129 65)⟩,⟨(R u20 Z1206 20),(R Z4816 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1964,Z5693,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z6722 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1370,Z5224,Z1370,Z1370⟩,⟨Z2156,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2156,Z2156⟩,⟨(R u64 Z2854 64),(R Z6835 u4 4),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4251 u63 63) u127 127),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1497 93),Z5457,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5988 u4 4),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3021 u63 63),Z7057,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z1117,Z4606,Z1117,Z1117⟩,⟨Z1761,Z5577,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6372,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z7335,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z7491,(R u65 Z22 65)⟩,⟨Z1143,Z4659,Z1143,Z1143⟩,⟨Z1819,Z5606,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z6496,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z257,Z3672,Z7646,Z257⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4850 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2032,(R Z5728 u103 103),Z2032,Z2032⟩,⟨Z2770,(R Z6759 u4 4),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z515 12),Z3875,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1410,(R (R Z5257 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2209,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2209,Z2209⟩,⟨Z2889,(R Z6861 u4 4),Z2889,Z2889⟩⟩,⟨⟨Z929,Z4432,Z929,Z929⟩,⟨(R u29 Z1555 29),Z5501,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),Z6072,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3059 64),Z7110,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7520,(R u1 Z43 1)⟩,⟨Z1172,(R (R Z4706 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u108 Z1859 108),Z5645,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z307,Z3718,Z7695,Z307⟩,⟨Z1327,(R (R Z4877 u72 72) u103 103),Z1327,Z1327⟩,⟨Z2048,(R (R Z5746 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2797,(R Z6797 u4 4),Z2797,Z2797⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4018 u72 72) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5294,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u108 Z2273 108),Z5848,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2959,Z6949,Z2959,Z2959⟩⟩,⟨⟨(R Z986 u84 84),(R Z4522 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1638 80),Z5527,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2491 49),Z6152,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7202,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,Z7542,(R u1 Z101 1)⟩,⟨Z1194,(R Z4773 u72 72),Z1194,Z1194⟩,⟨Z1937,(R (R Z5671 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2671,Z6676,Z2671,Z2671⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3767,Z7761,(R (R Z350 u72 72) u103 103)⟩,⟨Z1349,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1349,Z1349⟩,⟨(R Z2082 u72 72),Z5780,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u64 Z2842 64),(R Z6820 u4 4),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4210,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1476 29),(R (R Z5311 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z5869,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2989,Z6986,Z2989,Z2989⟩⟩,⟨⟨(R u29 Z1044 29),Z4579,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,(R Z5560 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6256,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3275 64),Z7285,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3617,Z7580,(R (R Z189 u72 72) u76 76)⟩,⟨Z1211,(R Z4821 u72 72),Z1211,Z1211⟩,⟨Z1969,Z5700,Z1969,Z1969⟩,⟨Z2734,(R Z6729 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5231,Z1382,Z1382⟩,⟨(R Z2160 u44 44),Z5802,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z2858 64),(R Z6840 u4 4),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4326,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R Z5996 u4 4),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,Z7083,Z3028,Z3028⟩⟩,⟨⟨Z1122,(R (R Z4619 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1770,Z5581,Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3326,Z7343,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,Z7499,(R u65 Z26 65)⟩,⟨Z1147,(R (R Z4672 u63 63) u127 127),Z1147,Z1147⟩,⟨(R (R Z1842 u4 4) u44 44),Z5620,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u49 Z2588 49),Z6513,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z3680,Z7661,Z270⟩,⟨Z1278,(R Z4855 u72 72),Z1278,Z1278⟩,⟨Z2036,Z5733,Z2036,Z2036⟩,⟨Z2774,(R Z6768 u4 4),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z520 12),Z3881,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1414,(R (R Z5276 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u108 Z2219 108),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u49 Z2895 49),(R Z6872 u4 4),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4468 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),Z6092,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3067,Z7120,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,Z7526,(R u65 Z63 65)⟩,⟨Z1178,(R (R Z4717 u63 63) u127 127),Z1178,Z1178⟩,⟨Z1863,(R (R Z5651 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u20 Z2643 20),Z6588,(R u20 Z2643 20),(R u20 Z2643 20)⟩⟩,⟨⟨Z314,Z3735,Z7702,Z314⟩,⟨Z1333,(R (R Z4881 u72 72) u103 103),Z1333,Z1333⟩,⟨Z2052,Z5750,Z2052,Z2052⟩,⟨(R Z2811 u63 63),(R Z6802 u4 4),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4031 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1443,Z5298,Z1443,Z1443⟩,⟨(R u108 Z2280 108),(R (R Z5852 u63 63) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2968,Z6954,Z2968,Z2968⟩⟩,⟨⟨(R u20 Z993 20),Z4535,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u80 Z1649 80),Z5538,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2495 49),Z6180,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3158,Z7206,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,Z7553,(R u65 Z115 65)⟩,⟨Z1198,(R Z4782 u72 72),Z1198,Z1198⟩,⟨Z1946,(R Z5681 u103 103),Z1946,Z1946⟩,⟨(R Z2678 u84 84),Z6696,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z357,Z3794,Z7804,Z357⟩,⟨Z1355,(R Z4901 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2116 109),(R (R Z5785 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,(R Z6825 u4 4),Z2846,Z2846⟩⟩,⟨⟨(R Z745 u16 16),Z4228,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z5956 u4 4),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,Z7004,Z2994,Z2994⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4591 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,(R Z5564 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6276,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3279 64),Z7310,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3632,Z7597,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1215,(R Z4827 u72 72),Z1215,Z1215⟩,⟨Z1974,(R (R Z5704 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2749,(R Z6736 u4 4),Z2749,Z2749⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨Z2171,Z5809,Z2171,Z2171⟩,⟨Z2867,(R Z6845 u4 4),Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4366 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z6008 u4 4),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3035,Z7087,Z3035,Z3035⟩⟩,⟨⟨Z1128,(R Z4626 u103 103),Z1128,Z1128⟩,⟨Z1788,(R (R Z5585 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z6428,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,Z7350,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7362,(R u1 Z6 1)⟩,⟨Z1135,(R Z4639 u103 103),Z1135,Z1135⟩,⟨Z1811,Z5595,Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z6456,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7633,(R u65 Z232 65)⟩,⟨Z1221,(R Z4836 u72 72),Z1221,Z1221⟩,⟨Z1987,(R (R Z5716 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2758,(R Z6743 u4 4),Z2758,Z2758⟩⟩,⟨⟨Z495,Z3856,Z495,Z495⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨Z2180,(R (R Z5815 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2876,(R Z6852 u4 4),Z2876,Z2876⟩⟩,⟨⟨(R u20 Z894 20),Z4396,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5490,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2361 109),Z6032,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3049,Z7095,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,Z7506,(R u65 Z31 65)⟩,⟨Z1155,Z4687,Z1155,Z1155⟩,⟨(R u108 Z1849 108),Z5633,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3696,Z7674,(R u78 Z290 78)⟩,⟨(R u93 Z1293 93),(R Z4863 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,⟨Z2779,(R Z6774 u4 4),Z2779,Z2779⟩⟩,⟨⟨Z551,(R Z3994 u72 72),Z551,Z551⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5284 u63 63) u127 127),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u108 Z2225 108),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u113 Z2934 113),Z6890,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z979,Z4502,Z979,Z979⟩,⟨(R u93 Z1591 93),Z5518,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩,⟨Z3087,Z7148,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7533,(R u65 Z68 65)⟩,⟨Z1183,(R (R Z4727 u63 63) u127 127),Z1183,Z1183⟩,⟨(R u109 Z1905 109),Z5656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2649,Z6616,Z2649,Z2649⟩⟩,⟨⟨Z323,Z3759,Z7710,Z323⟩,⟨Z1342,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1342,Z1342⟩,⟨Z2068,Z5759,Z2068,Z2068⟩,⟨(R Z2835 u127 127),(R Z6809 u4 4),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R Z4042 u72 72),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5304,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R (R Z5862 u63 63) u127 127),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2979,Z6966,Z2979,Z2979⟩⟩,⟨⟨(R u20 Z1002 20),Z4548,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2503 49),Z6204,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3201,Z7248,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z7568,(R u65 Z126 65)⟩,⟨Z1203,(R Z4810 u72 72),Z1203,Z1203⟩,⟨Z1960,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2708 113),(R Z6719 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3816,Z7833,(R Z377 u16 16)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2136,(R Z5792 u103 103),Z2136,Z2136⟩,⟨(R u64 Z2851 64),(R Z6831 u4 4),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4246,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z5980 u4 4),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z7039,Z2999,Z2999⟩⟩,⟨⟨Z1108,Z4599,Z1108,Z1108⟩,⟨Z1757,Z5573,Z1757,Z1757⟩,⟨(R u113 Z2520 113),Z6368,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u64 Z3284 64),Z7320,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,Z7393,(R u65 Z19 65)⟩,⟨Z1139,(R (R (R Z4648 u63 63) u103 103) u127 127),Z1139,Z1139⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨Z2574,Z6476,Z2574,Z2574⟩⟩,⟨⟨Z247,Z3649,Z7638,Z247⟩,⟨Z1242,(R Z4844 u72 72),Z1242,Z1242⟩,⟨Z2001,(R (R Z5724 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2764,(R Z6755 u4 4),Z2764,Z2764⟩⟩,⟨⟨(R Z509 u76 76),Z3868,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1407,Z5254,Z1407,Z1407⟩,⟨Z2205,(R Z5824 u103 103),Z2205,Z2205⟩,⟨Z2885,(R Z6858 u4 4),Z2885,Z2885⟩⟩,⟨⟨Z926,(R (R Z4418 u63 63) u127 127),Z926,Z926⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5495,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6060,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3053 64),Z7107,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7514,(R u1 Z40 1)⟩,⟨Z1167,(R (R Z4692 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1854,Z5639,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3713,Z7689,(R Z296 u72 72)⟩,⟨Z1321,(R (R Z4868 u72 72) u103 103),Z1321,Z1321⟩,⟨Z2045,Z5743,Z2045,Z2045⟩,⟨Z2783,(R Z6794 u4 4),Z2783,Z2783⟩⟩,⟨⟨Z557,(R Z4015 u72 72),Z557,Z557⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5289 u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u108 Z2269 108),Z5845,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2947,Z6946,Z2947,Z2947⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4512 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u64 Z1615 64),Z5523,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6136,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u108 Z3094 108),Z7179,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7537,Z88⟩,⟨Z1190,(R (R Z4732 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1928,(R (R Z5662 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2665,Z6660,Z2665,Z2665⟩⟩,⟨⟨(R Z347 u72 72),Z3763,Z7725,(R Z347 u72 72)⟩,⟨Z1346,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1346,Z1346⟩,⟨(R (R Z2079 u72 72) u103 103),Z5769,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6814 u4 4),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1470 29),Z5308,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z5866,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2985,Z6976,Z2985,Z2985⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4556,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5555,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6224,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3207 u128 128),Z7257,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7574,(R u65 Z130 65)⟩,⟨(R u20 Z1207 20),(R Z4817 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1966,Z5694,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z6723 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3824,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z5225,Z1374,Z1374⟩,⟨(R Z2157 u44 44),Z5797,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 Z2855 64),(R Z6836 u4 4),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4252 u63 63) u127 127),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5459,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2329,(R Z5989 u4 4),Z2329,Z2329⟩,⟨(R Z3022 u63 63),Z7060,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨Z1118,Z4608,Z1118,Z1118⟩,⟨Z1762,Z5578,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6384,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7337,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7492,(R u65 Z23 65)⟩,⟨Z1144,Z4667,Z1144,Z1144⟩,⟨Z1821,(R (R Z5607 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6500,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z259,Z3675,Z7648,Z259⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4851 u72 72) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2033,(R Z5729 u103 103),Z2033,Z2033⟩,⟨Z2771,(R Z6765 u4 4),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z516 12),Z3876,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1411,Z5259,Z1411,Z1411⟩,⟨(R Z2211 u44 44),(R Z5828 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2890 u128 128),(R Z6869 u4 4),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4454,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1556 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z6080,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3061,Z7112,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7522,(R u1 Z44 1)⟩,⟨Z1173,(R (R Z4707 u63 63) u127 127),Z1173,Z1173⟩,⟨Z1860,(R (R Z5646 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6572,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3719,Z7697,Z308⟩,⟨Z1328,(R (R Z4878 u72 72) u103 103),Z1328,Z1328⟩,⟨Z2049,Z5747,Z2049,Z2049⟩,⟨Z2803,(R Z6798 u4 4),Z2803,Z2803⟩⟩,⟨⟨(R Z561 u76 76),(R Z4023 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1432 12),Z5295,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u108 Z2274 108),(R (R Z5849 u63 63) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2962,Z6950,Z2962,Z2962⟩⟩,⟨⟨Z988,Z4530,Z988,Z988⟩,⟨(R u80 Z1640 80),(R (R Z5531 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2492 49),Z6156,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7203,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,Z7543,(R u1 Z102 1)⟩,⟨Z1195,(R (R Z4776 u72 72) u103 103),Z1195,Z1195⟩,⟨Z1940,Z5674,Z1940,Z1940⟩,⟨Z2675,Z6680,Z2675,Z2675⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3773,Z7770,(R (R Z351 u72 72) u103 103)⟩,⟨Z1350,(R Z4898 u72 72),Z1350,Z1350⟩,⟨(R u45 Z2084 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R Z6821 u4 4),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4212,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1477 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R (R Z5870 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,Z6987,Z2990,Z2990⟩⟩,⟨⟨(R u93 Z1070 93),Z4584,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1734,(R Z5561 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3276 64),Z7307,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3618,Z7582,(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1212 20),(R Z4823 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1971,(R (R Z5701 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2742,(R Z6732 u4 4),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5232,Z1383,Z1383⟩,⟨(R Z2162 u44 44),(R (R Z5806 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2859,(R Z6842 u4 4),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4332,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z5997 u4 4),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3029,Z7084,Z3029,Z3029⟩⟩,⟨⟨Z1124,(R (R Z4620 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1782,Z5582,Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6412,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,Z7344,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,Z7501,(R u65 Z27 65)⟩,⟨Z1148,Z4679,Z1148,Z1148⟩,⟨Z1845,Z5621,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6516,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3684,Z7662,(R Z272 u14 14)⟩,⟨(R u93 Z1281 93),(R Z4856 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2037,Z5734,Z2037,Z2037⟩,⟨Z2775,(R Z6769 u4 4),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z521 12),Z3887,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u20 Z1415 20),(R Z5277 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2220 108),(R Z5832 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2921 113),(R Z6874 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,Z4470,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5506,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z6096,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3070 64),Z7122,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,Z7527,(R u65 Z64 65)⟩,⟨Z1179,(R (R Z4718 u63 63) u127 127),Z1179,Z1179⟩,⟨(R u108 Z1864 108),(R (R Z5652 u63 63) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u20 Z2644 20),Z6592,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z316,Z3737,Z7706,Z316⟩,⟨Z1335,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1335,Z1335⟩,⟨Z2053,(R (R Z5751 u63 63) u127 127),Z2053,Z2053⟩,⟨(R Z2812 u63 63),(R Z6803 u4 4),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4034 u72 72),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨Z1446,Z5299,Z1446,Z1446⟩,⟨(R u108 Z2282 108),Z5853,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2970,Z6955,Z2970,Z2970⟩⟩,⟨⟨(R u20 Z994 20),Z4536,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1654 u128 128),Z5539,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2496 49),Z6184,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3169 64),Z7207,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,Z7554,(R u65 Z116 65)⟩,⟨Z1199,(R (R (R Z4783 u63 63) u72 72) u127 127),Z1199,Z1199⟩,⟨Z1948,(R Z5682 u103 103),Z1948,Z1948⟩,⟨(R Z2679 u84 84),(R Z6713 u4 4),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z363,Z3799,Z7805,Z363⟩,⟨Z1356,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R (R Z5787 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,(R Z6826 u4 4),Z2847,Z2847⟩⟩,⟨⟨(R Z746 u16 16),Z4230,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R Z5960 u4 4),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,Z7011,Z2995,Z2995⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4592 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6280,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3280 64),Z7311,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3633,Z7606,(R u1 Z195 1)⟩,⟨Z1217,(R (R Z4830 u72 72) u103 103),Z1217,Z1217⟩,⟨Z1975,Z5705,Z1975,Z1975⟩,⟨Z2750,(R Z6737 u4 4),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z463 12),Z3850,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨(R u108 Z2174 108),(R (R Z5810 u63 63) u127 127),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2869,(R Z6846 u4 4),Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4368 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5483 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z6012 u4 4),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩,⟨⟨Z1131,(R Z4627 u103 103),Z1131,Z1131⟩,⟨Z1789,(R (R Z5586 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,Z7351,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37740 ok37740)
