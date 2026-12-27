import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s20518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 7084333445201925619756) (lf 100617059360903) (lf 100617059360903)) (node (lf 1827015) (lf 1130531062167699512) (lf 1827015) (lf 1827015)) (lf 7852630109)) (node (node (lf 1122313) (lf 10469212176) (lf 1122313) (lf 1122313)) (node (lf 3154485265) (lf 12885688384) (lf 3154485265) (lf 3154485265)) (node (lf 778333) (lf 7969741112153366380552) (lf 778333) (lf 778333)) (lf 3309867)) (node (node (lf 46732801155093) (lf 9371720692151699734552) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 1044920335097200652) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 118758396592166) (lf 7852630117) (lf 7852630117)) (lf 3285391)) (node (node (lf 101715094446217) (lf 819741997224230942) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 12349300792) (lf 12953575607) (lf 12953575607)) (node (lf 17114718439) (lf 7969885260326791331908) (lf 17114718439) (lf 17114718439)) (lf 117660831678492))) (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 116559775957036) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135043605) (lf 140754334285892) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 10201669764) (lf 810742494416699408) (lf 10201669764) (lf 10201669764)) (node (lf 16308953267) (lf 17047404670) (lf 16308953267) (lf 16308953267)) (node (lf 761941) (lf 1153030365385375752) (lf 761941) (lf 761941)) (lf 3375425)) (node (node (lf 117108525670533) (lf 83569326751768) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526425) (lf 882790748645785614) (lf 12953526425) (lf 12953526425)) (node (lf 9003074085041038983332) (lf 135253084520516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375485)) (node (node (lf 10478164998020038606860) (lf 100066161770526) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922744) (lf 16846274670) (lf 140750441922744) (lf 140750441922744)) (lf 16443547829) (lf 107213926793256))) (node (node (node (lf 9463472261) (lf 14227767331) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 116559910174766) (lf 15772000427) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 1130534362850115672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 10537246853) (lf 12214255632) (lf 10537246853) (lf 10537246853)) (node (lf 134702322458773) (lf 1130504670667014152) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585320401457348696) (lf 1153012773601722382) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342663)) (node (node (lf 87421443301511) (lf 10469310492) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 1130493676355878932) (lf 1466523) (lf 1466523)) (node (lf 16040911047) (lf 135255903092846) (lf 16040911047) (lf 16040911047)) (lf 98960543219728)) (node (node (lf 8191210140077751713934) (lf 810742494416699432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295801989) (lf 1044925283906158628) (lf 14295801989) (lf 14295801989)) (lf 140204310421687) (lf 1597480))) (node (node (node (lf 2617368583) (lf 83565568262160) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 139650057355316) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798002144061571222) (lf 78074452492296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359007)) (node (node (lf 9346855575561) (lf 85772107743256) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 698136016963354636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 1153022669609173012) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 31337759301653) (lf 7822284264148849655836) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 738675561106538518) (lf 12953559221) (lf 12953559221)) (node (lf 16040960235) (lf 1153049058962374692) (lf 16040960235) (lf 16040960235)) (lf 774708756306296856)) (node (node (lf 88255274414894044026257412) (lf 1144013269854748712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 1044926383417786406) (lf 48933166964745) (lf 48933166964745)) (lf 17248985305) (lf 810743601377476654)))) (node (node (node (node (lf 548871) (lf 117660831891510) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 95669054717996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1958031) (lf 140754334187576) (lf 1958031) (lf 1958031)) (lf 2089087)) (node (node (lf 40134926082057) (lf 783713199668314128) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362444841) (lf 116554675683400) (lf 4362444841) (lf 4362444841)) (node (lf 1810643) (lf 7231952413996934955016) (lf 1810643) (lf 1810643)) (lf 3309873)) (node (node (lf 99516071190675) (lf 95667712540696) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638497305) (lf 1071941932861472780) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564517) (lf 17181229094) (lf 7852564517) (lf 7852564517)) (lf 3277173)) (node (node (lf 972878684850667668) (lf 1144001175226744862) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 16845930564) (lf 12819292335) (lf 12819292335)) (node (lf 7986913395) (lf 1153049061109858372) (lf 7986913395) (lf 7986913395)) (lf 89620801191966))) (node (node (node (lf 7158066364012550996100) (lf 116553870278723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 139649520484396) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311307530437) (lf 1130531063107223622) (lf 119311307530437) (lf 119311307530437)) (lf 3350935)) (node (node (lf 765696608578928779) (lf 819750793317302288) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 64325255864357) (lf 698136016694919176) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832803997) (lf 78074720927756) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 14362542104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516123) (lf 972862741193359374) (lf 516123) (lf 516123)) (node (lf 7047274567) (lf 134153707094086) (lf 7047274567) (lf 7047274567)) (lf 3506557)) (node (node (lf 990878240020267148) (lf 105563719991326) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 2097179) (lf 614467) (lf 614467)) (lf 1684415537856004198) (lf 107214463729704))) (node (node (node (lf 10000375941) (lf 14362083395) (lf 10000375941) (lf 10000375941)) (node (lf 7315234859) (lf 11677728814) (lf 7315234859) (lf 7315234859)) (node (lf 119311441748119) (lf 140754334449752) (lf 119311441748119) (lf 119311441748119)) (lf 3195157)) (node (node (lf 17043571204107) (lf 12885426192) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002839869819446395028) (lf 1130512367248523272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556818520) (lf 91269397528596) (lf 193520556818520) (lf 193520556818520)) (lf 3211609)) (node (node (lf 118208171532435) (lf 7084324429206577840156) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 891797948303196180) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15503777959) (lf 6789149506826970382372) (lf 15503777959) (lf 15503777959)) (lf 14361845776)) (node (node (lf 417827) (lf 94564442800168) (lf 417827) (lf 417827)) (node (lf 1468229558448218178) (lf 1071946881670430756) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 9372058511608756486326) (lf 783720897659125804))) (node (node (node (lf 4765048839) (lf 864774695634010128) (lf 4765048839) (lf 4765048839)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 90169080578056) (lf 1777753) (lf 1777753)) (lf 3522847)) (node (node (lf 1543675923) (lf 9371657641756916432920) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 10403020812) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 127553416003606) (lf 1990887) (lf 1990887)) (lf 3342691)) (node (node (lf 48932092846103) (lf 954848888547246108) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 891797948437413910) (lf 12685058205) (lf 12685058205)) (node (lf 7315742765) (lf 1153022670817132582) (lf 7315742765) (lf 7315742765)) (lf 878307490654584856)) (node (node (lf 125906229436549) (lf 12214255656) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 1071947981182058534) (lf 57729259970569) (lf 57729259970569)) (lf 17248887001) (lf 11677319203)))) (node (node (node (node (lf 1106053) (lf 954870336271843392) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 98967589650476) (lf 31338833174565) (lf 31338833174565)) (node (lf 16309199059) (lf 1130522266879852612) (lf 16309199059) (lf 16309199059)) (lf 9445881521099734106334)) (node (node (lf 79791760605869319544422404) (lf 954849988058529808) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1369119578441187344) (lf 139652339056712) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 2056415) (lf 1153022668803866632) (lf 2056415) (lf 2056415)) (lf 3408183)) (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 1130538755796418572) (lf 101717107974297) (lf 101717107974297)) (node (lf 15638241477) (lf 127555697705016) (lf 15638241477) (lf 15638241477)) (lf 3228023)) (node (node (lf 237595) (lf 783713201413275678) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 14496235547) (lf 17114325167) (lf 17114325167)) (lf 7852679253) (lf 954849988058832926))) (node (node (node (lf 2483101701) (lf 13087014984) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 7822239238048180518958) (lf 7046897705) (lf 7046897705)) (node (lf 134704738771141) (lf 1098987171132375110) (lf 134704738771141) (lf 134704738771141)) (lf 3178761)) (node (node (lf 15944059559941) (lf 11677319184) (lf 15944059559941) (lf 15944059559941)) (node (lf 93091568025198314593337380) (lf 1130485978969063432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338079) (lf 127552744914956) (lf 6510338079) (lf 6510338079)) (lf 3260741)) (node (node (lf 7822230220957885309060) (lf 6641539521041959993372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548459) (lf 1130533258372415502) (lf 1548459) (lf 1548459)) (node (lf 7449927719) (lf 129756868477016) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 10551816850382935736334) (lf 1144001175227007006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 1130494776941264932) (lf 1728707) (lf 1728707)) (lf 16577880279) (lf 107215269134376))) (node (node (node (lf 13221666949) (lf 139652339056707) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 954862082686779444) (lf 7315234829) (lf 7315234829)) (node (lf 119311441649815) (lf 1130538761970434152) (lf 119311441649815) (lf 119311441649815)) (lf 3277079)) (node (node (lf 81604190059559036492267526) (lf 14227767312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772796951) (lf 1130533257969762312) (lf 31339772796951) (lf 31339772796951)) (node (lf 827427) (lf 118757188632596) (lf 827427) (lf 827427)) (lf 3490139)) (node (node (lf 118209782145159) (lf 7084333436405832597532) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 1044920335634071572) (lf 4362575901) (lf 4362575901)) (node (lf 1621353597059760168) (lf 7231952429390097743908) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 286736)) (node (node (lf 1466531) (lf 95662343831592) (lf 1466531) (lf 1466531)) (node (lf 1468229558381068294) (lf 140748495478820) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 16577896633) (lf 864785697394393132))) (node (node (node (lf 13355786375) (lf 10200743952) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 954868679756546112) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287234073) (lf 108860778528776) (lf 53332287234073) (lf 53332287234073)) (lf 3260709)) (node (node (lf 12013723795) (lf 954846689523728408) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 747682759690207244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 101166076067876) (lf 1925283) (lf 1925283)) (lf 3309929)) (node (node (lf 48932092846089) (lf 116558702215196) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592287) (lf 1130533258909286422) (lf 4362592287) (lf 4362592287)) (node (lf 130307833233580) (lf 7305793459875714990136) (lf 130307833233580) (lf 130307833233580)) (lf 117660831645720)) (node (node (lf 1026919682161262724) (lf 116553870278696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1941701) (lf 140748629696550) (lf 1941701) (lf 1941701)) (lf 1153056760913526968) (lf 1144009971319988270)))) (node (node (node (node (lf 1597573) (lf 105559559266368) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 7822284272944942678060) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 1071964473856475204) (lf 1744981) (lf 1744981)) (lf 17249067201)) (node (node (lf 83572078723204) (lf 105557411561488) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282405043) (lf 1144031967324389460) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967398977690) (lf 1153029265873731592) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3359035)) (node (node (lf 99516071190661) (lf 864774697781821464) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1130493675953225742) (lf 12416639129) (lf 12416639129)) (node (lf 15906676901) (lf 108864805060676) (lf 15906676901) (lf 15906676901)) (lf 3342711)) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 16846225512) (lf 141300197728441) (lf 141300197728441)) (lf 13724904574675183108148) (lf 10603749406))) (node (node (node (lf 4630618117) (lf 139651063988296) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 105564793733166) (lf 3154485291) (lf 3154485291)) (node (lf 9003002018649834406084) (lf 140754334302278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326217)) (node (node (lf 95118293049483) (lf 12080021520) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 1130493675550572552) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038111) (lf 82472901722126) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 10256632912558071889926) (lf 774704900767809564) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564843) (lf 698140415546802196) (lf 1564843) (lf 1564843)) (node (lf 16040927463) (lf 130857453863016) (lf 16040927463) (lf 16040927463)) (lf 107212584452112)) (node (node (lf 855771350710796430) (lf 1144031963700510750) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940559313576148996) (lf 891802896575283236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17114783927) (lf 14362632232))) (node (node (node (lf 1543577607) (lf 17046683715) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 116560312827956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804653068487) (lf 140754334629998) (lf 135804653068487) (lf 135804653068487)) (lf 3391773)) (node (node (lf 10671480967) (lf 17046683664) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258007) (lf 1130537656016338952) (lf 65424633258007) (lf 65424633258007)) (node (lf 942147) (lf 134150351650836) (lf 942147) (lf 942147)) (lf 3408225)) (node (node (lf 7896026202252887867526) (lf 810733699665920028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499765) (lf 1130537656821645332) (lf 499765) (lf 499765)) (node (lf 1621353596925313064) (lf 1153029267752779812) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 139651063988240)) (node (node (lf 88253503491431971867082756) (lf 1144009971319816232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964805) (lf 1130511269750145062) (lf 48933166964805) (lf 48933166964805)) (lf 16577798361) (lf 11544059948))) (node (node (node (lf 11208417415) (lf 774704900767711248) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 116561118134336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441764505) (lf 17180983304) (lf 119311441764505) (lf 119311441764505)) (lf 3211559)) (node (node (lf 15944596496403) (lf 1143997876691861528) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558581) (lf 891797947766325260) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315726437) (lf 135250937036836) (lf 7315726437) (lf 7315726437)) (lf 3309933)) (node (node (lf 101715094462613) (lf 10469769244) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 11007123492) (lf 8523341879) (lf 8523341879)) (node (lf 1648378493627318318) (lf 1153030368606601272) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 89620666974236)) (node (node (lf 88858040197222780681601030) (lf 14362083368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1941645) (lf 1130512370469748792) (lf 1941645) (lf 1941645)) (lf 1153055660596461752) (lf 954862082686738484))))) (node (node (node (node (node (lf 90117) (lf 100060390514742) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 7822203208151649861676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1958087) (lf 1130537659237564472) (lf 1958087) (lf 1958087)) (lf 208914994659388)) (node (node (lf 22541666230281) (lf 1144000075715018768) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362461225) (lf 1144019866924875840) (lf 4362461225) (lf 4362461225)) (node (lf 778323) (lf 8560036922513145774088) (lf 778323) (lf 778323)) (lf 3178801)) (node (node (lf 46732801187861) (lf 6641611576436974796824) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772715033) (lf 1130531059214909452) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 127554489745446) (lf 7315693637) (lf 7315693637)) (lf 3482023)) (node (node (lf 119307280490633) (lf 864777994169024542) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575599) (lf 16845832248) (lf 12953575599) (lf 12953575599)) (node (lf 16040911023) (lf 8560181070686570725444) (lf 16040911023) (lf 16040911023)) (lf 10940022812))) (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 9371900847131911159852) (lf 3825541157) (lf 3825541157)) (node (lf 102762974726248130400632900) (lf 972886381565771846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3285391)) (node (node (lf 1006739467) (lf 864785690750451728) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 17046683744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241820701) (lf 8560262102494514708488) (lf 6241820701) (lf 6241820701)) (lf 3408193)) (node (node (lf 117110136348821) (lf 10201137176) (lf 117110136348821) (lf 117110136348821)) (node (lf 864792845495992472) (lf 1130511268139532302) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892455) (lf 17181474884) (lf 1892455) (lf 1892455)) (lf 3391869)) (node (node (lf 103914386137229) (lf 864777994706092062) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906360) (lf 16846323828) (lf 140750441906360) (lf 140750441906360)) (lf 16443416757) (lf 95668450738216))) (node (node (node (lf 10000343173) (lf 14228414548) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 9371900848231422787630) (lf 11745452171) (lf 11745452171)) (node (lf 9003002018649834291348) (lf 1130537661385048152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 11610988677) (lf 1144014369366392848) (lf 11610988677) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 882790748243132424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1585320401457348696) (lf 1153052356020912142) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457353)) (node (node (lf 118208171548823) (lf 1144000075715117084) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 747682760227078164) (lf 2056371) (lf 2056371)) (node (lf 16040911015) (lf 135256305746036) (lf 16040911015) (lf 16040911015)) (lf 100060054863888)) (node (node (lf 303139) (lf 864785690750451752) (lf 303139) (lf 303139)) (node (lf 15369543813) (lf 1130531060825522212) (lf 15369543813) (lf 15369543813)) (lf 135805995245751) (lf 139646432993320))) (node (node (node (lf 4764852231) (lf 783709901133381648) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 864791190456238134) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 81372987424776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408159)) (node (node (lf 1140973581) (lf 9371648634557661675544) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 698139315498287116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 101165136543766) (lf 1876163) (lf 1876163)) (lf 3539297)) (node (node (lf 48929945346069) (lf 864776896805077020) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 1130494776001740822) (lf 12953559213) (lf 12953559213)) (node (lf 16040943787) (lf 7231952430489609371686) (lf 16040943787) (lf 16040943787)) (lf 810731500307120152)) (node (node (lf 99517413499013) (lf 100060390408232) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 1130531060959739942) (lf 57729259986953) (lf 57729259986953)) (lf 17248985273) (lf 819750800632234030)))) (node (node (node (node (lf 286739) (lf 12215148598) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 9371729710346070769708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040648847) (lf 891820488761327684) (lf 16040648847) (lf 16040648847)) (lf 69826975227999)) (node (node (lf 79790579942186610048679940) (lf 810734797835190288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3020234769) (lf 14227767368) (lf 3020234769) (lf 3020234769)) (node (lf 2056413) (lf 7305739390291907379208) (lf 2056413) (lf 2056413)) (lf 3195187)) (node (node (lf 117108257235091) (lf 9371729699350954491928) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 1130534357749841932) (lf 35737953443865) (lf 35737953443865)) (node (lf 6778560549) (lf 107764488110136) (lf 6778560549) (lf 6778560549)) (lf 3309941)) (node (node (lf 7969822186296669536392) (lf 7084324430306089467934) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 13288128539) (lf 12819292319) (lf 12819292319)) (node (lf 16309182643) (lf 8560262136579375169606) (lf 16309182643) (lf 16309182643)) (lf 774708756708950046))) (node (node (node (lf 1089541) (lf 116561319460936) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 98967723868206) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311307530389) (lf 1130533262130511942) (lf 119311307530389) (lf 119311307530389)) (lf 3416479)) (node (node (lf 1155085) (lf 864786790262095888) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1130481580922486792) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810589) (lf 81373255860236) (lf 1810589) (lf 1810589)) (lf 3178821)) (node (node (lf 7822230220957885309074) (lf 1144031963297857560) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834534455200006170) (lf 1130522263255973902) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7047274535) (lf 135253218738246) (lf 7047274535) (lf 7047274535)) (lf 3539325)) (node (node (lf 990895282651873428) (lf 9371810767442782191646) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 2097307) (lf 680003) (lf 680003)) (lf 1684415537856004150) (lf 100066497314856))) (node (node (node (lf 11074117765) (lf 1753251) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 139649654702126) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610110881991) (lf 1130533264412213352) (lf 122610110881991) (lf 122610110881991)) (lf 3277077)) (node (node (lf 17043571204103) (lf 116553870278672) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857884217955877012) (lf 1130522262853320712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556802136) (lf 101165002326036) (lf 193520556802136) (lf 193520556802136)) (lf 3277145)) (node (node (lf 118209782145171) (lf 7822194192156302082076) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 1130512368053829652) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 14362894352)) (node (node (lf 1351843) (lf 11543085096) (lf 1351843) (lf 1351843)) (node (lf 1468213065706651654) (lf 1130534359360454692) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 17249001717) (lf 878297596391964716))) (node (node (node (lf 9597689991) (lf 83567715745808) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 14362787894) (lf 3154436111) (lf 3154436111)) (node (lf 53332287332425) (lf 91268592222216) (lf 53332287332425) (lf 53332287332425)) (lf 3178789)) (node (node (lf 3422740499) (lf 783709901133512728) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 16845471756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 135249997512726) (lf 1892547) (lf 1892547)) (lf 3178857)) (node (node (lf 31337759285257) (lf 10469572636) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 1130512368188047382) (lf 12684992669) (lf 12684992669)) (node (lf 1639370194860933164) (lf 9002902911963730853926) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 107212584845336)) (node (node (lf 810742502000967812) (lf 105557948629032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745161) (lf 1130534359494672422) (lf 57730333745161) (lf 57730333745161)) (lf 17248886969) (lf 11678277678)))) (node (node (node (node (lf 1138821) (lf 117660629622848) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 7822239236948668891180) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 1044942876092203076) (lf 14295916691) (lf 14295916691)) (lf 9445881521099733975230)) (node (node (lf 79791760605869320014209030) (lf 10603446288) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 786504) (lf 1466419) (lf 1466419)) (node (lf 1826971) (lf 7305793433487435923464) (lf 1826971) (lf 1826971)) (lf 3424567)) (node (node (lf 86321931657349) (lf 864774696171208728) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639157) (lf 698140415144149006) (lf 12416639157) (lf 12416639157)) (node (lf 15638241445) (lf 129754720993336) (lf 15638241445) (lf 15638241445)) (lf 3252619)) (node (node (lf 253979) (lf 7822203200455068467230) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 14496784472) (lf 17114325151) (lf 17114325151)) (lf 7852679221) (lf 117658347921438))) (node (node (node (lf 4630585349) (lf 589859) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 100067235512366) (lf 7046766601) (lf 7046766601)) (node (lf 119311307415701) (lf 1130537660177088582) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 24740957921293) (lf 864790088797028368) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 10402988040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (lf 3293509)) (node (node (lf 1237015) (lf 711654507863588892) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1071941932995690510) (lf 1548443) (lf 1548443)) (node (lf 7986798663) (lf 130856380121176) (lf 7986798663) (lf 7986798663)) (lf 3506559)) (node (node (lf 10551960965571011592206) (lf 116558836432926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 828752501791981604) (lf 1613893) (lf 1613893)) (lf 16577880247) (lf 13086818344))) (node (node (node (lf 13221798021) (lf 786467) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 98962489540660) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 140754334580840) (lf 135804116164807) (lf 135804116164807)) (lf 3326231)) (node (node (lf 9961448974183116652550) (lf 1144030862041055248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 1071941932593037320) (lf 31339772698647) (lf 31339772698647)) (node (lf 942183) (lf 127553281785876) (lf 942183) (lf 942183)) (lf 3539291)) (node (node (lf 6715326495144419672198) (lf 783712101901647900) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532541) (lf 1130531059751780372) (lf 532541) (lf 532541)) (node (lf 13282128667113555558440) (lf 8560118002699601379364) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1335312)) (node (node (lf 1351717) (lf 117659421491240) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 140754334023716) (lf 15503909063) (lf 15503909063)) (lf 17249001705) (lf 864785690951942188))) (node (node (node (lf 10134610055) (lf 1143997876691730448) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 105559559307328) (lf 61026049777679) (lf 61026049777679)) (node (lf 1549291054346960968) (lf 118756383326216) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3309861)) (node (node (lf 14161207443) (lf 117657945047064) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1130494775330652172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990819) (lf 107763145932836) (lf 1990819) (lf 1990819)) (lf 3342697)) (node (node (lf 84628054252196339615170568) (lf 9371900838335818137628) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8523358271) (lf 1071941933532561430) (lf 8523358271) (lf 8523358271)) (node (lf 1957999) (lf 9002893914660080746552) (lf 1957999) (lf 1957999)) (lf 10200834072)) (node (node (lf 8412526040113556504708) (lf 14361886760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613965) (lf 140754334040102) (lf 1613965) (lf 1613965)) (lf 1153056760913395896) (lf 864790088998453300)))) (node (node (node (node (lf 1138823) (lf 107215269396544) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 864785692898099244) (lf 7046766631) (lf 7046766631)) (node (lf 64327403610181) (lf 1130534361507938372) (lf 64327403610181) (lf 64327403610181)) (lf 17249059008)) (node (node (lf 9195012228) (lf 4832165904) (lf 9195012228) (lf 9195012228)) (node (lf 12148170899) (lf 14227865684) (lf 12148170899) (lf 12148170899)) (node (lf 6510321749) (lf 7969885227341442498568) (lf 6510321749) (lf 6510321749)) (lf 3391803)) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 747682759824424974) (lf 106115288703129) (lf 106115288703129)) (node (lf 16443547845) (lf 118760409858116) (lf 16443547845) (lf 16443547845)) (lf 3449251)) (node (node (lf 1269899) (lf 9371756724247253647390) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 15838961772) (lf 106115624304824) (lf 106115624304824)) (lf 16443662549) (lf 13087522846))) (node (node (node (lf 2483200005) (lf 117661971939395) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 954858784151896110) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117540287063797563540) (lf 1130531064315183192) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178765)) (node (node (lf 10537246859) (lf 1144013269854748688) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025317) (lf 747682759421771784) (lf 134702591025317) (lf 134702591025317)) (node (lf 2089183) (lf 118756785979406) (lf 2089183) (lf 2089183)) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 783712100156768284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564827) (lf 10403086356) (lf 1564827) (lf 1564827)) (node (lf 16577798375) (lf 135255500439656) (lf 16577798375) (lf 16577798375)) (lf 86865915133968)) (node (node (lf 999886538786652302) (lf 10603986974) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 1130512369127571492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781975) (lf 14361845800))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 14362771508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116066455) (lf 140754334679156) (lf 135804116066455) (lf 135804116066455)) (lf 3440925)) (node (node (lf 11745222791) (lf 7084252369413516525592) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 1107970729612066824) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 135249863294996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440993)) (node (node (lf 7896026205551489900678) (lf 98966515908636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 140747891441684) (lf 4094009373) (lf 4094009373)) (node (lf 15638249700) (lf 9002902910864219226148) (lf 15638249700) (lf 15638249700)) (lf 711652308504789016)) (node (node (lf 88255274414894044227608610) (lf 98960878764072) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259987013) (lf 891803996086911014) (lf 57729259987013) (lf 57729259987013)) (lf 16577798329) (lf 13087637548))) (node (node (node (lf 13355901063) (lf 810733698323546128) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 9371900858127027437632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564384921) (lf 9002749773083725561864) (lf 14564384921) (lf 14564384921)) (lf 3227943)) (node (node (lf 46731190509587) (lf 7822194189957278826520) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813353) (lf 1130512367516958732) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852597349) (lf 17181212708) (lf 7852597349) (lf 7852597349)) (lf 3162479)) (node (node (lf 119307280507029) (lf 139648446742556) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 16845668388) (lf 4228243487) (lf 4228243487)) (node (lf 13503584176538450182190) (lf 1153040264211398712) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 107212853018652)) (node (node (lf 88859811084653856798556166) (lf 1753128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832672909) (lf 972878684984377400) (lf 14832672909) (lf 14832672909)) (lf 2089211) (lf 117659824316468))))) (node (node (node (node (node (lf 155653) (lf 954863182198366262) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 963865989312004140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630351) (lf 1130538758749208632) (lf 1630351) (lf 1630351)) (lf 208914457788476)) (node (node (lf 40133852274697) (lf 86864103194640) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154452497) (lf 139650862661696) (lf 3154452497) (lf 3154452497)) (node (lf 12765570287955020955674) (lf 9002758780282980319240) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211569)) (node (node (lf 83418980840614172431630340) (lf 783709902878392344) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 1062934733606715404) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693605) (lf 129753513033766) (lf 7315693605) (lf 7315693605)) (lf 3178869)) (node (node (lf 119309428007049) (lf 117658347700254) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 13153894427) (lf 12953575583) (lf 12953575583)) (node (lf 17114718383) (lf 1153030369411907652) (lf 17114718383) (lf 17114718383)) (lf 10469531676))) (node (node (node (lf 1335443) (lf 1144019866924638272) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 14362705964) (lf 2751766537) (lf 2751766537)) (node (lf 102762089264516544363790356) (lf 1130522267014070342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293443)) (node (node (lf 9597722763) (lf 954857684640038928) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 698134917183275016) (lf 1482805) (lf 1482805)) (node (lf 761885) (lf 1153040260990173192) (lf 761885) (lf 761885)) (lf 3506497)) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 499739) (lf 891797947900542990) (lf 499739) (lf 499739)) (node (lf 7449944167) (lf 118760544075846) (lf 7449944167) (lf 7449944167)) (lf 3416479)) (node (node (lf 121506572181645) (lf 963875883977277470) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 16510050422) (lf 565315) (lf 565315)) (lf 1103514964915290292) (lf 107214061027368))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 117659421900846) (lf 15772016811) (lf 15772016811)) (node (lf 119311441748167) (lf 1130538760896692312) (lf 119311441748167) (lf 119311441748167)) (lf 3211535)) (node (node (lf 11611119757) (lf 105557948629008) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424759972) (lf 1130511267736879112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585320401457348696) (lf 82473304375316) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391829)) (node (node (lf 118207768879239) (lf 6420241642551826022428) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 1130504671472320532) (lf 1400987) (lf 1400987)) (node (lf 16577781959) (lf 17181868148) (lf 16577781959) (lf 16577781959)) (lf 105557613084688)) (node (node (lf 319523) (lf 94562832187432) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 1062939682415673380) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140204310323383) (lf 139651063988264))) (node (node (node (lf 2617434119) (lf 810731499300257808) (lf 2617434119) (lf 2617434119)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061472918) (lf 82472499068936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440927)) (node (node (lf 1140973577) (lf 711652306692849688) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669479) (lf 1130484879725854732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 107762206408726) (lf 1876131) (lf 1876131)) (lf 3195235)) (node (node (lf 31337759301641) (lf 105563585773596) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 1130504671606538262) (lf 12953559197) (lf 12953559197)) (node (lf 1126030764565946538) (lf 7969822193439333613606) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 819738699561877528)) (node (node (lf 125906229502117) (lf 117659958427688) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 1062940781927301158) (lf 57730333745221) (lf 57730333745221)) (lf 16443580633) (lf 117660831825966)))) (node (node (node (node (lf 548883) (lf 105557948653632) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 7084360466799689891884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130856783495310) (lf 1130512371275055172) (lf 130856783495310) (lf 130856783495310)) (lf 1720444884563509310)) (node (node (lf 79791760533807327459983364) (lf 819741997224149008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362444817) (lf 1144030862041055304) (lf 4362444817) (lf 4362444817)) (node (lf 1810587) (lf 7969822176946659196936) (lf 1810587) (lf 1810587)) (lf 3424565)) (node (node (lf 99516339626131) (lf 810731500642664472) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511025036863824265240) (lf 1098963530625744908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15906709733) (lf 108863999754296) (lf 15906709733) (lf 15906709733)) (lf 3162487)) (node (node (lf 972878684850667656) (lf 94568603549726) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325175) (lf 13288824902) (lf 17114325175) (lf 17114325175)) (node (lf 9224480056519836713138) (lf 1153049061244076102) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864777994370547742))) (node (node (node (lf 872488965) (lf 14361886787) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 7084369475098456277038) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 1071965573368102982) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 15944059559947) (lf 95662343831568) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987297813) (lf 698139315229851656) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 7822230218758660702340) (lf 10201333784) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1044920335231418382) (lf 1564861) (lf 1564861)) (node (lf 7986864231) (lf 17181491270) (lf 7986864231) (lf 7986864231)) (lf 3359103)) (node (node (lf 990895282651873420) (lf 954849988058873886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 2097403) (lf 1614019) (lf 1614019)) (lf 1684411689229664310) (lf 107214597963816))) (node (node (node (lf 13221601413) (lf 1753155) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 100067638165556) (lf 3020201997) (lf 3020201997)) (node (lf 122610110881943) (lf 1130534363923857512) (lf 122610110881943) (lf 122610110881943)) (lf 3162391)) (node (node (lf 25840603766799) (lf 589840) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 1044920334828765192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 843877) (lf 107762072190996) (lf 843877) (lf 843877)) (lf 3359067)) (node (node (lf 118208171532423) (lf 94568469331996) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 972862741596012564) (lf 4362575925) (lf 4362575925)) (node (lf 1908841) (lf 9002758795676143108132) (lf 1908841) (lf 1908841)) (lf 6442999824)) (node (node (lf 1368227) (lf 819750793317302312) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1130537657895387172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577896681) (lf 810742501865848876))) (node (node (node (lf 10134560903) (lf 954846689523597328) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 12214599734) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 101164197019656) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 10134659219) (lf 810731499300388888) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 738675560435449868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 17181098006) (lf 1892515) (lf 1892515)) (lf 3211625)) (node (node (lf 48929945329673) (lf 1144000075715379228) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1130522263792844822) (lf 1564735) (lf 1564735)) (node (lf 15906726061) (lf 1153040263003439142) (lf 15906726061) (lf 15906726061)) (lf 954846689523949592)) (node (node (lf 1026919682631049378) (lf 105559559241768) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101460469257547055112) (lf 1098969578946330662) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 17248755897) (lf 11677491246)))) (node (node (node (node (lf 1204357) (lf 117660831973440) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 1130531062973005892) (lf 16309215443) (lf 16309215443)) (lf 9445881521099197104318)) (node (node (lf 79791760605869320014209028) (lf 95660598951952) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3691421747) (lf 17046683720) (lf 3691421747) (lf 3691421747)) (node (lf 2056403) (lf 7969876220142187741192) (lf 2056403) (lf 2056403)) (lf 3178809)) (node (node (lf 99516339658901) (lf 7822284261949826400280) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719513) (lf 10403037198) (lf 106115288719513) (lf 106115288719513)) (node (lf 16443613413) (lf 135252279214136) (lf 16443613413) (lf 16443613413)) (lf 3277175)) (node (node (lf 1286299) (lf 95668115193886) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 16846094424) (lf 1581121) (lf 1581121)) (lf 7852564565) (lf 117660831694878))) (node (node (node (lf 1409392645) (lf 1597512) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 864786790799114286) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330671253) (lf 1130538759688732742) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 80999653353768227677749252) (lf 954862082686615568) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 16845438984) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827031) (lf 17181016076) (lf 1827031) (lf 1827031)) (lf 3342661)) (node (node (lf 30238650343447) (lf 7822131141761518780444) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056381) (lf 1130534357884059662) (lf 2056381) (lf 2056381)) (node (lf 7986798631) (lf 135254426697816) (lf 7986798631) (lf 7986798631)) (lf 3539327)) (node (node (lf 10551960982613777399830) (lf 9371900839435329765406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910847266882) (lf 882795697320525860) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 17114783975) (lf 116559171977256))) (node (node (node (lf 1105927) (lf 786499) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 12080185396) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211661586583) (lf 1130534364192292972) (lf 118211661586583) (lf 118211661586583)) (lf 3424537)) (node (node (lf 10671480971) (lf 1753104) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 1130534357481406472) (lf 65424767508519) (lf 65424767508519)) (node (lf 843843) (lf 129752305074196) (lf 843843) (lf 843843)) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 95667980976156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 1130533258775068692) (lf 4094074925) (lf 4094074925)) (node (lf 13282128667113555558440) (lf 1153022670682914852) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 548880)) (node (node (lf 29140078370853) (lf 95663954444328) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 828753601303609382) (lf 14430036103) (lf 14430036103)) (lf 17249001689) (lf 117659287445548))) (node (node (node (lf 11208351879) (lf 711654505045000208) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 12885491776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549287205720621080) (lf 127552476479496) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3326245)) (node (node (lf 7748434236364146507923) (lf 83569326489624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 882790748511567884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 127554355527716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195245)) (node (node (lf 10330573028832560971784) (lf 14362574876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309039) (lf 1098963531296833558) (lf 4228309039) (lf 4228309039)) (node (lf 69826438324271) (lf 1153029269094957112) (lf 69826438324271) (lf 69826438324271)) (lf 10201096216)) (node (node (lf 1368103) (lf 589864) (lf 1368103) (lf 1368103)) (node (lf 1941725) (lf 1130511270958104632) (lf 1941725) (lf 1941725)) (lf 1108019664322756792) (lf 878307492533633076)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 105564659515436) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972254741) (lf 1130537660042870852) (lf 48933972254741) (lf 48933972254741)) (lf 3162371)) (node (node (lf 83572078723204) (lf 327696) (lf 83572078723204) (lf 83572078723204)) (node (lf 16308936883) (lf 139652204838996) (lf 16308936883) (lf 16308936883)) (node (lf 794717) (lf 8560181037701221892104) (lf 794717) (lf 794717)) (lf 3522875)) (node (node (lf 117110136316053) (lf 9371810764144247308312) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 1130494775464869902) (lf 12953526453) (lf 12953526453)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813)) (lf 3187075)) (node (node (lf 1286173) (lf 7084369466302363254814) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 16846258284) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443662517) (lf 1144001175226966046))) (node (node (node (lf 4630683653) (lf 116554675683395) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 11677532206) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834406036) (lf 1130533263338471512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149)) (node (node (lf 11610988683) (lf 864791188308672528) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025301) (lf 1130494775062216712) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826975) (lf 135249460641806) (lf 1826975) (lf 1826975)) (lf 3260743)) (node (node (lf 87421443301523) (lf 810733698323644444) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 16845537300) (lf 2056383) (lf 2056383)) (node (lf 15638257863) (lf 17181769832) (lf 15638257863) (lf 15638257863)) (lf 13086556176)) (node (node (lf 999903581552459926) (lf 139648580960286) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565910645915652) (lf 972867689868099620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577781943) (lf 13087014952))) (node (node (node (lf 4764803079) (lf 702645106632753168) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 1144031965176905780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061571270) (lf 76974940848136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490077)) (node (node (lf 11745353871) (lf 702645109585575960) (lf 11745353871) (lf 11745353871)) (node (lf 93694038668630720082395158) (lf 1130538755527983112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 17181081620) (lf 1892581) (lf 1892581)) (lf 3473761)) (node (node (lf 1253401) (lf 819740900531290140) (lf 1253401) (lf 1253401)) (node (lf 499757) (lf 140754333892628) (lf 499757) (lf 499757)) (node (lf 7449976939) (lf 1153030367264423972) (lf 7449976939) (lf 7449976939)) (lf 89620398538776)) (node (node (lf 88255274378863047984037892) (lf 954862082686615592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1130512369261789222) (lf 40136939708425) (lf 40136939708425)) (lf 16577667257) (lf 1144008874291871788))) (node (node (node (lf 13356032135) (lf 85766739034128) (lf 13356032135) (lf 13356032135)) (node (lf 3154485289) (lf 117660629860416) (lf 3154485289) (lf 3154485289)) (node (lf 14564368537) (lf 1153011673687425032) (lf 14564368537) (lf 14564368537)) (lf 3309863)) (node (node (lf 29139004497941) (lf 963864888458182680) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 972862741059141644) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 101166210285606) (lf 7047258181) (lf 7047258181)) (lf 3211631)) (node (node (lf 101715094462601) (lf 774706000279437342) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 11141341222) (lf 8523341871) (lf 8523341871)) (node (lf 17114718443) (lf 1153051259327840312) (lf 17114718443) (lf 17114718443)) (lf 774708756574732316)) (node (node (lf 88859811120682653817520134) (lf 139652339056680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 1130522266074546232) (lf 15906414733) (lf 15906414733)) (lf 2056435) (lf 98962489499700))))) (node (node (node (node (node (lf 90119) (lf 117659958534198) (lf 90119) (lf 90119)) (node (lf 1035927981531652258) (lf 783720899605282860) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1958111) (lf 140749837656120) (lf 1958111) (lf 1958111)) (lf 1711431637323710524)) (node (node (lf 40134926016521) (lf 774706000279355408) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362461201) (lf 117661971939400) (lf 4362461201) (lf 4362461201)) (node (lf 1827037) (lf 1153012773199069192) (lf 1827037) (lf 1827037)) (lf 3244337)) (node (node (lf 86321931657363) (lf 7822203197156533583896) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 1130533258238197772) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 135251071254566) (lf 7852564549) (lf 7852564549)) (lf 3195253)) (node (node (lf 972861642219094152) (lf 10603528222) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114341567) (lf 13154607172) (lf 17114341567) (lf 17114341567)) (node (lf 1144045712696983726) (lf 8560262135479863541828) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087506460))) (node (node (node (lf 1597587) (lf 1144021520621748288) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 11543511084) (lf 7046766629) (lf 7046766629)) (node (lf 102762974726248130400632852) (lf 1044943975603830854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3318163)) (node (node (lf 11476787339) (lf 11543085072) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1130480481410842632) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810645) (lf 1153049057083326472) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 6641530511650192507012) (lf 9371900836136794882072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516147) (lf 1130512367651176462) (lf 516147) (lf 516147)) (node (lf 7986815079) (lf 127556637229126) (lf 7986815079) (lf 7986815079)) (lf 3441021)) (node (node (lf 846763051944411276) (lf 864777996316704798) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 16846340214) (lf 581699) (lf 581699)) (lf 2023543) (lf 98966985670696))) (node (node (node (lf 13221568645) (lf 1144030862041055299) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 14362722350) (lf 1417261) (lf 1417261)) (node (lf 135804250415315) (lf 140751985139800) (lf 135804250415315) (lf 135804250415315)) (lf 3244303)) (node (node (lf 1171471) (lf 954868679756480528) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 891797947497889800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556818524) (lf 90169885884436) (lf 193520556818524) (lf 193520556818524)) (lf 3424597)) (node (node (lf 118209782161559) (lf 6715389547731715719196) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 1130511268542185492) (lf 2056363) (lf 2056363)) (node (lf 16577781927) (lf 17181884534) (lf 16577781927) (lf 16577781927)) (lf 116553870237712)) (node (node (lf 352291) (lf 117659287257128) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1130533259848810532) (lf 1630279) (lf 1630279)) (lf 140204310192311) (lf 783720904101576748))) (node (node (node (lf 4764917767) (lf 819738698689216528) (lf 4764917767) (lf 4764917767)) (node (lf 3154468879) (lf 12214403126) (lf 3154468879) (lf 3154468879)) (node (lf 9076798001593970114710) (lf 1153003977105915912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490079)) (node (node (lf 1140957193) (lf 86871619387416) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 698140415009931276) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 118757322850326) (lf 1925351) (lf 1925351)) (lf 3228003)) (node (node (lf 48929945346057) (lf 9371810766343270563868) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 1130511268676403222) (lf 12685058221) (lf 12685058221)) (node (lf 1941613) (lf 8560118003799113007142) (lf 1941613) (lf 1941613)) (lf 864774695835664408)) (node (node (lf 125905692565637) (lf 100062001020968) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 1130533259983028262) (lf 48933166948361) (lf 48933166948361)) (lf 16443580601) (lf 95668451147822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756505152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 7822230229749414133804) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 972885282054144068) (lf 14430150867) (lf 14430150867)) (lf 1720444884026638398)) (node (node (lf 79791760605864921497911300) (lf 864777994168942608) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362412049) (lf 1753160) (lf 4362412049) (lf 4362412049)) (node (lf 1827027) (lf 9002839845076273135624) (lf 1827027) (lf 1827027)) (lf 3359031)) (node (node (lf 117108525670547) (lf 819738701508034584) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719541) (lf 1130537656284774412) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443580645) (lf 118759604551736) (lf 16443580645) (lf 16443580645)) (lf 3211639)) (node (node (lf 972878684850651272) (lf 7084333437505344225310) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 16845946950) (lf 12819226783) (lf 12819226783)) (node (lf 2007157) (lf 1153055659521900632) (lf 2007157) (lf 2007157)) (lf 86866250981406))) (node (node (node (lf 1409359877) (lf 14362894408) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 819750794525327406) (lf 3825541129) (lf 3825541129)) (node (lf 121510599237781) (lf 1130534361642156102) (lf 121510599237781) (lf 121510599237781)) (lf 3547567)) (node (node (lf 24740957888523) (lf 954858784151683088) (lf 24740957888523) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 1130484879457419272) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8523620447) (lf 118756651761676) (lf 8523620447) (lf 8523620447)) (lf 3227973)) (node (node (lf 7822230220957683957892) (lf 139648178307096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 1130531059349127182) (lf 1548467) (lf 1548467)) (node (lf 7449927751) (lf 127557845188696) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 10603790366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 747687708499165220) (lf 1630403) (lf 1630403)) (lf 1684415537855905846) (lf 105564055535656))) (node (node (node (lf 11074183301) (lf 1753283) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (node (lf 135804250415303) (lf 1130537662458789992) (lf 135804250415303) (lf 135804250415303)) (lf 3211543)) (node (node (lf 25840603750407) (lf 116554675683344) (lf 25840603750407) (lf 25840603750407)) (node (lf 1499191) (lf 1130531058946473992) (lf 1499191) (lf 1499191)) (node (lf 827459) (lf 108861583835156) (lf 827459) (lf 827459)) (lf 3391835)) (node (node (lf 118209782210711) (lf 9371720694350722990108) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 1130522263658627092) (lf 4362575917) (lf 4362575917)) (node (lf 1621353597059760200) (lf 1153012775078117412) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 13087014928)) (node (node (lf 1400995) (lf 864786790262095912) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 1130538757407031332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577896665) (lf 819749701120606252))) (node (node (node (lf 11208302727) (lf 83569326358544) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 139650191573046) (lf 7449468943) (lf 7449468943)) (node (lf 48933972287513) (lf 107761266884616) (lf 48933972287513) (lf 48933972287513)) (lf 3227941)) (node (node (lf 14161191059) (lf 83567715876888) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1130493675819008012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315)) (lf 3260777)) (node (node (lf 48932092846101) (lf 963886878959501340) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592311) (lf 1130531059885998102) (lf 4362592311) (lf 4362592311)) (node (lf 15906676909) (lf 1153052357631524902) (lf 15906676909) (lf 15906676909)) (lf 117657945268248)) (node (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1810629) (lf 1130538757541249062) (lf 1810629) (lf 1810629)) (lf 15638143161) (lf 13087653934)))) (node (node (node (node (lf 1335429) (lf 105564055797824) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 9371765739143089799212) (lf 3825541159) (lf 3825541159)) (node (lf 14430134419) (lf 1130533261996294212) (lf 14430134419) (lf 14430134419)) (lf 9408965512754617893054)) (node (node (lf 83572078723204) (lf 100059182333968) (lf 83572078723204) (lf 83572078723204)) (node (lf 92487031301390908245950482) (lf 14363033684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667)) (lf 3211577)) (node (node (lf 117108525703317) (lf 963875883574624280) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526455) (lf 738675560569667598) (lf 12953526455) (lf 12953526455)) (node (lf 15906676933) (lf 17181376568) (lf 15906676933) (lf 15906676933)) (lf 3309943)) (node (node (lf 1302683) (lf 810734799177547806) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 15570526312) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852433461) (lf 10603487262))) (node (node (node (lf 2483134469) (lf 139646433034307) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 864786792409727022) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 140750777180230) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 9887652990688889487364) (lf 98962489376784) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 99517816152213) (lf 738675560167014408) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587351) (lf 81373390077966) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 30238650327059) (lf 86871887822876) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 140754333843470) (lf 1564851) (lf 1564851)) (node (lf 6912794663) (lf 17181638744) (lf 6912794663) (lf 6912794663)) (lf 83567380201488)) (node (node (lf 10551960982613777399822) (lf 14362591262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953868501719538221060) (lf 1130511269615927332) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 17114783959) (lf 116561319460904))) (node (node (node (lf 1006706695) (lf 1597536) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 1144013269854912564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116164759) (lf 1130537662727225452) (lf 135804116164759) (lf 135804116164759)) (lf 3375389)) (node (node (lf 11745222795) (lf 786448) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 1098963530357309448) (lf 65424767508503) (lf 65424767508503)) (node (lf 876611) (lf 130851816718356) (lf 876611) (lf 876611)) (lf 3375457)) (node (node (lf 7896026205551489900690) (lf 9371729701549977747484) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074909) (lf 1071941933398343700) (lf 4094074909) (lf 4094074909)) (node (lf 1621353597059530792) (lf 7305793448880598712356) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 1597456)) (node (node (lf 29139809902597) (lf 11677319208) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035945575395639430) (lf 1130504672680280102) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17249001657) (lf 94568939520044))) (node (node (node (lf 13355835527) (lf 85764591550480) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 1144019866924679232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564384981) (lf 135249057988616) (lf 14564384981) (lf 14564384981)) (lf 3162407)) (node (node (lf 1220629) (lf 10200875032) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1130511268005314572) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 3244397)) (node (node (lf 84122774184073) (lf 1144031963566293020) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 1130537656955863062) (lf 4228309023) (lf 4228309023)) (node (lf 69826438291503) (lf 9002902921859335503928) (lf 69826438291503) (lf 69826438291503)) (lf 1143997876692082712)) (node (node (lf 30239724216359) (lf 14227767336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810573) (lf 891813891691561016) (lf 1810573) (lf 1810573)) (lf 1153056760108089528) (lf 98960878886964)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 11543314476) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327403610133) (lf 1130538759554515012) (lf 64327403610133) (lf 64327403610133)) (lf 3187075)) (node (node (lf 10201669766) (lf 783720896249823248) (lf 10201669766) (lf 10201669766)) (node (lf 12282388627) (lf 1753184) (lf 12282388627) (lf 12282388627)) (node (lf 6510321693) (lf 9002902895471056437256) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 99516339626117) (lf 954846689523990552) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 828747553117241358) (lf 12416622745) (lf 12416622745)) (node (lf 15369543845) (lf 134153572876356) (lf 15369543845) (lf 15369543845)) (lf 3219847)) (node (node (lf 10478164998020038606868) (lf 819741998432305182) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922748) (lf 15973179502) (lf 140750441922748) (lf 140750441922748)) (lf 16443547861) (lf 94568939094056))) (node (node (node (lf 4630814725) (lf 116561319559252) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 1144009971320029230) (lf 11611234443) (lf 11611234443)) (node (lf 9002984002601856041108) (lf 1071975468972752984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 95118293049477) (lf 100062001020944) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915996881045) (lf 828747552714588168) (lf 103915996881045) (lf 103915996881045)) (node (lf 17114587295) (lf 17181032462) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 118207768879251) (lf 954848888546983964) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 738675560972320788) (lf 1466539) (lf 1466539)) (node (lf 15638257831) (lf 135255768875116) (lf 15638257831) (lf 15638257831)) (lf 94568939094032)) (node (node (lf 999903581552459918) (lf 783720896249823272) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15369674949) (lf 1130522264732368932) (lf 15369674949) (lf 15369674949)) (lf 16577650871) (lf 1335336))) (node (node (node (lf 1543626759) (lf 711652306021711888) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 12080382004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191327264458147414166) (lf 7969624018563054534664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522845)) (node (node (lf 783713206178758790) (lf 702645111196188696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 140747891343368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 1153011674492731412) (lf 1925349) (lf 1925349)) (lf 3490145)) (node (node (lf 13745439023113) (lf 100066027552796) (lf 13745439023113) (lf 13745439023113)) (node (lf 499741) (lf 10066550806) (lf 499741) (lf 499741)) (node (lf 7315742763) (lf 1153040262869221412) (lf 7315742763) (lf 7315742763)) (lf 107212584583192)) (node (node (lf 88255274414891845003001860) (lf 12080021544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 1130522264866586662) (lf 57730333745223) (lf 57730333745223)) (lf 17248985321) (lf 1144008871808360492))) (node (node (node (lf 7305658333200028598407) (lf 954848888546885648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362461229) (lf 14362869824) (lf 4362461229) (lf 4362461229)) (node (lf 119311374647448) (lf 7231871349203642138632) (lf 119311374647448) (lf 119311374647448)) (lf 3326247)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 1130522263121756172) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149)) (lf 3244399)) (node (node (lf 119307280507017) (lf 783713199668396062) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 16845684774) (lf 8523341855) (lf 8523341855)) (node (lf 16040943791) (lf 1153055657374416952) (lf 16040943791) (lf 16040943791)) (lf 878307490923020316)) (node (node (lf 88859811120685952352403462) (lf 786472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137633420) (lf 1044936279022436408) (lf 129757137633420) (lf 129757137633420)) (lf 2056427) (lf 107214464090164))))))
set_option maxRecDepth 524288 in
private def p20518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec744442b88561262753c3af00f6116c1eb46e58af2136c37e871f0dc93a96253843c9c1f0dcc387c4af1c1d194e2df8e96801714b42ae85ad0e1e1c6438f869f0dca194c26d800b02711bd638f86f49c63011c2888e3108fa0272751c50708421662389c2d51c360252321c71d0c851bfe38986fe9d4309442818e8c8cef19dc1484e9f8a2239f62198e7c8d331cbc34c832a9cef071410c8e769d3b1a7c32943cb8c721a7c36083a707953a6e1698e7a9d33060c7494e97839a376a74ac5bf05e5110e0bb809c887f10fc24484429d27010c04e4e498b7e118a1e2c3ad07891aee1e680d30c8e1aea356c4a903511a0e356871f00d2392233bc6830ced193638e864c9d230b5c2d644d189a21334747c2d303f939d673a8090812b071404a4e8d8aba15aa745c2bd02553a2629e8df687f70fec24c445388a61262743c52f07993a1602e83cc8e1b01741e746b38e3e1b9426d420b839a082a313c6270d651c162d687050e3a1c32724c6b91c8d025629a8e488127024c00080949d070b941054e0182f2380273ec3ad1cf93a0629b8e369c7b19643314245848a0d222d7ce3d0d5916ae2d784d30b5539fe019848e9cfb01441e24e7b838a14dc0fe4e798a7e380a73bc26b03f539d631c869f0d82391a1e7c3a7079d39ce1c984bf03791bce379867e8ca30b4c1558e1b0ca111362268449093139c62aa8e2d0dd51c8e13681fa891f0e94283841b077511961d7872288c7118c24784649cdf103c2304e6d883a0eea28dc51b086238c26d3c3ad1b4d39ae16d86508de71a7c3798550879f14cc1e74e699cb601743788e25812218de36a863685eb05fc71242f385e60cdc17a4e2183863882328c1c50ca1399e33d86478e26191a732c0150022054a328c52b00ca07f2166c7010ca1055e2db85b902ad0b26166832f0591398e0c984af06fe183433381b49bb701f46ed4de3828612e4230415b8722378a0abc15b003a055a730ce611cc633d41148d109cc708b411a8cf09cc331d4636822b18d1397e6a28cfb055a337272ec0ed024d36ae01180bb1b55396e29485549cb3147c0f94e57885a126272ac0d50051394e076815489bf137426f85869ca31a7c3794e4f8a5601a430fc5550c3e1baa0eec1c3006e094c0ee4e4d814a037a725c4b5093136ee0cb8dbb0931379e1c18de68d3b0cac354869c8d271c6c34941bf871e06fa0d6c19503591046208858c8e0f1c7c383423f839e08fc0144e3780ba38da724c2d503f91ade1c1839a8c3f187c35b83cc9c8f14dc1e6c3a707991c2638087089c8b0a641a44e43839a150c27a4e419b4a18c271fc08f0cdb19b471ec71f0c651a1e38986869c77154c0fd8e399b4a1baa341c71d0d0538de1d383cd011e1adc38e86309c6b08f413b4e3388461c9c363c71b0d8d38c61d68723808e0f12315c7230c561b6426243b9874a0ee21e4c3a7079138be3358e2d8e3a1ada715ce2b1a06083c67a4e2b844e086c6774e2985aa278a713c1c303b9389603680989c4718fc3374e21854e13fc01d81de9c3f13f41f285549c3b071403282d303f6386e18686770e3a1a52053c23d014e037a70cc0ed0251385e0a184b9038138562fd84b70b8e184a709c19306ee04d40da46158dbe1b8435241bd832e06f21d1c3870c2904c60c884c5083e067a095c12b002a04c21d0c1cb008a147415d81f081430e8c19683a0813f0284008809e9c23105c202845e9c1f131c706c60f1c171cb436b46558e361952704c3910c2d381e289855a841307341044e03839a380a6fbc3af1bed38160e685490411380e171820a8d9737e434b46238c461b2c23a4e0181da056230bc5fb0c2d08160e682049bff0eb40e5805300511c2e20784988c931c7c32446fb8e3a1bea313c6270e1537f6200845509312cd659a8b33093137ee36a86b29bf31c7c3364df788a20f5a33ac41d123d18a631486748153066c0544df58e021b2a6f5c405080609ea317c669098e18bc37146619bd619826f9c57304f508362fd820d0a86151c30b4df18a8e082a6f7c1cd041903c607881529bdb03b40a94deb8e5e1b5a6f4c121021e00a208dc10b023600a26f3c23d04f506ae25481aa9bcb129c21d41bf897a065c06e81be9ba706546e94de38bf612ec2c286149bc307342a4820c9bbf1abc31fc7130c7d192e08286b10e02192a37bc7130ded377638f86ac9bb715241054dd98dee1c4c3574dd78cb21b626eacd9d0db1374e25583650359374635986d50ce51b2623a86ad0e3e1b2232ec4ab0cb9373e356871f0dd93736346871b0e4d372e11e82788c5b18b43944dc98156159c6df499f86fe267a6e3c1250782110a6e2c36307350c6e18d8d969b8703040d64dc1839e07441a44dbf847a09726d6cdad072d36f635186598e4a19626ddc0f3037936e61d884989b6f030c0f1825e9b6b03dc2c7843c9b670a646d8c23d06ce0d226d7c191094a067a6d6cd9d0d4536ae0d681a906d204b26d4c4a50c05369e28d83c49b4b1c7433b46a78c5e1a9a6d1c0ed005136860cb81be9b3f103c21e4d9d8e4a1c8a6cdc6a11b331cbc33046678e661b84333472d8e5e1cb26cbc361073536561b382588cbb0654062836b035918b6316865c8357065408b81aa9b2706540d544cb8322127c1a8819e8993064c2588371036912062658481099136462b283450931) (ReplayFast.packedGroup 6 0xd642cb86029ed30a6416345178a2e0f12340c6810e513d9e08e843c85670d6415986029ecb150c1034413882603d27b1c32107353d8628c81f09ebf04541634f4d86c63d327aec40f08bd0b7e2c782c683ef07dc16f4f5b864202827acc619073d3d5e1c0831707393d5633381b69ea703f40cf42b39b9a0aca7a8c5731466031c6f34f4f8246364a7a6c383073d3d2e0fa82789e93011404e4f47809e07aa7a2c1330b4e0bc273ac05b07c239d27a1c50b1e0d394e0bb8e528d9305bc20e803d0d920eea7a0c5131e7f01140f746cb9e260aa43654f3d80ae039404541a5809204bc0ca81a50931368e0398da29e7714dc0fd4f399e0e039c71f40938c6e024a79bc03101ce38fc7924f3581ce024a799c5391c0d39b62108e6c84eb01d413a4f318a561552797c02f07ce3bca153c2a703b13cb629c855a9e3f147c78f4f2b844a1424156808b0cdb19b40ef4f17809e3c5a794c4b91b413c9e027851d058207c2792c4ff1e0d3bd631b8ef49e4714a41f1803109fe3c7277bc4ff0a4a3bdc7834eb3805a015c7594f2181da0ae40964f1f80a60f1278ece51011d112e225844509313c6e139842e9e33014c775443780a210da391c5310e453c5e2898f15857207c2789c2a91e25181e39586069e2714240ef4f11854e276a787c50b07713c3614c82f08d971b2c1864f0b9c8207ea784c0791dd51cbe030872e9e0f00dc1268e269e0b00f415381de9e07011417a41fd80ca0b4c0fe472f8146038c3974e7187b6019c7384f018a3a07c277fc29907120bc2243c48708c136fe1b38dbe9dfb04fc07a4efb808a01bc7754ef98a2607ba77bcdf90dda154a77ac6f10999392e2078e4a8c531ad431481de9de710741dd4ef19d5619aa777c5a3087d3bb611383e50a16389c6e883ba9dd714fc2898ee9841608240f88db303dd3b9e28f81f09dcb0ce412e4ee38a3e07ba770ced30c47188c35e4edf80e2026a76ec04701353b6e17b82f305a6279276cc11506d212ac6c94ed78aa61bb46ee83b89dab14ac6c8442f8a5608840fd43b7807a0eda13ac2750e3910ae217842a9da7019c1e64315862a0e6a768c4c50c421b62377c5ad0d9a1bba6e7cdcf09993b3e376854e9d9b1bfc13785789d97373c2a74ec9870a0e7a6efc503014600e412880b71bbe0ee2763c65909953abe27c854e9d1f01947474eab9c5a391a738c529079a13f47384e9b897e368273bc4fb0aa939b628383ba9b4f09ac0fd472f84d61cba6a9c071013935261b28d928e3f010404d455980de026a2abc71f1aa6086c6a444cd8ab213342ab4437886e369a734c0710e05399e25f81c09c772ee45dd84989b8f12f40dd4dc380c209ac29581fa9b2313f42a943b7883a0eda392c0630e49352e71683c88e4b391c29b826b0e491cbe0698e6703f51c96360867f03f51c7e11882171a951c762a182088e3712f41c98da08e2b15241eb47038a7a0f5a098c49f02611c061f18e688dd314ac71d40958a560252106c1cd04191b9e2ff8d908dc30f7c75546df80ae3aba36ac05b1ced134603284d08da701a474d46d1894e371a0cfc191033d06c60c981b0836f064c0db46cf8956370a0edc1c303b507860e181e083b3070c0ec41df8386077a0d0c19103410ed61d283b4876f0e941db43bd874a0ef20dac193036906ce0c981b283ff07140ff41f9838a07e20fdc1c503f50f461d383d08d530f9473646698d5219a232fc6a90cbd1a0637086808d3f1b8436f46398d3e18e2312c6d50c491afe36a86be8c831b5432046c38e061b0a346c71b0d191886392862086571c94195468b8e5e1a2a347c72f0d1d1b363808714852f1c7c14b463d8e3e18f230ec71d0c39136e37484da8d371b9c26d44858da61212345c6cd09091a0636884848c431b3c242432b8d360caa14bc68b052d08ee340823a801f1884007461d8c3a003a312c625001d1ab60ca86ac9d0f018c7434ec5830a027a73dc0691cf51c361f0870c9cb3072c72c44118bfa10420eec50503b9391e0348e469c2f065c70b4e2184563882761c3831b890e8e2fd83a29c0701e47014df780f637da760c53f1c0d03d60cc80f48b1b17f42c646118bf61842309c5fb0c25081e0e68206834f06540d341a9832a06a20d7c195035d07ce0e581f283e3072c0f841ed839607b20f7c1cb03dd15962ff856487af0ebc1eb42a383a20a8a0f5c1cb03d506ee0cb81ba8383065c0e041b9832e06e26d4c35f1b510bae03c82ea9d5312ec7544ea78a8a3a9a73cc0791cf138561c68e149bc301f46f04ebf867e0ce41774ebd827a00a271cc3e51c710986036817d0139096e12d833104c139b601e8e6c9c77086c71d4db3871236ca75dc06f1d0519fe34f867e9d1f087c7474eb98306010c6f84e3b838a09b471d4e09896e382271cc03d1c3e373c7364651843e19426f8c06f0139025610f80951c721552175c1cd05d637c275bc26301a50b960e682e50a8e081a6d5c4ab1b553a0e0e68e829d6b1b64362c7250d89041615281049cdb0e9427e8e6c9caf10d472b43bb874a0eea0fec1c503f93a3e0e2852b1d1d3ace070808e9d6314a41e64ddb839a376a06bc0d700511c8e0e287229bb70b8c6ed4eaf8a5639da756c4fd0a4a154a755c4fb1cb53a0e2a38e829ca318e472885529d5316147044e9383023a4a22cce410115114e22c84529d13)) (q (ReplayFast.packedGroup 6 0x1aa42478aad1e4e2b5a56dce8315b6149c76545558aaa149c2958adb1d062aea2aac03909fa06640ca85551c721bb45568ddd1bf20eec2478f4308322b5c55b82bd009e04ba578c4fd033206541188b170aaa38e437686f11bba37e431b8af1154a2ab401c8f430776123c55b841915ae013c160812e962f08c458b86ed09992c5e2958529046206640cd8ddd1bf21aa426686f10c6e2bc45528ac715762ab47a181cd156e013c1d7802895e300cc0b88f351f512b362b08e4282ab06640cb845102a9283e0f182568dcf017411486e68f970874373c171012107b628e81ec8d1308cc7d740f981f22e6a342c05902be022a165c0a301c602da07cc7cb01f22f945594291971a0f6c5cb40f995d21a243e5802b01ce0b2c14880f90386102459641c380ba13e411983e30a523c7207cc05d074e039c128802b01461a143738c1300a601445e08b51038608940ee866b0cde19cc30e863f0c6e02d407c808a8dcf039c1ee8dde8d0b13e411983e30a52394475942918056100c0738251184e08cc37386330cf21a1414882631f7a01445a48409164a370c79e8bdb02be05ac2a18def16d223f61718bf68dcf13e40cc8493091a125c0cd8ddd1bf2077471d8dff18160fa41dc42cb8dce08942828f070ce618dc34487cb0056100c1658f391d6601742048b24859723f411285051e0e19cc31b80e700560b2c02e83dd07c2022c5078c0f00a22d34623816b0bd62fea507c5ef091a283c0b583ff00a217a45ad4a0f8bd2301a165c33304a20d1412e82cb0bd230da165cc3103a60ccc2468341092e308c1f38c0b00a20b2c5a4843d055a107c50748fd844a141478386730c6e19bc31f80e704a200ac05b800701463ce404585df0bce179462383e102e22fdc2058b1e8dcf1b9c128808106660d1412e8b351f62272a373c6890f960664246819b0dce2c6c13a8b17014608bc073825100562ee4319863d016d1b9e34482511d8214e41058333068a09742498497176639e47418b610bde2ef42308167063223f2344c48d0f96124c24b86e7068a0cec7d982790d122b341128233045e2bc41ff4fab8df237ec1dc4af1802e00641a0849700a62f047df8bb2959b1a241a2833b1f6609e42468493092e1b9c3e5801700320d047d58fbd07662bc41138223159a2afc7dfc53f0a223a0c27a85e70b193ef624683fe97cb12345f246898f9600ac3448fbd15e2093c2828e270cde1bdc7df8ad3008e30627dfcaf10a0a093c7464fbd891a0ecc1ff4bc9808a2de259fcdf90d092bc65788053008e2ada578cac3008a2ed2344c34506763ecc13c82630f9600ac59a8af10d121414713866b0cde1bec3438291068a0cec13180e7161237ac2ae85790a5e2be2344c02b15e22bb45e480e705221a1434486f50c7a18dc7508bb500a22cfc7de808b000e02da7dec199032e05740b5815f17662d847ddc2e302a53ece59a8fab1f663eec199834504ba2bc44e54bb981ce00ac249848d092e2ee40478f3500ba01640b88e3b16c23a245de4bb981ce00ac249848d092e2ee479e808b162e01742028e3a977305ac0b88165167e2ef45b080511d122ed41ee8bb89f772adc7d88233041214fc5e04fb39f562cd47d98fb1044a089c104853f15993ece7d98b35173e1574578850503ba19bc37b856a9f6b12c47ca4fb39f562cd45788aed154a0894199834504ba272a7d5c48d0f962f9602383fe978b09bc0718290966b12340cd8199163737fc1ff4b05889e0bc23e5c333068a09747dc87ca95e32cd47d58b048f972f94199834504ba066419d848d03360ffc1d68029039a09e477c8b1b0f962cd45788b04966b09341288bc496372c6c137826b17d12c6e249848d092e2c6c1368b349df3066c0cb80de97cb0ccc1a2825d1f720cec199834504ba3ed4204827717ca0664246819b15e23be47d94af195e22b84576826b049e1f2a77ccbe504a20ccc1a2825d17ca1e7c7da819903363be412887db0fb200a27dcc19903363ee277ccaf1041e086c5768ef916013ee60f781cb09c600a27dbc371072d3ec67d8820f044a2aea7d8cbaf04322ada5f2c333068a09747da819903362c145f28fb10052072c5e2824d041e1e7a7d8c48d1f613ed60cc848d033607347d9c0291f630eb41ff4faf8a5238da7d6cdf90dda15423e5c19903361f2c3e380289f57093c5764fa981223cf402e8ae1080a2be2311c623079d07b615d81ec9ddf127c7a94125824a3bba7d3c149029a00a27d2c4af0322127c3104fa3871612e40a781bc9f4312e40a181ba9f3f12e40a181bc9f3b127c0594f9b893e02cc6eb84c49f33127c0598f979bae131a7cac1b71f2719842624f8188f23e027c8c72d1b320dfc7bc81b70ae6031c2064f8f896a1032731c5a70266398a059c35b016606824d5c4af096226aa7c6c11505913e2e25a83d508193e261c88f878b6e12dc3094f85896a04fc23d84608d5b045c3564f838b6e3aa27bdc5c71ef53e0608b843a9e9708dc7a54f7f8a8e081a7bec04301353dc61908f708e4f01d41024427884e1c9a7bdc14705e13de61bf84b30c1d3dde28c81ee85bf03dc16f4f7587060c6a6f9c2e300f237b26e6c0c71be50e7618e839c874712ec1d1469186561a4416e42b19b9a0ac27b9c61902b53dc61b2839c9edf165c15944278d8e109a7b6c3730c190c561c083149ed7) (q (ReplayFast.packedGroup 6 0x23f625281a08b6b16042da861090f716dc30848658726399a38ec3ef0931145628a8acc8e0300c427f8700885f016c217470b80de38c2232ce69096a144423284a70e151b56288807d078a1c0c0bbc4a71c95056603680ed02ee0562314c50b007e39b415686288ceb00fc2858e268ac315840b58e250ce5187e0b686748ac3142c78245558aaa219407f887a8aab040c080885c8927039404740d381a60fe45cd434589fa0ee2172c5370da9034e06981551139077e6ea860481a72e6c1a288fd155a077c12a80f900fa0d1447e81df04aa03e4556807501a5077e11982251781034e47e8493081a15841a28341092e2ab40ef8233044a309c5968bc100ba039428c825501f22c040108011005a028c72181f103de0aec123858d05ca098c06986450c7a0b2a0efc23303bd0d161a2853b0d110d161a2871d0c3e095455980f900f22aa42aa80f900f6124c039840c868b0d1438e8ab30a7e2aa42f58ae0868b187c12a80f9002214340f8871d15662adc2f5855506262b841a2833b00ea09ec1034ab78a1a187c12a80f9002207c4010871d1566072c1a2833b0682125c1788aa900ea081c13d856109ea16742c64aa984322aa212ac04b04a9187e38e861f156e1c741118adf157d187e112861f0bd62f422bdc6ff0af52b7e2f58ade95773adc56346278c4e3a8a47ec71d1565095628c825503dd1c765788b7d00de2aec07c871d11f92bc655d821717012aee55d871f01f12aee035806f00e22aec2498af095eb010404e471d84aa1c72578c55508192bb62f782c695d30864135816505a63cf472081f88c8706640cd81cd00fa00a230ec50b007e38fc71341fb857210f2068c1c50c8636940fd81f901a2135409b861c95cf12cc0db4ae3894a0d7c3024ae184322fc2569cd9b072d2b1e03e8e0495772e5c10d8b7c955b08641198be0955308bc5ea4555803e008429c85548cef09b433b8722954b0bb410b82d3139927162db845c8667059c73a415581f22ba407180e7162a01ac55940f981f20fc40aa4291807e142c5528f4282ab2b1c199834502aa2aec0228257155a2aa45e48ae9170e093415e866f0d0e27141488403080a2e7c5e28b14958f055455d8045155a089c5bc4ac385222e1a55dc09b02a92ab65cb8aa981f20d14249833b0a1a156c29c853f0a7a09e477c840c954b37441dc48fd96f2088c5c0471d808a3ee236fc2191d0115562868341092e158427a85e70bb6163222cc05b08b21c8a0efc22f17fd05560aa8b970aaa077c24986df0a7a103236fc0f90d1314342ad455586660d142aa825703be0cec76082791df1193613f88a68c3f08941178bb28aab03e4286857109ce156a246ce23016d077e07c856103be12342868570891b05545cb41df82aa2e5c29c80f906660d1412b85190ab5055607c815503be0fc4201848d07d20f8c2aa448d958e0f6c56141df82aa03e40ef861f07d20f8c571848d0c9a0fc460c464d880a08cc1f88bb5164209347928b3f178912361198493091a125c71d8c2d09fe3c942928fac8c3f077c5528ad3156e149427f82271f5a3c920efc155068a066419d819b1bfe077c5698ac307b62b1c2028aa904f609bc4eb821b1c0a2aea0efc19b033237fc11983e907c6302c2028c19068a0cec13d8b2104de275a0aacab30466187c344802d01ce1c740aa8faf11f9055638e8ab303be187c344819b033237fc0e583af0052013c0738233068a0cec2028deb02aa18c431b8da50c9a1bc45568ae71666015c36f8be90a9237dc5704ae79d5a28f41378b2095c32ccc5ab8b730dbe03a40af8be902720b3c6f74aad987e3ab46074155805a3cd4759808f02ba2ca402c8155162523f6073802d033606646ff8233032e30b46058ead09fa1bb43788ddd0c6e0eec79a808f0832057402d8059155a2f6c5b48b4902a605ac47e471d9566187c34480e704662b842048403164a028c02b8eb30c62369432186df01a62f6c131871c95c32acc30f868901ce2bc2344c19b033237fc57a8ae10d122c22570c19b033237fc57a82330a4a3ab458b86eb15f238b474246898066100c57c8ae10d112b8e1f88af495c31024570461f956608cc07c861f005a039c5738ae316192b9e294805d15ce023c31b86f11b220fc45da461f84662bb427f8b1715f214a402e861e962f08cc5714b0d8466124c24684971c763cdc77b805b00ae30b45ed827516492bc6016868895cf01747914ae3880a226c570c0e501ce2b8256dc0690dd11aee03186ba857b089c79241df8332066c15e81df154a2b0c6ff8ab7044e3c946fc86ed033606646ff8ab7044e13320efc1df170d15562018c0a83bf08cc0cc8195033637fc2aa8aed09fe00c426686ed0de237e431b81df1f520a940ae816702da2b9c5718ad780a239722aac55501ce066c0cc8dff04663bd40168199032e3cd4047815d02e2059c02d8bb316c23eec5d7455581ce00b4119824d1e4a3cdc33780070c7e02da15ec55504663bd42aa823315e2373c119803309fa1aa41dd848f08322e0415e80e71e6a023c0ae8ad700b606545f68e8b16852b5e56b82bd832a2b8c58682bd025605740bc809100b22b9a56bc195032e039c79a808f02ba059c02e8ad71be604ac15e8b7495af2d246ed8b38955b06640ca804f0251155657884fd154a2afc01c8555044e086c55b8abb15b6) (ReplayFast.packedGroup 6 0x16742de42458bfe091213dc57f0b0613d211bc72d046e15cc7bc423786ee064c6cc872d15ce0b640638699046e09ea16cc37909662bf416c81b498ff27fc1458a268a2b145413d4c6998ea31ac10a8c689813103c1fe844097f7105c24c4baf96420da40ca84ab1db21b3c5c08bfb175d0e2e1c58e3097ff06542558db8955b168c2548aac97db12cc1bf8d990e5a370a5eac2c30a3a0b1a5e9c30313d9159614c8564955b048c5074a8380e6054a51bc6191559283e23b8d9e940f0e146d049d5870a365a303c65f0c0d269e06e89a693931254245843a89c339442708c6c934f269c14082851391269e4ea828b140d258e6de8396902f128c40b41418282371a40dc4a306a2205e07f819e8b8b085467e458580d601bc13b45158b06082c13b40dd97aa03740aa83831501138611982191acd0ad610b8c7e853b0d7c6d74203882a16c42ce829c82ab27fc1428a4881bb2f5451b8bed01ba16145ff8a7c81bb05541898bed17aa36c406e8573134e298c751815481bb2fb45ea815501ba28dc11e827b00ea0c7c48c89ed17e2283c041853f0569055606e8bd517da205c40d8a37040617ec270820102a9138651b823d01ba3a0c101c0dd17aa2fb440b881b146e138414c82010406055474289ed03ca302430d8bd289c32fb45ea8a6317da2f545418db1134e12cc1bf80dd103628dc11e83670c362eac74d827b0ae6150c2bf8e8b1ef2171409a873109c2079448c8da704b2258c28a8f8c9d37269c06381b70cc6369c32e896281bb2f545f68a371b963a6c51b823d01b93a8e7458135063e246274dc9a70b0a199c5414e8b950637361bf84b31b9a3de216acd0905aa345a15acab3056936c60df8a36856b2ad463a8db1044e0ad46344a0f86ce2bd45074e8582aa17f42ff84f49d071614754854717e117162e28e429d0311ec2314bed863a2fb2333c37f0ccd39fe2058462990f321c10d8ca69b4f0d7c6d34a0f941e025a5f6cec3146f2f545f68a37050a2f545f689ec9cdb12f4733c1bd00e636825f6c31d17d9397606c81b895832b041188ace98130d9c6044bed97aa0d9c1cd8a3706ce0e6c5f64e099c12321a604c1e50a1e0b125e9cc0918a608ac5e942098a8e082272ac06b1caa025a72cc06b0136395600980de9ca7394c114821d19dd394e635821118d13946728821f043a31d2728cd03046a31aa15bc2b7069135a623d8e229a9f35a464382291a9d04f625e81bd027a3682724c2990b720bba60cc04104ad037606e827682ab36cc60c819b02aa030c01440a780e6029a333c23d04ee372c06385730cce2b9a71fc06f041517162fe85c48ccf199c7bc4aad8b722ab271dc41b1ae938c62df814f05e10b8609a82e09c4b12cc70947279eca37843938f8e9c473dfc6f0820500f2118a704cc7d042a329a4f3c36f06020e5a2b5c6ed0dea15aa487c90f06160c044f3490f921e0bfc47a4e0586a6180a6ffc09f18f137ce2e386169bdf12d438a4de98b460474164413d827a03626efcf1f07fd37662d38ea8841b0e4c25f820c9bab01ac03981869b9f3a5c2314dcd8cce06d26e1cafd1e8a06d26dfc48907fd30fe1b98c3e9b5b3de46e68ae6871f050c1c74dab8c5a23f26d3cd9d0cb2129447e86050156159c6df4c27867e309a104c0750411364623d82f3158e3922623c36703ca16841624be989662fa261fc7210e5630de5788bc09863050475e4c2d80d6026a613c0ab0ace0972611c1e50b420b225adc58f16b5104e09e841281b3036472a40db86f606da06bc0db01ad30660cc829b1b61304e252835f033e18b46d44c0f9bb215aa086c10d023e00a2605cfa70379083610680751d35301e03c8208853b0a742c646278c4e2ca25ffc5b71c1117161b38db11b820a7427a45c18b8a17025fdc10d00512fde147828d13912fc613c827b00ea082a5f6c28513d92fa606681b697cb2b4c7094be197aa2a025edc4bf0726185a5eac28f13fd17062e084f495ff12a457f4bd18b723aa25e4c36f1b592f063538396977b0dc40db456587160d22120c2410ac92c861b48b209773047421f4bb5894a02ca2dec4f50b7a080c1774bb38b221aca2dec5b30b7a13d25d7c3691b252e7e1128f38973700ec795461f87ce187a22cc21908b12ba602d8ae88f97016c3e546e787c21b9a5c3c03f1dd92e060098daa8dab149475746438c861b525bec2870c992dd61c68f7a96e7105c7c24b69881e3e02342c02f0d092d860718dde96b70da47af4b5786ae3d4a153c03b054d2d461138ef6969b016c78d4b49807a3bca5a1c0611b4d0a5e0e482968477071c11d465182c2194257ec4b315f923f61af88fc8b6b12ec2da4b3f80e21c7a59cc03f1e1d2cd60348f3a966712847b54b2d87ce39fa594c03d1cd905e60bc8df2964b01b47294b2189523d3a58fc21b1b852c6e03383ce962f14bc137855d0af11b3e0ca86ce962b0d940d5438f897a0e3a321c3af0c852c4e0298ee28e2b01f438a4b0d80a63962580c37f1b321cb45804b09870a3e7a580c4b315fa06d42d3813308c12bfe6c981ad014a37a257ec37f0c190b7e1af84a50cb236740cf82df1b512be625080ff06be067a578c4b31b321cb40da82d70c190e3e1c780dd03812b8625784c495bf16e41784abf95fe2bf424c499f86f2267a55bc4c51c161832556c4bf0726184a554c5a31ecd)))) (q (q (ReplayFast.packedGroup 6 0x17342ed83051afe174c2ec85db0a2614446af83051ab9357e2ec85110ba6176c2898f2313de3cfc6af89e905f235726afc5d30bb2176c28985110b7e31f41548d5d9af635d4670c3d907ce338263ec5110a26357c6ac8d5d07ce39a463e4f3f9e463cfc4f74f379e463cdc4f789f70b2e3cfe79f89e905f23ce279fc5bf13f53cde2e985d90bb63c8c79b8a791ac63cee6bd846b15013cde2e985d90b9a176c2888f230a263cdc1828d7b07b20f9c6708f398ba617342ed8d7e99c332446aa8d79055a01c47be8ce09e6f3cdc53c83051ae93cde2cb8d73060a358e17d8d5794fe16fc5324d519aae0f9c74b8d510426358a795cc890836323a705c4b1098e382c57e4d71952a16dc5474d5787ce0f846b882291aad353e6a78c7d042232426a7cd4f19321c541ec8ca09e4b2494496846b12453c8e2e985db01413c76616840c9dfb129c21c4ea78446357a6e8cefd13e9319e633817107ce35d2633cc9919220f640b48ca11d4e319a6c7cd5f1b1e35ec01f8f131ba20ef277ec8f7010a22726aecd5d07b23562157c385055d3bbe1c0831707353b6e09a8377139d394e0cb8176884f2ccc2cb84269c930d5c0cf4b8186263922380c22d0e011b9e01886e6882706545c0410b8216104a706c3571ddd034602f80d09bd312cc7c84a7182663b6a489cde914e211b44894de988e211ac48a4a2d86f228b26c5c4af1c1a13126c3cd8708e211b44f84d8791e211ac4774cf19ca631b41128cf09b030d743014ca986b606824c4c4af096226220efc1df09890a6e18f8de88213042414d42b5856a358c10c8c88856b08bc15a49b9895e12c44dc4ca3893a13121bac0cd06e9036e06680da992b12d422f46618cc2131a2a4c54909e931862588f9698bb1b64263495198ba31840738ca890d72544435497d910a32544be8ca298bf038c0728c5e8e67228c3994a7794ee11ac53d4c9b866e0cb41624ac181de04a24c5c1cb1315232e1bf89d88acb065c2b2486b919621aa3d8cac1045e08cc60047a58f621e94143873c956f18bc4f64885910a361c1ee8d8a9317073c12c497d87b6326a442c3e307d2360206fc98b110a0a3c06f488592fa221251ac28f051a271a4a8c47108d621b24a4c56701a50a6e20b829a928b25444a4828712892546146828112a11ebe3cf828d0f5d27ae2578ab693a30d4c7db48c58266273a0d9c4b10c5e06ca160c5191e7d0a6e14d8efc81bf221c144898a80272c4c21d82c108710046009801101bd226e44d88c5051e0a1451a48c5918a0a0c456489b9136274414389ea9e3712ec5ed83931d4e06f2787c2f7072d317607280e318b93bde0388a01808a026a330c6610369273e2588f930369270e08c810901b1260e084811901ad25f6146897c9133193444c48a38d3e131a44cc983114622644e149839402273c14588aa8c9b26fc32648899112260c143828f12fd2226444888f050622124c1c98f050a260a759c4b106e23a2e2638661036d262e4c1898b0516223a6cbc21b16690dd61bd8fb483ef0dd40fb489984fa0a0444c489f89620dc47ca489586160c0444b464d8c9a227c1448894937f0a34143828f137d232e23688ca87db11c404283ec91470a1413e88a298ff0074008812e8b37166c6cb4c0b82aa235a5b4c4a916d1158601985609507008c5414be1817e044c0d3415582aa2f82578c17d0379055663f8155070e3aca011c023003a037a333c4ab02263bda157c4b91815055655180dd14be05545f0402b80560d120aacc7f06c605544ff83211eae345c17d8a6c82ab27fc496830918fe0d8c0aa823d07063d5c536829506f20abc4bc8ec913762bc433381350cca07d47454be986fa2fa2782c4b91cdd39461c48e509df3013c12b4b01896a2c0277bc0c103513bd61a986049de716c420a845c84cb099416e414181b205040144ec986ca3b22170c29505fa0b8275bc013004604b2745c69305b9162e1c684bb0b1615f430b45c18b6e3ada2c5c4bb09ea17042c086168547162c20b82a29b3f0e0c1b18d9e934f0dfc4d3458d8baa17842c64da79b321cb46d342b38b2e128408082b2855f03f41574daf9b5e36a407b8e8a9ddb377c12f4ee79b8618b4599473586be1cd24b1c30712c62d5a39ac7310e6a2f066e48bc09dc710240dc4ebd870a3d8a75bc4771cdd0abe1ab84a5055e36ba759c363073d3abe2e38ea89be70e346f94ea38a7a13d22dcc38d0b723a6e30c86129d17163c5074dc986be3722742c51303e110462cd84109d0701140f84e519b321cb45f6833f1b4d367e11e8d9f0e62198c6d34d918b7e051c6c84e318a26096a6e4c6591b3a36bc1558da89b870d5c2518103033d36c625281031edd36b61b783969b3f0d7c25286591b3a367a6d3c37f1b591a360218126855f196c32f868d0e560abc30281d30ace09626cfc8fd1b9218126cdc0531dcd005600a801d012d365e2cf84f48c0f12941af860711f9359e0258f008b8b17146884bf787620eb421c4bd3809e3862578c92d1c4a2a8a2cece190b392b9e259837f0369298e1bf8af093db0dfc5734919894e0ffa06ec0dd063a24624d3c3971b36389248cc9a701bb03744f6490f921e298c5e98918934f269c50dc3610d6d27b65fb8a1b051627b208fc11f03d20b2267ecf7906fe12cc7aa459d85862f540f745838a3215c22bfc2990b42) (q (ReplayFast.packedGroup 6 0x23320fdc41b150d07060fd84311b363c7c0e083b306363a7c5c78ab507c22e52218c1c107662e3c55a83dd17110c6e19a848b068612542d18aed087907ee0fd8b9884ef356c56483db158907ee1d981c1171e0f8c55a41c18766011450081fb1d0a366c7808277185230cc6a8809f00de33840368b6b17ba01ac5938491067a0d0c0ae818503062fe40e08b4a84ef07ec6cd80451d0a2804035806d00de027c5c4833d068e09dc1ed83d9165e2f8c61d826b030a10c20e0c2ab038107ee04f8a0100d6124401083b30bfe17f40e5831b03f630a4289844f09e907ee500806d07662dac0378bdd00d62c9c0ae82a509220cf41a18ce103822fe40c281fa8383070417b821f05a60bb444b8981019a387218dca0102ba0a94036806f06360f7c1ed853905ee151423a833506862db428d8b668a8b0cd41a18bdf17b2146e0c1851a88eb0b4c10f84748a730cd41a181fb030a060c5fa851b8a360b1a0fdc3b3091612546a88d571e3e0e840fd431b940201ac24883b306362e64227c539081910c65b78be3067a0d0c5528c0086370cf41a38a0100d601bc13b80210bfe17f40e584f503ca0c6c44c43b387663bdc2a243b3876617242188c150b92072c28f854917c62c4c10c867688630ecc1f58aab04660cd41a181cb089e2c4c28f8d9b19de3c7c12385490a4615042b586ef1882355421882c70bda3162377ccef0a46154458982470dda1bac37a8da5169a3a341f88d6a8ad72f9c5f5855d0ad63562227cc11156230745688bd91d2e1c541678403089e306c60f85250aa216243774ad18a56100c60d85510dd636945a6840516452aae1d98aab18223244558c5e118412aae6cd8f1f0b46353a2a2c3b3158a136e6af8b128767072c2fe85ff075e0ecc27a85230a9235741f484fd1dee2af42028aab04360f5e3798b1e876735741f283e903d7147428c84fd074a0cf41a1840503d6015403d807d00e22ac455e8acb15a22b64555852b08062b542ae827303fe2b742ee82ed0a8907fe0e2858905b6136c33f81fe83d714641d9848b03d6012c1ff41eb89ba101428c83d7156a0ebc1a3833503962cfc04e80a904ba00a408481ea9abb2e642e4c1cb0a2635722a2c5fd0bf615142e44b059d2e2c1438a4d6b880a2cc22a4c5ff0bfa0ebc2a443cb879602426b3c04f1e41358e1ed8b289abf0d1c19a8d5e9a9f13e427d8d4e9abf0fcc1f8825c8cef19dc1f98b028cef33bc2a08c4d048e016c07386769abb17fc2fe83af1d452f9e5ec83f117cd172622785c89ab70f8c1f48c0c9ab313e42a84d5797fa0f7c5fc4d558a3e39f26a9c5bb08b935466a883db07be30426a8cc2507ca30326a7c3f118ad33be2ff85fd03960eb428f84f499c314a42958bdc96572f7c58f8b2a993f30a460a83dd159d324627e84fb1839323e1278e2698fb01bc5004c6789fa0f6c72d4a9786ca069a526c5330b5927be03383d08e67229c44e828911911c1e634822d044233ba34bce4b0e291a5657086151b5919ee35186a50cb2367434f8131826236a233ac3871d35180601985030775078601d850903c1110e15d8d66861b01b4021844283af0b4c186869503ae369426841d78d2e1a543838da503ad173626985988a1b2d0c165863f0cf511d670d8e7a88df048c29d855a860b059c23a430380b6086404742c980723eac7504211849e076a0ebc59909a607f2092c24f0ce9048e7918123024a27d453a82ff0a1904962e985111a46048c2ed85130b9a075c16485d30a220494181830507b20f9c20d846f193e31ec6a782110b7e3a5c642446f9efa01bc0388d6b0422356a182c3030246174c2ec85131d4d0c0e09283030ba6176469b430388d627fa092c1d70a260c1409289f705361802092c5131e46075c091812505fe11bc534829b060511be2e985d9024616fc1118c7c860b144c79181d702460494182829b13ee0bfc53485bf152d0c162e985d90b9a176c2898f2303ae048c09284f7060a0c0c14c8c471b1e0c2c14488fe860b0bfc18088f6860727a41858910824b27bc53c829b12360c0c6ab412383ae174c2ec85db0a2614447918d7b1aea048c2378f3b14f20a6c09283048247174c2e685db0a2217647918d7b14ea048c5458e3b1afd11be0eb85cd0bb6144c16485d30a2217646bd812308de04646ba83d907ce35e476f8c9088df1ccc23789251aea319c021830488df11bc49485bf1aa23cac02183051ae91cce4fb846f11ed180647b847113fd048e2ec851103ae04942e685db0a260b24091829b0ba635ec6ba8353059203dc182896b0a1a36b46de829c8a1b299c2df8a8e860b0f641f38d791aa632420ebcf2303ae293c4ef83050bb2144430081d714aa174c2ed850d1af635d41ec83e71af2324459f89188c03075c4ef8f23149e174c2ec85db0a22296430083051c7635ea300c1d713be3c8c5278f39060b0bfc52685bf14b5075e2e985d90b9a176c289850d0a223c8c64789f514ea0c140eb8a8b0b2e35fa0ebc3051afe10641828d7b1ab233843008d5503ae123c3588df50b4e35c423984af0e663db2670c3051af9323e2e985d90b9a176c28685111e463cdc6af8d5d191e174c2ed85130a2217646ac8d6319c235ea6b1c5d30bb23c8c17d82a914ca16fc63e4d599aea0aa46ac4c8f9ac635ec6b983d907ce129c6bb8c8f167e0ffa6aecd5f0ba6) (ReplayFast.packedGroup 6 0x6020f6c1c1068e0cd412e81ed161e2ca457282b91e8d04360e0854d0f623ab437586fb00561494003855d021a15e40fdc26304da2b1c55e410d8382001c756802b113a039437586fb0a4a15741a3833d0af210146f5826d158e2c72015c005171d001e00281c103f6303461582550a322bec01c82eb1852001c564804503e20a94015823117f20e8415c8c33021a2d2a015c25515f600e41758c29005630bc0e08ead05831bb46ee83448057001c56482c1048e095457d803905d630a427e81c1068a1abc6ee863f0dda0b2c593827517ba086c798400784aa2bec01c82eb185214640e085fd0466039c0038ead185e00ac5ee83450b5e0c0a015c7b31599001e27e825515f600e40e086ed0de2377431e863700560eec79a808f048e10640ae800700b202d45b5819d01fe2f4c5a542eb84aa2bec0e085ff0b06091c1758ac9060a3b045ee430581ce086402d83030c6618c431e8da505961c8c5938409185d0bae0e080450ab22f744fa8217187217ac5fc41fb838217fc2fe81cb075e17240fd8c151896095428c8b030a9213d401c8be30a461504626826d05d63bdc56742eb8432039c02d8f0b060507ee1a3833d03f604b415dc21b16fd00ae0e0802b1eed07ee0e089f482f70d1c19e812d9bd62b1a086c4fd1652189c6ee84d31d9d00160e0810d000a05ec2948b891c3e1bac7168529079100160868469063607042fe8005025a3054567805d03f6147479389c916a6169430f816d083a0aec0c586231802314410e82eb17c507ee18d812d182a00145678033021a0704627841b165a1aac35886b51c5a37d431c870d060a31445b782eb17c61f2c60085d718a504b6002812d04662b12096c31b021a11a400285fd0f6204b428e8f27057627242d2412d821a001429481c1012a08cc56c409588360ed2002c31b000a3c9c1d08b99025a02541188b44825b0c6c00283a10a362e6204ac1c1063604345cc85290d52352c355400586362e640868469092a122c21c8045038214a46488005183a04b47698b7704c2001404a412d83821ae46ee8b4916b204b404ac23118050016002809503f60f1c2eb821b17e50f1e08681c10a52086c5eb8bd9083610c20fdc00503f62dfc10f8b8283f707ec10d8b6283f701141304095800a32440868469092a122c21c81c103f60f1c20d841f183e2d9c5a3809502fa359a1e3c491078e0434234849508ba122c21c847283f7043423484950a52122c21c81c11da61af436681fb083611d20fdcc1f17b2162416d8a4c800b04342948469092a122c21c81c1000a07ec76986bd0d9a11d420d841f183e2d1c2c48a4d059e0b5c71f8bf509ba088223ac491078e11a424a845d08e7070454341fb89220f1c0868469092a122c21c800508ba01140e0847304c207ec5b34473821a11a424a848b0872001418d85f4800b14a40e08ebb05d600147698474800b151c71f82cf092a0f1c248810d08d20bac22f8ebb0b4e07042fd86b90d7a37741668df50982019c28d841b091e0014239451b84622fd2260c2eb1d7611d61188b6488e72a64239813b093a382a218c1691dc104360e0810d086211d40bd84c118222ff41188c450a5239dc3758e2d1c8e2f7c1758e7116d913060bd8431021a07045d689f50baa08c46024475821a11d45d1810d098113de02e802f02d60242260c5cf174d11d66228c430b963122218c10d174e177408684311889113e3418b288863175c624418193e2165c4ed412d808a0ae40c0801502590ed627e854f0dda37741da43b3892a11744f942ef85922c0a086c10d05de17b45ca42ef821a07a619a833d0bf60e6c30d417385de0874714409597b22fd40348094821b0434299831b0382314c62c8c2109fa153c3758e2d08123ac40318b36821b0c6c08684dd02f605cc29985a7038207a464885f10a9e1bb46ee822118b630846b18b5c8443013c78a41e982f605cc29981c11e4e30845ae84fd007a0eca0b9c17b0b4e15cc18d83c7021a152c29981c1092212540b98c1108ba13f40f4854f0dda1bac6ee8e2d16362db403c82e31c022d3c59485e3188507a60bd8173182213f429981c10922122c24a8bfd03d2095455f803904623b5a0f4c1730b4e0c6c2fa8173038205ec61e86d50dda377460884fd1e4e2d3c01e83b882e717ec30d85ed02e505ee18d8b9882e70cd419e839a821b04340e585fd0bfe13d40e08834821b0c6c218851d0a32138c27b853303820cd424581cb021a312c60b8c570a9e1bb43758ddd1c5a358c58d8e8716aa2dc4598804f02f603b40398029014a2c1c01c83bb083206b470c410d8636147427b8533074e07042ae810d182a30742a785890dda20cc359410d8aba0c6c218851d09c613dc29985a7078e0e9c0e08335092217ec1a184950396113c23381730bda11dc23d8833152a2a2c549860b0942130436c8d9d166629540f481e517aa167450f8d811766104c35c810d00aa0f320b9c1330b4e17ec23b847b0be22a544fa8a8b1526248c17b8e030c1612842608bf318a6316c36d8221084219540b9444f83822a3a218c5330b4e0c6c1e383a70382124424a8c3b1822117427e84310a32147461e8c430aba16242a786ed0dd61acc71681c516362f7c2fa8e0316d910c62ff85fd0396213c27a43b39d960ee218dc5131e5a07041a3833d1d8209e44fa8a3d050a))) (q (ReplayFast.packedGroup 6 0xeb61b983ad0e7212741a98ae10dc61a9c1cb830b0e790eb61d6828d051e1e821d6c019051e13040ca836b075a1e9437186a70db236741b9875f093a0d4c3028533072e159c3d68307097636cc3d443ad893a2b821d1cec70db10d161a68307072d0c561898bec861f186c1a242558452158200cc2550cba0062010c381004107ce1c18dca83df341c6a082731979025e70485870466358200cc01904a902561ad881680430c3c786401983de006404a8bff106a12d423f842e80330c542548b21075a00840f78019012e138c0f983a3106a17b421743ad8bd20eb41d885df0871088e2ab82230b890ebe2f48d4683df0c8400c84e303de13ac3e0855b0042006404d8e60874739843e04315868a20d2164c365062909de28182c8812b11d4248848b012a17a428c409589de138c2b8848b075e008400c83ad07fe167413b8005075a02545db824f0fb5025600283a3075e02542d78c2f177614942b540958a0600146268bc31672093c04a45af804214a428180050ad616bc76b82330e3e2ae22d7c005006600f455c8e991681167600283a3075e0eb46158c55178e305c62582270a5e00fc28583db1dad09de04d827689770d1c25d4587844a083c1138c828b070de438745539932154c650456b89fa00fc1138ed6880f0d8c75e43a38746101a2a9c3db194d130601c877a8977001412c427784ee327a203c4eb09de161c203847510ae11a424086d710b606fc1d78de90f3512b61ad8251034111d62178834878f12a45fb43b586ca0e6a1d1c857004f009c2fd84bf17fe0952013c3430f3612ec23a83870c320e8c2dc8f8708120ed4013874a876b11d430c83b4804f0334010802702a632e43b883c7101111d625684bb0bf611d40ca84c11b7112b63cd8757093a3acc4278f8309590ed61c3815b07690d161d683451a45136e1c3855286870d0c2fd84bb17fe136a2a9c6191ee10d0e23d83428a9f18541cb454b9bae38322a4c5a308fa2ee22a3c59719b115161c98f9e8a830a641c68ade8a77343463683e31a2114e66a6821918f514ce1a989e685db0a64187838105d914761c2839c868b0ebc696834507b634f228dcdd7090114665d68bab1b71141669b8d23083a337227cc6d91b3a2cca26dc0390f01134e1c68b80898312ac23a44ad8f3603343f7448f870a3ca223ac0390efd11ce1c18e34885f10bc23a83df08e613ac27183ad0ab6347223ac3ad08e60ebc68c4473885e0f641f283af068a349a221c505191d11062928d58885f138c275855b075a346c21783db1a5d10be1d78d2488433ad421243c98a6627ba1e3c1350f290ef644283e107d60f9c6c143bb87b20f7c64b4343896e0eea18dc3e519390bbe68d8d2507ba31ca155c4b106ee198212ac0390f0d02562ae8c0e8073095427584e3075e008400c83ad068a2b0c01c8b891a3234741f183df18de346c15582ef09021b6432c8d9d053a36a401a831b02ba06140bf8d0b19ca194467f8ee91c7e33cc16780950d950c6e010801901390bbe01c83ad075e346412a83451a3a0f7c68d83e318de008400c809d075a061468582310f790aae01c83ad075e346412a83451a3a0f7c68d83e318de008400c88fd0cb2197c36c872b1d3202642408da9199a061417782ab1a1500e612a834500420f1c1ee83d907b634bc63a83c91a2200e405588fd1d32196432f8cd30db21cac2408da905560bba01cc255078e0f6c1a283d91a5e0f7463a83c91a22008400c8cb100723a6417a809919a633a40ae80e906861b6424082ef0e9e3b9c18d883e86870d0c6e4864b1b3a0d0c6d4850707790f260108019000d0f1e12a83af068a349c69683e918e20f9469283af004200642f685e11a1a34a404e8e9908fa333c21082310f6d0d1627584e30ab50c6e18d83450bc205521a2c3ad0762129c22083ff01ee159c1a2829c83931b6424041c7838e072419543b58c323e1c3f2431b875a0ec46f2831b07690eee1d783b113890ed62538bf6860b196c363842485df1d3c06e87fe84ab20c418284a5075e0ec412a84c7095a12bc41789c51071095618283ad0db219646ce8255053a36a407b858f087e20ac1a182ee868b18b457143438cb2367414e84211b510c6e2c780f718250c16234883106be0eb424086d90cb2367447e8ae30156159c48c882b102e1dac23d882e85df0eb468d42eb9b562b8a15cc41b083a304a12acd9d0cb20eb46d4829d0b1e03dc20f843f105507b621083bc83d7040407e893e838301bc749418181c2022a02cc05900620594114809082e7108459482ab0c9504b60968ccd08363362096c41f083a347a04ac22704463442015c6831671001626d8004800f061404e4005800a0704003802b02e602546148c15159e140c59f82ef0259025628985c915923cb404a8c2e82e700ac0028181185205cc2f58c3882e700145fc8513038217fc2fe81cb02e613d411787b282e72fe419e83430a7614fc61a817317b906062e48b99005700ac0028b8f025b100c5d04095808a15cc2488f1c805700ac77b802b0a4a001c27c81c1068e0cf404a8ac50466154c3758da5021a04b45ec410d84da10ba04ac02b0a4a001c27c81c1059204340c08aa708862b64765852503822ca45578221012a07aa0c0c1c109f20b242b382331d5a1bb46ee8601083207b42218ba303822ca459e81c10572) (q (ReplayFast.packedGroup 6 0x381200fc46d0a31005e00f831d0142005c196801f03a2072c18e82c5039a177c11187be803f009400b8383070e0e141b6826d003e1f743e6878b0f8e1f5c1ac8295032612cc24e86030e421cb434c82690c1d007e1ae826d004a005c1c1801f0fc21e8c3f3829503aa0bec1588212803f09f41368017070a1e2400f87a684db005c1c183810f9e1f8c13e87aa803f064c00b835906da0a5411c869d0e562ccc00f8842842712746c041eb8962036a069c26f04da3302012c8010b2e210c00b801f867a0cec0bb884a802f005c19a839f004a005c27884e50bd615c400f4025802e0cd41cd401f839a072c5ce8e2b16f6093c3cf4017804a034c00f80170139034e0f580d307323d6a069c7d901a6073c0e883490396093c5bc41eb8f7e072c0e6822309da13942ad402581a607ac29c80a106ca0d842af8f5b042600943cf4213839a072c17785e7042500960128017024e072c3bc87a70eba03f42a3455f8b363d6c2e281cb0abd166e2c78017004a072c7ad81270b36397c3e6459b8396093c66f455f849e33ea2a3c24f198d14e61cf81eb839a073c0e881cb03d60d247d887be83d70e640e681cb19e21efa069c0d303d63702177c2ef0a7107ae0f5854709e213940e6820f0ae234122a3c1cb09e213942b88cf683d70d941b0879f0f4e1de400b80250396151c093875d03d603f46638cd5049a181c65584a70f72163c604454789e213940e583210ae2344c67b859b0552181a279c1cf03a20d8c4c5894906910bbe112820f190907ae27284f30b4a1ed43d381eb0a8d0aee15d82ee84271c1c6348d03042633d211dc55f0475172e1b985c996661cac35383448b8312dc2e045c58f9a1d8407e877c8b3709441268cf68ad73a5c0f944138776324a0d7cda70dad05d656981b482b723040ad859b14c9056e4608413134229b425885b90dae3664396815b0826268430c8a6f13d215ac1458a1482b702840ad83211221056e53688c10826268425885b90db6195436b872d1b32057405082f706ca065406d8a3302b629bc4f68f79018e15cc5358f8f07aa299c00084ab08e202142258175194a03dc57a81ae88270e141b2880b082629a425e85bd9b42399c23f44138b7a0d9440584190d9e104c1578a6a8b7b2c2453545b9893a131a0a4c417029211822d7c4af093618ac599459d863e06222cdc28f13d110f632c8d9d1b5d10e621e8ad70871162e6cc84c88b0f12dc308457f86e615f61a684a512c515ae4f68be91ea23de214ec6591b3a0a746da86028ac30dcc4f545578b0215f41e344e98b7e051c74040b784a202da273c0a500920062249cda1065a06b223ac4e706260a6427484dd08e90b4602b8492852f2c7c7208f3c8303015c016818081d703ac16882970c9e04e228cc49b0989006600c8da2855f006415744f58032270a277c019130513ae00c859a828300640a044e3803230c2260c0190b1512ee00c857e84f7006413d449180322eba245c0191cb904f600c813c81af006406b40d98032036223fc01915fd11d600c85bc885f00647d3411b8032046a11fc019047d109e00c8e42878f006427a4029803200a21d9c4b710f50ec627d85cd1ced0d1e0278eea85770aec63883d918dd0aee1f383e11a31077e24e84af03bd09e6250842683f7094c4e041e985f236b2000cbad000207a20e2c301134d05ee4b68a571dce2a32086cee713590006271817b00020aec5d685e30bae17b426081c507d614646228bdf0806149c62086f3021907160bd82bb13e900060bd83c7175a0ecc20181c500022cfc2018474838b0d1c19e827905762af456a826d13ad000620182bb000a178c2eb85ed098207ec59f800116222fbc25d8bce8003100c2608347067a09e415d80050a4e154437680011bf213ac5d840018a4e0d1c19a800504ae01c426084030dda1bac6fc8da5163e39ac23f83b1085e071415e8e271616000439141c5838a00145e58bcd04da15742c487c90d6511fe00283f108fe3c1c2028b1888ff12442458495157e0f9457b442f800a2dc45e3817d057a2bd458341fb868e0cf413c82bb15aa07ec4eb43b382f62eb41d985e30bda130423f8d5119c20aec002842f177615443768df9057a0fcc57d442f9aa2011c67082bb000a1244245849507be2efc5ef85510dda1bac6fc8da5057a365c5958abf04c601ac21743b382f62eb42eb85ed05760eca275c2bd15e505ee5d685ed175a13ac27785d702f62ad428c83b389220eca23fc47f159114661f583e30bda309223fc3df08fd13be002822704662ae2275c5d7000a0704275809f030a2dec5d38b95167a2e2411385271c7113ae0378edc89c70f1c5cc44c1800a13fc27d8bcc89770af42958fac88eb11d45d08b9916a22baa217c491067a10ba1d8c00509760ec45e344bb849e0934583447f8bda2b2a23ac00516f510be04c8af11c990f1e2f58bac8763094457743ad81ca093c30e40ef81de36ec1968d9286630d4424f8c6103410b0e19f833105850d0e6718c6d02be332a001c6bb000638da013c02718ea086468140278466086c6354019804e0d0c00c430f86223bfa01cc2f71ca1006641a8019061d009e42b80270f820a3c3ab4027875a11a401c80190ed21dfc2368027102a20444138aad078e12bc3fa858f06b2127430188a30e510eb600c8823075a009c3ac828f0f89) (ReplayFast.packedGroup 6 0xdc63b80311e2637e437686710e120aa420c843307620fac69a403f800610dc01d82f70a9a3c7c21985f4806f02dc001805100de00dc67c851f1e3e07c408e809c806f041469a80b7007600bc00184371a8613ec5d28ba702da10d401b8df90dda1b8434b8d2a806f000c21b8d4305523c4c0ed803719660ff401f416d800610dc6a1803b055200bc27d80510a2e34fc108800300a2145c69f81051a6a10dc6a1802f1bf21bb4370844103ba34aa082c0b71d72000a05bcd07000602dc2198f1f01a300ac67c40b780760bdc2a68003086e17d201dc0031a2a02dc01d8cf8816f34540158d07016e31dc08280d10bda351a068c02f0006014469a80d119d6376c0bc8e0300f20b8c26e8e01078a12e42168d52820b057438083191d2e34aa068c3eb02ce23ba05bc0030382014e0158d06805f000c0178d15007633e4116821518ee0704683403b8a3e0882017c00300a208d4115821f18ee33e4683855f0a3e3c7c08e81f0800700bc01d8cf900a6000c05acc2d1979028e11880d08117391c683406b9dee33e2017c003197a173463b806b1a76336c01783f11a7e070c073808a8077000c65e806b19b600ec69d8227014637e437683f1016e02d469540b79a7e34ec20580b68147089c15e4003800633e40358d3b19b600ec05140b589fe14a42a840a3844e02d465983fd014634fc69584431bf21bb420180b78882350205ac22709fe074a051c529044e13fc1fe8d3f1f5a110a001ccdb000600d4045c3f31965000e0018c7718fa01ac69d8d07163e19e431e83f107e634fc65980e3014602da001c51f00a601ac69d8cdb174a2e9c0728233011605ac0af816d1a2a33ac69a80031a0e2c7c33e863706060f8c21484011a55000e1718ddb00f208141058d2b04c6148c1f18002811708cc14b8d0701ca2e945d38f1f011634ac0e183f11a7d022e0bb871480d7336c5d28ba700d632f40458d2b08ca31dc01780e5016a341c015821919f2014c1538f1f00f61064675815f01d21a143198649020a3a1205acba7174a119463b80e500ae01f432182a7009a33e46598225049a028c55d80a3005e1914323863d1bf218d405a81d901fa0602045c06b197a336c1f98cb3006a0fcc65980a301c614441f88d3f016e18ec37d8f2d162e3502035ccdb011601cc035807700ea33ac63b8d2b1a0e00bc10c833307ad022e04583d7875e34d2068c0071a29022e5d38ba5011633e415380d11a550a9e38181771e3d03460458cf901a231dc5d285491a0e086466d816d005e39d2068c0531859022e66d802b1a0e0fcc2028cb31a56034469a808b18ee011c616408b849a00ec11280e702da01745cd808b1a8618cc6fc82a70bce3452068c03b0e1631dc112870b18ee14fc10585e50bde0b3c6a18d1501a21b2a127c5311a29083e7558d2a81a305c40b58d351d3e336a01fc24f1a7d00ae0688c77174e00ac6958ba5007e34842328d3b0a5613fc10785cf07ae32f201fc03f0b9e32f201fc03f08b232cc030802b1a56083c2018d410e4619e46fc83f888b3142c10781d3849a038c051848c81a300ac695803103a634842f18d3b0a7a13b41f38d351bee10146758cbd08b203940688cb289db074c690850b0062016c27684591965178e0e98d210a16016c0158d2b07d2177637481dc857b0af42218cb307fa34fa2e7c02b0b9b101469545c9880a32f222cc02b1a56083c22c83f988860fe469f45318bde34d222cc05b0cd6369439181dc81a300fc135820f1e86028c068866a83a700ac6958405197a083c1f98cb303a607762018d4083a714c4397402b8b9200ac0e98c7700620f741f08d211a6a0fcc2888e9f1966336c07385ef18ee34540b58f2d08b235020e9c02b0b9214dc034820f03a6348401f83d91a6a3b1468a81dd0cf237e4286cf1304a317946a141dd8e462d0c6a084091979074e29b8069041e074c1f883f31a7e32cc12881dd006e14343358cbd1b4a1c8c2d9c4091a8100ae01585b318ed00ae018802b1966039c36f402b87e600ac69045c99a76172469d8537041e0f8c1ed8c771a421734023809b057a01ac3358cbd1b4a2d0a2e6cd3b196617241ed83f31a41172627f820f1c9d171658f8cbc8b67083c3928cbd00d63aac3558b391dba34822cdc5b305420bc21fdc195096e103c1fd8b6888530f141f78429093115c607482d702c204e22afc0451be1153e599893482c70d4435086a31b3219642648163033d12ee18984ba868f00141a3451d86c214720f6c03d03d90eee1f083ba8a93001478c4547800a3c222a0c0051dd5052625c8148855b0c4c2a041e1855a078229cc0051df5056e0ad895e89e7144c74142418ada090225dc389097513c60fa8a7089db00dc5cf432788fa2aa2170c37705c10bee1c386191f0d0bae000817685370a6c5898548839f153c26240c585f6031419340d381a6330c1358d6e818b0d8c0e781cb04ae03140e781cb06c6095c055898b0ace0bac3c14327864e207c3f582870ea50c9e272881f05f6000419344e58f7e0a3c3a942fb802e0bec39f448d806e1234713439980ca1c8c6a08e6b1a710c9e1c184f285f71ebc147828b0fa10bbe18c8d908567228c35242b19cfe2f6a137c6fd0af109b617c83531792180a128c251049e32b2134c5c9064e0aca0eac295056507461268b86839b12c47094025893a))))) (q (q (q (ReplayFast.packedGroup 6 0x348400e8d3b07b634ac1f48c7700e22bd4659802d803a34ec0018d21000e0f6c69584031a8213f40164031803a34ec0018d21000e0fa463b83db1a56100c6a0807107ca34d427e818515ea32cc7a48cf9005b3c1c126866f0d0e2f142e44007803a34ec0038c770466007469d84cd000634840038c77006600741608d3a8057007469d852503b9001e016802b1a0e01bc74c8cdb0062001c695801d1a76000c6908c670dda37745948d430bc2351a018c01d1a7600c41138cf88063001c0158d0700de007469d8003008a08c40518d151a6a0e8413081c1087e04b42318a86800f00ac683806f003a34ec0168007005f089c051804519f1001e0158d07000e31f467c4007805a00ac683806f1d32336c5638e970e2a11440178cb30082001c68a8eff1e2100be00182911a4100b669a802f005600b2017c01d1a76000c6908041008601146598cdb19f210740e8402b803a34ec10d802b1a5600bc3928cbc805f007469d80031a4213f40158d2b15b616ca015c02b19f2011405a80031a42007469d84fd00c21772015c01d1a76085401f86ed00063b54690401d803a341c068802b1a6a17bc0178c77005634d47818ceb006e336c07480031a4200f40188d1502c205cc1284037805e31dc0158d351e0633ac018801d1a0e3c5c68a82f305a6085c4f1402b805e31dc01b84690056336c78b803b061a118a015c02b0062000c690804b1a2a350c28386c8809700bc63b80371a5600c400e8d07000634841d0844f1a8500ee68a801d1a0e00bc63b80371a5614dc7a084f306ce00c40018d21174e3c9c6a1841b086233ac0ac8b251d7e159201bc5130a7a156a018c02f18ee000c69083af1a6a0f64695806b003a014a017c031003a341c02d80031a4200cc10e8037005e19f431b86bf0f96024469a816519d63a24025403780063484019801d1a0e0f741f38d2b1a6a3a24202803719d500be00e8d07043a016c0018d21006600bc35586b50c721f2c0488d3502ca33ac744820e806f2ba465e402f803a341c10e80031a4200cc0178ceb09a20ee2017c0031a4200bc695803719f23a2469a8b2d1a863c9c1db8cda805f00dc67c81cb003a341c10e805b0006348401986d3166a39ec6758263059e00ec3608639005e02440478cdb02ba013c076805701b22a0a02bc0e5197900ee00e808a806f00dc01d8633007f377401f404b9c8e34aa01fc0031672348201dc01d1a0e000c6908037043a00cc3e580591a6a33ac7448d2b003a341c778850c806f0074683821d00b6000c690803307ba0f9c6958d351d12101467585e505a6350c789866b1b4a07e420181ee805f0f7427b401d807e33e4017803b18ee000c690801d19b603941128cbd080a34ac1ee805d04aa18a401b8d14807f00bc01d8c77174a039c0728cb3197a012c03a8540805f01f401d8c770006348400e8cdb007a00bc65e8057007e1ad431c8f3d011a08bc1f3824e807f14fc01f86891a7d00fe01d8c77003a336c0018d210a063cbc01f8d34805f01f401d8c770006348400e8cdb007a101469583dd00ba02343198ddd165200ba03ec03b18ee007466d816b02be345473c8cea8077007466d853f174a14e467c803b196601f465e80031a4200f43448d3f04a60b2c04086411a561be42018ea11a81020612980031a4200f45b082cb07b2190469a86730bca07846a1407d807632cc0018d21174a14e467c850b0a7e007466d82751a8210143448d2b1a7e09dc75083d90df234d46fd803f8bca07b46a1403b80de1c7a018c0311a2900de2f38d42803b0074018c5eb1a8d00760188cbd003a31dc68a853f006e2b1c60382071a5633ac0b2822f000634841ee89f305de23ba01bc53f0d1234fc68a80031a422e945d3822f006e34ac03e8def0e2a3a5c1a3838919f200ec1f38d351d122c142f2844508563bfc197833f053e350c0d282a91966097c0fd403b8d1234fc02b8003075a348201bc53f0d1234fc0018d2107ba00cc16886330c6237e471681251d0e33e47998d408063007463b8d150a7e000c6908ba500ea09d41a38d41045e33e420286891a5634fc1ee805d0a5e049471783cc805f350c015c5df1a8d007602185588007000c028801d18ee00ac016c5591a0d00ae0168003005e34ec74f801d18ee0c342318ceb005633e478b8d15042e13c2016c01d18ee2e945d38465005e34ea00ecba5174e00bc69d803119f20074675802d1a5601ec153402d800600bc69d803119f23c5c68a8ba500a2007467585471a0e087474f8d3502e2072c01b8cbd09ce32cc0168e74806f00c467c802f1a762e940018051003a33ac2a38d071d3e34d41f08f171a2a08740b882e501ca024c33e401d800600bc69d8e9f1a6a00c467c8f171a2a05c40408133031a0074231822f11e50076001802f1a763a7c0188cf91e2e0204099818d1a6a34540b8851100a22e945d382a70c8610dc1e2801d1a0e350c20c821d03ae0a94586865d024d00c60018051005e34ec5d380311a56190c0294031844a000c0178d3b1d3e34d41f0805d006200dc6758167079500de0158d07000600bc69d8e9f1a6a39e468a8037086e350a01bc50900621b9c15482290cd900be0018051086e350c017803b006e31dc01f8cf900623c4c6fc86ed013a145c69f84411a8213341f184031a55027601f8cf90076000c21b8d43005e) (ReplayFast.packedGroup 6 0x215201dc385097205cc2474017834601f400b803b00ee035a060c2b110c90026004878480eb0f54006404d901e11b43b3400d817603040144009809a01d4004800c81ef0454236884705f620ea006c00d0eea11b4422400d893a00341b2811508e203dc08b80b510a1045e17d86190f262ea47ab84b10146201c3318e12822b1ddc085c2fb0edd03de0af8836801b11a4006810b0eee03dc3b7410b88d211c441b882d01ef12fc2db840f01db050422e400d964202d424e83ab07521e4c0c984b10d161a843b788130ff60c1c4e84009809a01d407b810b001219743ef82890f85002607b884501ee042c004865d0faa0a243dd400981ee042c235849d09b213542a285b7000616a438c8e9d001212c43c7400986a605743c7800d00120eac1d4819306e21a2c07686a102720b5c1cb410b821604542a2811709620bec3c641178a8a12741d583a905f6203c3c6865d1db2064c3e987f30d160d742cb87210c050456423846b106d042e40984db10a103de58a81ab0d5a0cd407b882507f6204a07bc1ab0696045c24e846907560ea407b819309620dc4076868b02661a84787818881ef06ac19680f71f3e04f43ce40f783560cb4356866701761e4c42884bf00b606f203ac075109903561b28385014b1b3c25e80191b4101d6052819500ea06ac19a817680eb0294026807508d603545848fa3022a12743fb880d100603662cb826c81ab11ac76c84af093a0eac1d487f70f1e2ccc0c9868080eb0294257849d07560ea406a880f161201d43c840d582ba12bc24e800d00120eac1d4837306a603643c8819301da035434586210e321a843988e9d072e183416b813881b30dcc2578fa3022a20143fc82f905660e5a06ac3ab0752064c31080d8814b01343ba847108da02d4414407d8972103c25481951b420cf424c401981aa006203ac1930d161b5c263404d8f0a05c403a849d02160134052807d02da1d6a03ec0a5093a12e47d1876501ee1d9c1c2807d1cce1db4096804f0ec503de1bc84af07560e9c1d48ed113d605945c88b8b05ae11445af40a5895e12741d583a91da211ec5c8404d8216127425783ab075205b40928ed1093a131436e86c3074a0e9c052804d0e760fb43c740a581ee02941d283a7170a2e44219874707da20a2092c167093a12bc1d283a7098a1b74361816b093a0eac1d284af098a1b6436284230b1e1b8c35383a91da20ca44f58d8b014a03dc0ae84d909aa059429982f70b5a1c4437f812509aa135c1438578824b05fc092874282cf127425783a5074e131436e86c302ce05ae40683ed0e89059e24e83ab075212bc7688325098a1b646ce86030dc61a9c19489eb09b2135426781670a661c142cc410b895e12741d283a702161dbc3a484c50dba1b0c1f6882c821705ac3c98ed90ff604b4085883a82ff0dcc3a083450e6d05e61d283ab09361092052c3a50756126c210851880eb1e1442480a50ffa04b403a40a581ba1d3203ac0b51079013625c83a5074e123c1c28a97014a06f403a804d1a36114468c4173802e06f20b8c78510b205c40b9884905f620620b9c49d02e6204c30c816d1d921e4a0b9c2fb104105c63aa884d0b6e3aa414387ec822b050c23d81150b3905b61d583a9032612c4768416b8962064c0b5410b822e06ac333810a82d70ea41d5849d1da1042e356832f0176042c02d8029065a11f46ea81b8825b1284096416586a605920b3c34d060e05961d583a9039e0ca4768415f897e01f20acc61b02a901f61b2838500f904f62fd813c82831c6c2058f1a827b0fec35640339c96103c0cd8199006605141ea8f5c806700cc01483c1087504b61d283ab1666165c719412586d23da208ec10700b9046e1d283ab094603fc182881a820b0a641c5410385320c445ba40ef894a0e941d580ff060a2be2076c19307560ea42428669036903661b884d909aa1cc433186a315fa06d47488fb681af12e47ae40d186c23912062c0c51b120f746c640c587d20f8c6c240b78a9e24c205ac4a9032a000472540a387520eac310409d88da2ccc13c872909061a7c00f40939a1e0b5c6734091895e12c44da4019897a12ac01e8091067a0cd40de80191b2502460ca80ef0931023e57c846d0a350236046808f11ba040c48f408f81fa04044b4408d92b2243407f8a50802f005c273408b802e155a040c01708e901f600b85bc8033005c00c4075802e0aba038c01709e901ae00b84ee80c3005c275405d802e050202dc01709c5016600b84c080af005c25d4053802e09ea027c0170921012e00b848a8083005c09e403f802e035a01ec01701b100ee00b847e806f005c2174033802e046a018c017078d00a60148017802e139440f402f8b6e2f6a00bc017048e0312016c40f08ee39bc329845e8057103c23b84b507a6354a00ec0270bd631e410c8d08800f0ba41738348800700ac00e8d3b0006348400383e918ee0f6c695807107ca00bc69a402b803a34ec0018d21000e0f6c695802b09fa1bcc00e8d3b0006348400383e918ee0f6c695802d19f2100c1f28d3500621144675839918fa341a018c01d1a76000c690800707b634ac38a8d07080a1712016c0311a2a001c0018d21003a34ec1ed8d2b00560f9469a83e918ee2e945d3803302fe060c6758cdb1c4219ac6d281fd1a0e1c54225802d07ee32ca019c0070006)) (q (ReplayFast.packedGroup 6 0x333c6f08cc880d333440998451041e333c06c83d1041a01a4664406d8aaa21fc43680fd1169018e2db865d025612d424e821b00c611a424086d90cb23674036807908ce122403f80c70812185c196833906da082c05b835f0c0a23f42b380ab1dd901fe25a812b00f216dc2338417082a3e0c7c7858103ee026405e80c30052027c103807e813312246ef825a80f316dc2fd84b507a60f54222840508060ecc30b82410bd2178419b833b01ea074c225871d03ee00c41fb852103ce075a036c0630cba04ac10d8f830bf612d4732845108920bd4036849917562cec5c68ab30bd202341f18b9680db399417a8a8307ee2542031c65d043616dc0018f830c1212d4031846108c610546f083d303ee01b41088ce71a0234c4202840305b614d465d8d330b561574139857b0e2101b66f0812b011a3314664840508060b6c65b8cd704e628ba031cf830b6e17ec09584b5150639940318cbb19a2023403c845d01e6054c0368c73057603841f98cae80f32e4c03d8dfd01320fdc62f40639cca3e0c54185b7000617ec09584b50422023465b821f08ba333c0798063079e054c360807900da19fc66482e518c5087e59d807b1bfa02641fb8c6301c232aa10dc5b70e3610245ed4215818616042db84b51de6117404581f7078636fa108c4711e49083e4e7837106f622aa06cc0d9111d082e2588e8a83f736740fd420586e61b5c61b86e283ff2b8436c8d9d06e6362c2b0852d1c0a3bd42c4855d0b5a22243888ecd1f6907f643581f995c21b8c353837306a607e2082c31302090366448888d01b2222a0fdc8911666222a0fcc397112a219c17f886082031224243409d90e6234c45d810110e6234c04e88ba83ef15bc2b6803083af075c01441719ec205c20f8c373068907be2f085ed058d001600282b683db0df451641e987a616ec23141e1820202720eec46b09010316062855283b713742d241d9881e018408b83bf1df9075e11f80a883ab17cc2fb850f0ab5074e20a858d08c107460a3830e83570d340f440bf828a06aa05cc0b9017d072e25a8c951cc611720e1ca9d08d62a52012c4b11c1e131c75986d70db21b8c0658d9d0d4e1cb457e8d990992009477a89d10b121404531800a83830c8c68b41b9881e129c19341af87aa118a0d5c13f0051069609f81070311064623d859c82e70bf40ea4139896218bc0f540bf817e00a2007c139059a003a0b3c3131dfd04f646a8167027a0d8c0278173032223520d1c4b1093a318447e80e3156d0646523828513f50636252816a827b235409e8a7e830b17cc23785f883070dac5f0405d801a374a02dc0b90912017402d80f482ff0d8c0b9c3210d6d02ee25e8667095600646e380bb092505c66cd83fe82db036c71e8f9c827b0a3c4fd411b8dee046a004c00903fd04960048bb2801f0024007400b8012002a08dc0090d3504560048624814b000472b404f8236235402781bf02d9013e052804f148a235414289f8809f013c052c1bf0235013e08d804f022a24a425f86750b4e28dc5238a6b014a049452d8657052a0bf434781f713f5029630c851c809f046c49488d5009e029432e849d027a25dc52e854b02e104f625784c70db21964092ca5b1c1a25d2052c8d5070a289409283650149049609e84af1541013e1c281251cda013a092c31d06c225d409281710db219646ce82df11fa309c5714171893a131c24084af08e22a4208dc8d5023605c453e828f13f105c608d817102e626dc258817f06e20d4c4948bd114d606061808be482e705fc46a8173051e23ca0b9c8d5023605c40b9817f137228d40c0828f13f9060646a8353038a08f424e84c7051e1b5c6d3838913c905fe08d8a7e82f300241ae837f093a131c38786d70db21cb46ce8afd1b0218142c4852d0a0215a43724173934a0a3c4c2417191aa05b653f8287148d05ae19880e31d65046e54f811b1ee6046c4db838302d608f455081af025905ae46a8167944a0a2c4fd413d9f3225d208dc8d5027a26dc0b38a470cba046c46a41679252291c24e81eb12ea198c32c8f9d16ae289452d836302cb0e1c30c839c82bf0a6416f413d936e2a844948a47093a0dfc0668fb508e22a3a096c49d095e131a092c11b140a0a2c4e9411b85020a144e341158c323b22085c6191eb503fe331866506561a4c13240bb8176016a07bc37f0326366439682d90d3103be25286570e42028e2568ae280fb0c7450d404d8cc61cc457e8ae70b4e04cc010400980fa04b40048825014606fc3f882830f85002607b884500120454077877480130024051884d0b6e2f6c1af80f7072601340a18e1708f639fa026c07d10aa00243b3804d102e03fc08d40f7909a028c2fd8e5281df028c1c98f9f1099028e051879880fb057c096807d01461e74584812d10a101f6096885500fa03bc3bb8471106d03be2fd807d01ee215409e847105f620b203ec12500fa042c00480ef1089049603e8009025a1ddc077884680fb2154004849f07560ea40c88ed1014604b40af879d00fa04920afc2fb109904f6051876f1ca61d6a051c8550962002424f81910146317207bc12d01ee2152096c855095e002424f83ab07523e9462e412590aa12bc428411b8cb61b1c0bc41178b7616c4018411590aa0024236811a81af103c580407d832e0baa03bc4790067129c01940098012) (q (ReplayFast.packedGroup 6 0x7ba011c4b7004610246f98a82804712dc10180a7081a02ac0114025813e31cc44d80e7010a23f446d40078116001c03d8f89008e080c5d68bab1b66009424e84b502ee01ac03d8bad175605dc0038f89008e080c6d9823d004a0d9c12c825d03ca02f4029810080d715bc0fb805307a6103408180c700d60fc423d8eb30a0a2242080c103047a04040848029007e3e2a081c49d03fa2362080c3671b6d022e0df800680f7186c7c18006804705440a58068800f001c2348025093a011c23d802300b2236403d82cf020a07fa03dc49d03f1016625a82030b6e161c30983390b6a022c0fb81e51b29008e023861b000e17b4037820300b201ec023861b000e17a42f685e100de11ec23b84690cba009424e80f5018e008c72a8a830022227c094885f112a0d0a07ac4b708f611dc10180a7016e3e3c23380ab01162b0461140b7896e0f4c20182410c2e00c40f28c9a814f12dc23d84770406114407a840d1846022a03dc21b0c35001e0128047000e01ec18f861b1a2e0bbc7118d09042e2272038c1431f4201c40c8407b800e009430d8bab1a6e2eb40bb886a80f30c7c1b3806903c6030c08c82c304ad001e0238007021216dc10180790202118c0f481f7014d01e60238025000e040c2a2849d026602dc4444007808e16dc25b85fb06ce01e420780a50b46170403d8ea50da204440034079804a21ac2db84b70bf6127410d888906e2227c4e780c70266040423181e901b20f5403c806880b30a6402c40f59cca386202ccc4700b103ce18f806f022e168409185f880cf0f5403380f4817f378c20a814308c60c7c30d85f30bee168429e80be80ab0154466407b881e117403d8e6e804b03cc012812f88ee011c2d1840f06ce06e475286d101d20004088806f0c3612dc2e0845d00f6001e11f80291bda066c00384d281e7009402380a58972065c23b85a3081e3a940528efc804b03cc012849f02d60a3c4c340f988d626ba079c1bf050e0a3c4eb402581e6011c32e849d01f2000436b8d99025e3e0c30d8bab1b6625ec36b8d99126e056c712802481f319740df80f8825f24dc0f5895481f30a1c4aa40f38cba25ac0ee897081db24d4235893281c311dc78284770b760762023c04701c203a60008bab02ed038625a804701d211dc32e800101c200cc0008477081e12d430d815702ee129c1a0833b0872104430b859f011503a62e0861a81c311dc207861b0b6e03b2023c0470cba22e44688ee7110102de25884c705561b5c2c588bc80ab11ac468404780aa11ec023406781860f4c0fb840501c1011e05b806700aa057425a865d03d203a4779846308be07dc20b8d3719da34b4023812f19ba06242e885db1a8a34f420f83df0a523b82023c0c3008e36fa072c1f7018603846df840901c903a605b806700aa12d432e83d5000203cc07c80d907ee03a207cc12f00d230b40c340f5807a01a2079c0c301d3101465a80e3197d03860708e1681cb09041e1803081c30cb47724079818612d42308079082a0f0c05fc0310806090205bc05500ce02dc05f80bd196a04fc0a2806901ce30b463c40b78cba01540a18067016e34b45d68bab1a6e051c25a80e10b4e16dc22b849907de348c1ec817b095e072c4cf860d1266265c39a89a281c3015403380c3196a02dc25a8ef301ce31e40be80e503b6061205bc145027e116c1e980b7018632d40728c7901c2101465f40e582fa0752033c05500ce01fa053c3d5014e02da06cc19917f5029e061804707fd01fe037846300de2dcc1ea80b700de07a425a80c3008e01e6080846107fe10540fb4047808e01440c340678cba01540a18145027e01fc03c80a700ce00fc726812f185a12d40c785d708ba122430d840902e2185c196825680cf019c0084079896a103403c861a80ff000402a814508aa01fc04d84b5008a030c07c825b07ea126203fc143028a04fc03f80b7880a01a203fc067018600444a8406f8b6e186a033cf830c35018e473846d1365015602a865d0256036405b82cf00aa197409584b500c611a42df80030c363374046848100de1b5c67680e900fe34b403383c90d7a0b34366813b1bd216aa05bc0550cba04ac05b80d980da186c66e40b78002015432e812b096a018c30d8cdd175602340378ced00fe34b405b8d470bb2111c69e849907b60fbc69140b780ce0f2435e82cd0ae2070203fcbab0002112c20283f7197e32d40708dfe80df2eac0008451089a34b41f78d2307ba37fa031c0550cba04ac30d8d3719ba084404640558cba018c2e38003071a3e8c25a8df31c2a3abc1678609025616ac24e87170d7e01fc23485e90bc217b402a806d00de083c09983c90b360bc466780ab053e0f54205806880df21d44458ee7112101560318e150cba01fc2f685e10bd2171c0018609059e16ac38b86bf0e323a7425a8df3071a02dc2cd82f305e20a7c0558409025601a402a83d500de036466783c919890366046853b0ae232e40728c64816f38542f085e9096a37cc2248151029602dc055840900d102de150858c8157160404581f70786079c290407f8b8e12d46f9807f0806118a03fc4b51be605440a580798806102410a806983ae02f401440638c12197409585b71f06000c031849d10d601b46688cdd0bd217842f68cd319b2332c29385890b521c6438b867f0d7e01a466283c91d1e) (ReplayFast.packedGroup 6 0x12bc04a8a21004623fa04ac4af093e02f42628f9b0db21964468809510e102f643580b7895e3e62055c6d9015311c426240a780f61932052c4a700dd02862388480813f064c09a80ff036209ac1338690813b2a04524828313fd003e07d800e807f12e401f409b86be0a72046c65711f901ce4be83bd0825019e144887680af0a0c4ca40318626057a014c0ef06a630fc07b824915c500162df8389032a0da418980730532080c0b38067048a00c40a5805717aa047c01482c504860012040c351093e12c41b88081098a073c04689ce81330d3c0c0408186a202640408fb70cae05a42c5409989960d44040816f1f6d025e0f0899880f301e4238846d1475012e79284710095024625a8de8811f0a04514408d82c20e8a044c1130239020624f816280cb0c1c134400980ca0022013c9bf004d001615f800480ff0e04068407b800e04f203bc36102c901ce1c4808080df0d7c21e406b8a020492034c37102e9002629a800880b30d7c33d4011893a0042029c27f11fd00fe01b81bc804f28e41408a1c803b368419c80a880230d4c0e74007800e00747a68011003a05fc00340118022001c00e840f06c611dc0158ec31dde12d41c1823d0bae009c5f8845d081611ca008c007003a01f401f8007003a0e0c11e8011093a02742578053098e1b5c36c8da703f5014e0df801c805b3b6c461401d805a0074022c4b5000201da016c011000e007444e802d08f60c8402a8044807f0bec003402d85de35a200ec01d01d200740038363007e00740088d09113a00b468b821d1bfd00b6008889d013e0074008886b00f617bc04b8c871e3e23340628089080610140698862803b004425a8059005600b404f889d003a014a02cc011000e0d8c04f886b113a3bbc393801d09c217a40224053813e014c44e402d980e00b2029c4e11c0e33c2024c5ff1c95011e06580c90229011668082171a1d00ce25a80768023001c0088f4d006500fe7ab87268067001c01f8033002217bc0504033800e0044050803f08f6001c04f831d062e11dc23480110cba0bec393807f0066020c643403f8022001c050800706420c7400883630cba0e7c19d833d02ee027c0958d3718f233746c380870119004600380110bda3b0c0038011093a17a42f6847b08d20d8c01f839b1dde0db404f872709c2261c46284e11d2a01ac4c381391db6273201fc007070a00442f68dc48067250447b808f13ed0046003865d06c60004008823d00fa0e0c0238321008a00cc01f8053081212d45f88d53092e016201fc23d0b7e051c5b9818b007e012477c4053881615aa022c23d0b0a026c0228c188067379c190838300fa08f420184b509d200cc28a8c7f028a062a023c00700220e0c03e823d06c6014c1cd8eef0bae06fc20284b5008e125c22e40539bce11cc2a18ec3004f0c5c2eb8e031b9d004600080070cba0bec01380c700a62c2419082ef1cb2388c25a8069080a00cc24e84e10ba601bc22e8463013204cc1f881b3056a00444d7808700e5004624e801101da0ae44c9408b8cc6366432c8d9d0dae04c2034c49d130e04e4465820a80a7009c003865d05f60d8c04f8405096a3bcc03480911c2207a423180531eba07dc2e9820901321384061803d011501a6003809f0cba0bec18b8727003a01a2048c39b1dde0e1454140698002027c045819702ee361c6e88c72809711b45454027800e0bec01384b50096174c0488b73081a3e2c29e80690ab61a240618e308097001c17d865d004e2c2419082ef000212d401980a5093a388c2708223008a3bdc04d840d028a15cc02585a7050a029c055846b09021b5c396899515fa292a055ca310b06290a053c9911c1628fa052c49d130e04e449d81a313b10046008813901f1009e000800705f60d8c25a8027012210347c5853d0ab61a24289825b04b2030c1fb80d9047d009e003865d013e0bec1b180271dde123c71184e10115009e25a82fb062e281c39380270115024626f8f2c8117262424e898700d6131c09c86d71276276404780d713ed01fe03f8285120e240c2d7890a80ff23b447888f91b0e16ba03dcca5043235b203cc90708d62412039cc81042e3232037ce4d00e606ba035c8eb02722392023c4b5008e00041a440678402054474a4059892a0a8c1a4405388ce175422f404b9d020f5404d40478546117423083d501e1004604884c70dae36640f589b2800f00440748006804b28e40f589a8800f001c32e804b008e009400881bf175a2eac6d98f89000e26ac25a82031a6e127453b8913063e131c36b81850b42014c12081170062000c2fb83d30a7e0b546f4899c804b001c32e8025009711a423d84810db219644b28a7915f2246a012c047000e004402c849d054a00944d58d37098e1b5c4898a771b321cb40ae831f1a2e0bbc71181ed1a1222240da860d00ca085c38940258022001c01289131a6d009632e849d008e080c003836702120c7c0a180bf00ce07a40798c9501ca09040258573066e0db4387896714ee0b7c0e440118c363e0c0084023803e375c57c40118022001c4644011808e008c008847b0c361514084849d000e01fc099814500f2031c0d989a88047011c052812e8023011c30d821b000e244c037865d09021b6432c80250bd217b42f084b704060d9c05b8023055a119c07a8417002210240948617066e)))) (q (q (ReplayFast.packedGroup 6 0x20740bc403380660014023c195004100e60048a10806700e4019828f139500e6019800f110e229424d84b1098e002427c88a080670a3439940319b321a840d54005800a28740188005006612c47cc88c88067001400789a880632594002c005006206340164031914e0a2444e402d801e037a002c00500ce21e2014c5fb0065003e0078023832e0082007c0bb027a15140118029027a2c240df800f005a12bc0188f99143100b60168a7a801f06fc09e8b09004622bc00788a480630a341438a02805b288c13f8a428053008c4a5887f00522c24018402992de008e01181bf1dce01c2011c023027a2c244b24023837e0e544a288808023220c145894280130a940048006801f09fc463400980060a6c0048ed90005002e1b8834f096213140e7800b00721b5a005c34f09621314102815a8013002c00488a6801706fc00580091125002e005849d0962131436c8d9d0dae36640c982a5000605741ae8d810c0a003c4b88f750b2225941b8889f00221324124805f00ed003e25880a30989002e02a80098012003c258849d005a131436b8d9900060c7c0058023129e0dfc4f58ae70b4e04cc1878947027a11ec049400b827a008c007818d001212740168003063e098c0148a1d06c212c426286d91b3a196436b8d99000605746d48ae306be23f416f8501016202b41498047142e284c1bf89eb1b1627b457385910196002a023c4b1098a1b6436b819306ee273c7da81c70d3204dc023823a801304f4027802d001e000c18f847b005212c47cd849d02b60ddc4e784b11f36131436c8d9d0dae098c1ae8d810c0a25ec4b885950ad227ac0488a6300123a5c6b2404f8722003c258802d051a3e6c4b283611eb100b60168a21006b11ac50f402d805a015a018c28d12c100b6027800f801e06fc04540298b7e0742007c1bf126e06fc00780291f3612bc7b989bc805306fc4c640239f0604f2007c1bf01bd0016147828d1271000e03d8003000a246c47f828d10e1001609e8003001e12c4152800704c60bec3b988ff02f224ba001c13d0006003c0ce82a5000e001424e815b026a0aaa007c003001e008c590849d1352018c1a989b7001e239c1528007000a268418086951f0626f2011c003001e26344db835d093a003c3cb82a5000e098c17d8aad000a26f403189b3134212bc28c81df06f21b642b48d8b13d63674296821300d609ba001c00f054a001c018802311ce23fc470891b06ba03bc6cc84c9026600a449782ad122224a409984b10b6e1704001892500b20b5c7db402981de00a40398910804700c4011802d12ea020453f402d801e26dc011c031054a001c01a84b1004625344b2835d005a16fc0b3813312820c2c0344023893a12c40408023012a1b640548a74806b003c15280071f0600d2039c38905320c5201ac49d126e26f425780231366129c03780ab135d00c6152807d000d00b6258808106e2056c04c894c80430bac09e401392fa01cc1de83bb0635003e15281bf000f04f40108031006a004c76c82fb0372001c258802d093a001c1bd84b100fe023c453875111b201e40db81b5019e003c23588cc811f12c403c80da80ff04e4440402d91a225c40b68a20802700d40188021000e0d84016840f094e0bac1a0831d0b4611dc00982c4805b127417d808f096a0dec258813910d63ed426289cf0dae04cc0008881032a12ac6e9807f01b2003401683d51bd100b60168872811703e44d94035804201c4003889305022632007c4b100460d7c24e84c5006a003c36c407986be022a018c021006229fc14189fa80ef03ac34c405792e211ac4b5403180e20084018800716f900c64d48057000e00c450e405793522ab453c849b06f612c40c980071192287406d837504720d74331846d0656367448d82930c060c7c5ad4031896223240b6896480430084515400f8cb2003a010c02100e2029c03d8030809b11ac2614031932a00c414d8a4080630c7c0268361141200c423588ad009f12c47cc404d9db2255201ac4b1093a077c26286d70db203dc32c824b11f900c61ae84b1032612742628f9b0db219646ce82df034218141498299049622a41bb832a801f0d6c65480af033e00d40074021945601c402b890900ee265401080a508e200841b0804f149601e4517804d0062255203cc471039a198c03c84a700de254a052c49d0962131405286d90dae0c741b08381053200c45f6895680430084236804f155a2902010c49d1db612c424e84c50dae3664525837f13d62b9c2d38133004228ca052c49d0185015e4848071014a015c0628a3880af263c02b897e818b02044aa40c39db628ca052c65d113101fe063807f00420bb42e184531f1e137c2b1842680e3030c0528a2b00e2029406289091162035403d8197019211b402782eb148103264aa849f01a2032402740d1898a12bc52540c98db219647ce8a0b095e008c1758a02818b01dc03840a7814e28e2052c0a5018701c4584813c80e301c40538a4e81471b6432c8d9d0145029603880a7014a013c17d8a4e814b01ec03880a7014a03540cb80c311da24f44f084af0046013c17589dc818709f414288a0814b01ec4598281141901c6052807102790296052804f017f001c44c40bd8cba2402052c31d13a900ee2558d49007606b204aca79014a29fa047c09511b2001c0474095800e) (q (ReplayFast.packedGroup 6 0x541b28eee8007098c0014015805a0094005801d01fa057400983090106005200cc0110011005e7d1813c8027005c18b800f0026008409e8313003a15fc2e580188027004c18b800e8027004c024837106320104189801d027a15f40328019804a02d4003401786320102009ce73029e04f2006cbd10021000601d80d50056065c00885fb072600bc00084ab089a3b8a000c03b01aa00ac00881410076035401580110b6e03040a68149000212e422e8489001a06a2000c05d00be005c000832d007612e400981bb0d9e0062009c32d1d6e1b3c01b40018002017402f80170076035401c801f008e01940264001800200f40288043006600fc0094033807a010c0288001007e00ac02c85d30bd600ec06a805d08c6053c0198057191632341ec8c888067021c019403f897210146d04001800200ec25584b9032e11340de403d80ba017c00b8eb7007d005e01d847709720484087803d0952005c249403b9f46011402e819700760bac003403b9dce00ec0b9804e80670214019404580be0072015c05d0056017c02281971f46015417581730095017e005800880bb0e3c584800280b718640104015999631b400a868c8007000c04e40598006055202bc003121d015600188be80a7000c429404f80062572026c0031511012e00188ce8093000c4dd4047800629ca022c003116d0106001892c8077000c46f40398006248201ac003144d00ce00188f4805b000c4ff402b800621ba013c0031491009600189788047000c536402180062a8a00fc00314a500760018a5e803704f432e80111f062262008c00302b1003e0018a808017000c06e40098006235a003c003153500166058003800a00740014005800e00242578005009201ec7cc8a10800b001c002895a80130134003c01d0012001c09e849f095e002c253806f18b9002e773849f095e24947cb8e0c800f00740038005001611c44b5400b800a2382004c01d000e009449784711529001e00484af000e0074002849d06b2131436c8d9d0c06163c09e840f094e11dc5078efd00a2049c0cc82ea8013001c00e80050012127c09e840f08ee129c04d86d9098a12c4015800e80130014012807b0022253a003c007095e002400280070b5e25c2003c00b0a36001a005c005004a25cc0f0801d11c5002603d801d000a127c26286d90cb238347248dc300da3e6c47d400780f600740028009004a383401c8872800b006c0108007005a002c32e8005051a2842002c0470009002e0238021000e00b4026800b000e00b40108998801712bc0108007005a04f45278a59003e008c36b4005800e00b4010865d009a0674002888b116a228424d846d00150086003807b027a00840ca82eb03c2288414589f6804712d4255809100020f5406c805c8043011c00381e111a1001e00380410cba23fc14588f6803706fc0024007808221c2002c007000a065c00d84af0042008c01382eb148d009e002800700e2009c36c86591c1a2552013c005003e2902011c023000e035403d80268047001c01080d5003612bc0028071032e22ac0f886a50d3e007c45782eb11a90086002801d1211006e0278005800e065c0108033025a001c002801b01aa01c436c86591c1a00ea00dc007004600140ae804b006612bc6518007004600cc0038071000a1b8c35381f103c229e2002c0050036001c0388197004201544704005806a00140034035806a0a1c00d801d000e01c40cb88db1dce245c1758914806b001c03880330036007424e837d095e21744348035098d006e00380d5008a001c00d82871235011602280d5000d0116003801b10d201ec0294033808a001c038803303c200940cb807b027a0bac1408a228067001c0388197004a00cc00e88e31dce249c175892a800b101c0024033800e0094020892b0066247413f80bc80ab3b9c492404d804a2982007c02511d2266c70686590db202844d84009804a127c24d8972800f00940078007009a01ec004898c809b065417589b6800f003c4d9801d000e025c473400f800e013402a87e900f6003c5044055809a013e0128a4a809b127409c80499172235403d800510e2078446882eb08ee23342388b92808b009446c403b83c225c2012c025007604f200dc01b0009010632e800480773e0c05f401d80f6001200dc03b020e022400e801b017100ee0c18041066e0dac0d3805b1b25007625e8113020e022401e801c807302cc6e18a228057065c25380490056103c23b80e100c210e201ac3570db22f04371403386ca00ea016c15d0005001e1528006801f12cc0bc4005800a011409e4009926e224c05b89bc800b00245108009000a003c26d8039145200d42d7400f801200e4773894c801301340078009000a00cc26d849d108200b454e400f8012003c4d9404d80122342019c009001e23444d984b11f3225c2012c2fb02790026007802508d600cc09e8469000a0c840d284db001226bc52a81c316661c8404880751ba500ce0078025001211ac52a8033009a3b9c43e404d89623e644b540258012009445c828b13bd00ce0868932805b12c409c8178804b13e42404005800a065409e82eb001e00cc012849d135212c453c804d14e9009636b8d99005a00cc007813d0e663e0c012402d805a00cc50e402d801e00cc4d585b9005a1ccc007803313561b5c6cc80db150a) (ReplayFast.packedGroup 3 0x2c1908009000e0042005c0150012004c003c00d0046003c005801d00360a5417c80251b62001c014813c802b042c009c13d0026009c006802300420de40048015071e01242598017001e0e0c1da8025036e198c32c8d9f176a00d200bc00d0046002c5de8031003900560048013004e0084006802300020124071800b003a00641c183b5004a0d5c11b808c80270024142802c801b0024009800f050e00340134013802a010400982c90049004e0048059002e012402f801d0026014c30c8021094a007c0138e511b3e195c0598034803f2fa406682810cc633f46ce85750aee2b8c6d485011d1a164c08d40158012))) (q (ReplayFast.packedGroup 2 0x846e68ae70ae6198c332869305ba3d2c1954009800a000c02d8007001a008c0208001009204d41bb81930006011417e82951b9a2b9c2b986630cca1a4c1ac82dd065607d413881f3004d000e0018027008a003c1a6800d00460dbc0038041068a1a843478001009207141708dd900410006000813c800f) (q (ReplayFast.packedGroup 1 0x2401a8355001a008c0038041000201241bb82fd052a027c0228009006a0d540068023000e01040008049026a0ddc0c9800305fa0a5401383830c32) (ReplayFast.packedGroup 0 0x5008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20518 : (runProg 6 (evenMask 217) (s20518,get4 s20518 0) p20518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h43 h56 h62 h64 h80 h84 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s20518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4454 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z5420,Z979,Z979⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6512,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u62 Z3175 62)⟩,⟨⟨Z141,(R (R (R Z4764 u56 56) u72 72) u120 120),Z141,Z141⟩,⟨(R u24 Z1204 24),(R (R (R Z5743 u56 56) u112 112) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u45 Z2297 45),Z6811,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3524⟩,⟨⟨Z475,Z4965,Z475,Z475⟩,⟨Z1419,Z6078,Z1419,Z1419⟩,⟨(R u49 Z2527 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3823⟩,⟨⟨Z605,(R Z5196 u84 84),Z605,Z605⟩,⟨(R u93 Z1580 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u103 Z2830 103),Z7734,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4168 u43 43)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4539 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R (R Z5490 u56 56) u120 120),Z999,Z999⟩,⟨Z2156,(R Z6568 u64 64),Z2156,Z2156⟩,Z3323⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R Z4800 u72 72),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1293 93),(R (R (R Z5859 u43 43) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6855 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3614⟩,⟨⟨Z503,(R (R Z5016 u100 100) u112 112),Z503,Z503⟩,⟨(R u124 Z1458 124),Z6130,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2574,(R (R Z7451 u16 16) u80 80),Z2574,Z2574⟩,Z3873⟩,⟨⟨(R Z695 u16 16),(R (R Z5254 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6336 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u124 Z2987 124),(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4657 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2187,Z6640,Z2187,Z2187⟩,Z3378⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1353,Z5988,Z1353,Z1353⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7106 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3651⟩,⟨⟨Z543,(R (R (R Z5084 u56 56) u84 84) u120 120),Z543,Z543⟩,⟨(R u93 Z1494 93),Z6180,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2613 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3999 u72 72)⟩,⟨⟨Z776,(R Z5314 u84 84),Z776,Z776⟩,⟨(R u102 Z1756 102),Z6378,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3038,(R (R (R Z4300 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4735 u72 72) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R (R Z5649 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2238,(R (R Z6733 u16 16) u80 80),Z2238,Z2238⟩,Z3460⟩,⟨⟨Z354,(R (R Z4917 u56 56) u120 120),Z354,Z354⟩,⟨Z1383,Z6030,Z1383,Z1383⟩,⟨(R u113 Z2508 113),(R Z7247 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3763⟩,⟨⟨Z568,Z5141,Z568,Z568⟩,⟨(R u93 Z1527 93),Z6238,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2708 113),(R Z7556 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4062⟩,⟨⟨Z908,(R Z5351 u84 84),Z908,Z908⟩,⟨Z1827,Z6426,Z1827,Z1827⟩,(R u124 Z3090 124),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4492 u43 43),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z985 u84 84),(R (R Z5427 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6532 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3211⟩,⟨⟨Z161,(R Z4770 u72 72),Z161,Z161⟩,⟨(R u24 Z1212 24),(R (R Z5769 u100 100) u112 112),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2314 109),Z6829,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3550⟩,⟨⟨Z488,(R (R Z4975 u56 56) u120 120),Z488,Z488⟩,⟨Z1427,Z6086,Z1427,Z1427⟩,⟨(R u49 Z2531 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3847⟩,⟨⟨(R Z614 u80 80),(R Z5207 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2895 49),(R Z7758 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4563 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R (R Z5505 u56 56) u120 120),Z1003,Z1003⟩,⟨Z2164,Z6580,Z2164,Z2164⟩,Z3328⟩,⟨⟨(R Z244 u101 101),(R Z4814 u72 72),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1322,Z5958,Z1322,Z1322⟩,⟨(R u109 Z2362 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3620⟩,⟨⟨Z507,(R (R (R Z5043 u43 43) u56 56) u120 120),Z507,Z507⟩,⟨(R u29 Z1475 29),Z6142,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2578 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3878⟩,⟨⟨(R Z719 u80 80),(R (R Z5264 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z3020 u43 43) u60 60),(R Z4264 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4675 u43 43) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2219,(R Z6652 u64 64),Z2219,Z2219⟩,Z3413⟩,⟨⟨Z302,(R (R (R Z4855 u56 56) u72 72) u120 120),Z302,Z302⟩,⟨Z1357,Z5996,Z1357,Z1357⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7189 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3726⟩,⟨⟨Z551,Z5091,Z551,Z551⟩,⟨(R u93 Z1499 93),Z6198,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2617 113),Z7490,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4027 u43 43) u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5322 u84 84) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1786 u39 39) u43 43),Z6386,(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,Z3051,Z4315⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4740 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1152 24),(R (R Z5689 u56 56) u120 120),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2242,(R (R Z6779 u16 16) u80 80),Z2242,Z2242⟩,Z3467⟩,⟨⟨(R u1 Z408 1),Z4936,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R Z6042 u16 16) u80 80),Z1403,Z1403⟩,⟨(R u113 Z2512 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3774⟩,⟨⟨Z575,(R Z5150 u100 100),Z575,Z575⟩,⟨(R u93 Z1532 93),Z6258,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 Z2743 62),(R Z7587 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z4080⟩,⟨⟨Z929,(R (R (R Z5359 u56 56) u84 84) u120 120),Z929,Z929⟩,⟨Z1834,Z6434,Z1834,Z1834⟩,(R u124 Z3095 124),(R (R Z4405 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z5439 u56 56) u120 120),Z991,Z991⟩,⟨(R u109 Z2115 109),Z6544,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3258⟩,⟨⟨Z165,(R Z4777 u72 72),Z165,Z165⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5778 u43 43) u100 100),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 Z2320 109),(R Z6838 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3574⟩,⟨⟨Z495,(R (R Z4998 u56 56) u120 120),Z495,Z495⟩,⟨Z1442,Z6096,Z1442,Z1442⟩,⟨(R u113 Z2551 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3853⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5225 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u62 Z2952 62),Z4227⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4572 u100 100) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),Z5525,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2176,Z6590,Z2176,Z2176⟩,Z3351⟩,⟨⟨Z258,(R (R (R Z4822 u56 56) u72 72) u120 120),Z258,Z258⟩,⟨Z1329,Z5968,Z1329,Z1329⟩,⟨(R u45 Z2386 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3637⟩,⟨⟨Z511,Z5060,Z511,Z511⟩,⟨(R u93 Z1486 93),Z6152,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2588 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩,⟨⟨(R Z745 u16 16),(R Z5276 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6352,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z3028 124),(R Z4272 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4691 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1111 24),(R Z5610 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2224,Z6668,Z2224,Z2224⟩,Z3427⟩,⟨⟨Z321,(R (R (R Z4885 u56 56) u72 72) u120 120),Z321,Z321⟩,⟨Z1363,Z6012,Z1363,Z1363⟩,⟨(R u49 Z2494 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3739⟩,⟨⟨Z558,Z5104,Z558,Z558⟩,⟨(R u29 Z1503 29),Z6210,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7512,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,(R (R (R Z4033 u56 56) u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5330 u84 84) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z6398 u64 64),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,(R u124 Z3082 124),Z4326⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4747 u56 56) u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R Z5710 u100 100),Z1161,Z1161⟩,⟨Z2260,(R (R Z6784 u16 16) u80 80),Z2260,Z2260⟩,Z3493⟩,⟨⟨(R u65 Z446 65),(R Z4945 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z6050,Z1409,Z1409⟩,⟨(R u113 Z2517 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3799⟩,⟨⟨Z585,(R (R Z5174 u56 56) u120 120),Z585,Z585⟩,⟨(R u29 Z1556 29),Z6276,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7688,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z4100 u43 43)⟩,⟨⟨(R Z933 u84 84),(R (R Z5375 u84 84) u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6446 u64 64),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u124 Z3100 124),Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4535 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),Z5457,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2136,Z6554,Z2136,Z2136⟩,(R u124 Z3297 124)⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4788 u72 72) u84 84),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1281 93),(R Z5842 u43 43),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6847 u64 64),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3589⟩,⟨⟨Z499,(R Z5007 u112 112),Z499,Z499⟩,⟨(R u124 Z1449 124),Z6116,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2555 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3857⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5243 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,(R (R Z6328 u16 16) u80 80),Z1645,Z1645⟩,(R Z2970 u60 60),(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4588 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2183,(R Z6600 u64 64),Z2183,Z2183⟩,Z3359⟩,⟨⟨Z281,(R (R (R Z4834 u56 56) u72 72) u120 120),Z281,Z281⟩,⟨Z1347,Z5976,Z1347,Z1347⟩,⟨(R u109 Z2421 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3644⟩,⟨⟨(R Z536 u43 43),(R Z5073 u84 84),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u93 Z1490 93),Z6170,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2602 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R Z771 u80 80),(R Z5302 u43 43),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1735 u38 38),Z6366,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u124 Z3032 124),(R (R Z4290 u43 43) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4719 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R (R Z5634 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2232,(R Z6700 u64 64),Z2232,Z2232⟩,Z3452⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1376,Z6020,Z1376,Z1376⟩,⟨(R u49 Z2502 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3759⟩,⟨⟨Z562,(R Z5117 u100 100),Z562,Z562⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6224,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7530 u64 64),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,(R Z4048 u72 72)⟩,⟨⟨Z904,(R Z5339 u84 84),Z904,Z904⟩,⟨Z1820,Z6412,Z1820,Z1820⟩,(R u124 Z3086 124),(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4753 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R Z5734 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2272,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2272,Z2272⟩,Z3500⟩,⟨⟨Z460,(R Z4951 u84 84),Z460,Z460⟩,⟨Z1414,Z6066,Z1414,Z1414⟩,⟨(R u49 Z2523 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3816⟩,⟨⟨Z594,(R (R (R Z5183 u56 56) u112 112) u120 120),Z594,Z594⟩,⟨(R u29 Z1566 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7704 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4126 u84 84)⟩,⟨⟨Z957,(R (R (R Z5403 u43 43) u84 84) u112 112),Z957,Z957⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6500,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u124 Z3104 124),Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4475 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z5424,Z980,Z980⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6524,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z158,(R Z4767 u72 72),Z158,Z158⟩,⟨(R u24 Z1206 24),(R Z5746 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2302 45),Z6812,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3545⟩,⟨⟨Z478,Z4966,Z478,Z478⟩,⟨Z1421,Z6080,Z1421,Z1421⟩,⟨(R u49 Z2528 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3830⟩,⟨⟨Z606,(R Z5197 u84 84),Z606,Z606⟩,⟨(R u93 Z1581 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u103 Z2832 103),Z7735,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4540 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1000 24),Z5493,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2157,Z6574,Z2157,Z2157⟩,Z3324⟩,⟨⟨(R u1 Z195 1),(R Z4802 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1304,Z1304⟩,⟨(R u45 Z2336 45),Z6863,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3615⟩,⟨⟨Z504,(R (R (R Z5017 u56 56) u100 100) u120 120),Z504,Z504⟩,⟨(R Z1460 u84 84),Z6132,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2575,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3874⟩,⟨⟨Z714,(R Z5258 u100 100),Z714,Z714⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6340 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u124 Z2988 124),(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4658 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z5571,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2188,Z6644,Z2188,Z2188⟩,Z3382⟩,⟨⟨(R u102 Z292 102),(R Z4848 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1354,Z5990,Z1354,Z1354⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7169 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3656⟩,⟨⟨Z545,(R Z5087 u84 84),Z545,Z545⟩,⟨(R u93 Z1495 93),Z6182,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2614 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4003 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5316 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1757 102),Z6380,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3041,(R Z4311 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4737 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5658 u112 112),Z1148,Z1148⟩,⟨Z2239,(R (R Z6749 u16 16) u80 80),Z2239,Z2239⟩,Z3462⟩,⟨⟨(R u24 Z356 24),Z4920,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u113 Z2509 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3764⟩,⟨⟨Z569,(R Z5143 u112 112),Z569,Z569⟩,⟨(R u93 Z1528 93),Z6244,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2720 113),Z7578,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4071⟩,⟨⟨Z926,(R (R Z5353 u84 84) u100 100),Z926,Z926⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,(R u124 Z3091 124),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4498 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z986 u84 84),Z5430,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z2022 103),Z6534,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3228⟩,⟨⟨Z162,(R Z4771 u72 72),Z162,Z162⟩,⟨(R u24 Z1213 24),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2316 109),Z6830,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3555⟩,⟨⟨Z489,Z4978,Z489,Z489⟩,⟨Z1430,Z6088,Z1430,Z1430⟩,⟨(R u49 Z2532 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3848⟩,⟨⟨Z615,Z5211,Z615,Z615⟩,⟨(R u93 Z1591 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2939 113),Z7776,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4194⟩⟩,⟨⟨⟨Z35,(R Z4564 u100 100),Z35,Z35⟩,⟨Z1004,(R (R Z5517 u56 56) u120 120),Z1004,Z1004⟩,⟨Z2166,Z6584,Z2166,Z2166⟩,Z3331⟩,⟨⟨Z247,(R Z4815 u72 72),Z247,Z247⟩,⟨Z1323,Z5960,Z1323,Z1323⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3632⟩,⟨⟨Z508,(R Z5046 u43 43),Z508,Z508⟩,⟨(R (R u29 Z1483 29) u61 61),Z6144,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2579 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩,⟨⟨(R Z720 u80 80),Z5267,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z3022 u43 43) u60 60),(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4678 u43 43) u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5583 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2220,Z6656,Z2220,Z2220⟩,Z3417⟩,⟨⟨Z305,(R (R Z4861 u72 72) u100 100),Z305,Z305⟩,⟨Z1358,Z6004,Z1358,Z1358⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7191 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3729⟩,⟨⟨Z554,Z5095,Z554,Z554⟩,⟨Z1500,Z6200,Z1500,Z1500⟩,⟨Z2626,Z7495,Z2626,Z2626⟩,(R (R Z4028 u43 43) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1787 u39 39) u43 43),Z6388,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,(R u124 Z3079 124),Z4316⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4741 u72 72) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z5694 u43 43) u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2253,(R (R Z6780 u16 16) u80 80),Z2253,Z2253⟩,Z3488⟩,⟨⟨(R u1 Z420 1),(R Z4938 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1406,(R (R Z6044 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u113 Z2513 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3793⟩,⟨⟨Z579,(R (R (R Z5153 u56 56) u100 100) u120 120),Z579,Z579⟩,⟨(R u93 Z1534 93),Z6260,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7602,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z4084 u100 100)⟩,⟨⟨(R Z930 u84 84),(R (R Z5363 u84 84) u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1838,Z6436,Z1838,Z1838⟩,(R u124 Z3096 124),(R (R Z4406 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4531 u43 43),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z5447,Z992,Z992⟩,⟨(R u109 Z2116 109),Z6546,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3260⟩,⟨⟨Z166,(R (R (R Z4780 u56 56) u72 72) u120 120),Z166,Z166⟩,⟨Z1254,(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2321 109),Z6839,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3575⟩,⟨⟨Z496,(R Z5002 u100 100),Z496,Z496⟩,⟨(R u124 Z1443 124),Z6106,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2552 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5228,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u62 Z2953 62),(R Z4231 u43 43)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4573 u56 56) u100 100) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),(R (R Z5528 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2177,Z6592,Z2177,Z2177⟩,Z3352⟩,⟨⟨Z261,(R Z4827 u72 72),Z261,Z261⟩,⟨Z1330,(R (R Z5970 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u45 Z2398 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3639⟩,⟨⟨Z512,(R Z5063 u100 100),Z512,Z512⟩,⟨(R u93 Z1487 93),Z6154,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2589 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩,⟨⟨(R Z746 u16 16),(R (R Z5294 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,(R u124 Z3029 124),(R (R Z4276 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5612 u100 100) u112 112),Z1114,Z1114⟩,⟨Z2229,(R Z6672 u64 64),Z2229,Z2229⟩,Z3430⟩,⟨⟨(R Z323 u39 39),(R Z4888 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1368,Z6014,Z1368,Z1368⟩,⟨(R u49 Z2496 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3741⟩,⟨⟨Z559,(R Z5105 u100 100),Z559,Z559⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6212,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2651 u56 56),Z7516,(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨Z883,(R (R Z5334 u43 43) u84 84),Z883,Z883⟩,⟨(R u103 Z1808 103),(R Z6400 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 Z3083 124),Z4327⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4750 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5712 u100 100) u112 112),Z1167,Z1167⟩,⟨(R (R Z2263 u43 43) u60 60),(R (R Z6786 u16 16) u80 80),(R (R Z2263 u43 43) u60 60),(R (R Z2263 u43 43) u60 60)⟩,Z3495⟩,⟨⟨(R u65 Z447 65),(R (R Z4946 u43 43) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z6052,Z1410,Z1410⟩,⟨(R u113 Z2519 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3800⟩,⟨⟨Z589,Z5177,Z589,Z589⟩,⟨(R u29 Z1557 29),Z6278,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2787,Z7694,Z2787,Z2787⟩,(R (R Z4105 u56 56) u120 120)⟩,⟨⟨Z934,(R (R (R Z5376 u43 43) u84 84) u100 100),Z934,Z934⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6448 u64 64),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u124 Z3101 124),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4536 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z996 24),(R Z5459 u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2150,Z6556,Z2150,Z2150⟩,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z4789 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1286 93),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2330 45),Z6849,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3591⟩,⟨⟨Z500,(R (R Z5008 u56 56) u120 120),Z500,Z500⟩,⟨Z1451,Z6118,Z1451,Z1451⟩,⟨(R u113 Z2556 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3861⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5246,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6330 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u124 Z2975 124),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4651 u43 43),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R Z5544 u100 100),Z1065,Z1065⟩,⟨Z2184,Z6632,Z2184,Z2184⟩,Z3372⟩,⟨⟨(R u102 Z282 102),(R Z4837 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1348,Z5978,Z1348,Z1348⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3645⟩,⟨⟨(R Z538 u43 43),(R Z5074 u84 84),(R Z538 u43 43),(R Z538 u43 43)⟩,⟨(R u93 Z1491 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2603 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3983 u72 72)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5303 u56 56) u112 112) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1736,Z6368,Z1736,Z1736⟩,(R u124 Z3033 124),(R (R Z4291 u43 43) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4720 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5639 u43 43) u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2235,(R Z6708 u64 64),Z2235,Z2235⟩,Z3454⟩,⟨⟨(R u103 Z345 103),Z4910,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,Z6022,Z1380,Z1380⟩,⟨(R u49 Z2505 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3760⟩,⟨⟨Z563,(R (R Z5123 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1508 29),(R Z6230 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7536,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,Z4055⟩,⟨⟨Z905,(R (R Z5342 u84 84) u100 100),Z905,Z905⟩,⟨Z1821,Z6414,Z1821,Z1821⟩,(R u124 Z3087 124),(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4755 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),Z5737,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u124 Z2278 124),Z6803,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3501⟩,⟨⟨Z466,Z4959,Z466,Z466⟩,⟨Z1415,Z6068,Z1415,Z1415⟩,⟨(R u49 Z2524 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3818⟩,⟨⟨Z595,(R (R Z5189 u56 56) u120 120),Z595,Z595⟩,⟨(R u29 Z1567 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2813 u39 39),(R Z7717 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩,(R Z4128 u84 84)⟩,⟨⟨Z959,(R (R (R (R Z5404 u43 43) u56 56) u84 84) u120 120),Z959,Z959⟩,⟨(R u102 Z1968 102),Z6506,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4447 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4487,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z983 u84 84),(R Z5425 u43 43),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6528,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z159,(R (R Z4768 u72 72) u84 84),Z159,Z159⟩,⟨(R u24 Z1207 24),(R (R Z5749 u56 56) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6815,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3546⟩,⟨⟨Z483,(R Z4969 u100 100),Z483,Z483⟩,⟨Z1424,Z6082,Z1424,Z1424⟩,⟨(R u49 Z2529 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3842⟩,⟨⟨Z611,(R (R Z5202 u43 43) u84 84),Z611,Z611⟩,⟨(R u93 Z1582 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u103 Z2833 103),(R Z7740 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),(R (R (R Z5495 u43 43) u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2158,Z6576,Z2158,Z2158⟩,Z3325⟩,⟨⟨(R u65 Z221 65),(R Z4806 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6868 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3618⟩,⟨⟨Z505,(R (R Z5038 u56 56) u120 120),Z505,Z505⟩,⟨(R u29 Z1471 29),Z6134,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2576 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3875⟩,⟨⟨Z715,(R Z5262 u43 43),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6342 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2997 u126 126),(R Z4260 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4659 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R (R Z5572 u43 43) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2217,Z6648,Z2217,Z2217⟩,Z3384⟩,⟨⟨(R u102 Z293 102),(R (R Z4849 u72 72) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1355,Z5992,Z1355,Z1355⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3708⟩,⟨⟨Z547,Z5088,Z547,Z547⟩,⟨(R u93 Z1496 93),Z6192,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2615 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5317 u84 84) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u100 100),Z6382,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3043,(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4738 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1149 24),(R (R Z5659 u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2240,(R (R Z6764 u16 16) u80 80),Z2240,Z2240⟩,Z3463⟩,⟨⟨(R u24 Z359 24),(R Z4921 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1395,Z6036,Z1395,Z1395⟩,⟨(R u113 Z2510 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3767⟩,⟨⟨Z573,(R (R Z5144 u56 56) u120 120),Z573,Z573⟩,⟨(R u93 Z1529 93),Z6252,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2731 u101 101),Z7581,(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z4075⟩,⟨⟨Z927,(R (R Z5357 u43 43) u84 84),Z927,Z927⟩,⟨Z1832,Z6430,Z1832,Z1832⟩,(R u124 Z3092 124),(R Z4400 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4515 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z988,Z5432,Z988,Z988⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6536,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z163,(R Z4772 u72 72),Z163,Z163⟩,⟨(R u24 Z1215 24),(R Z5773 u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2317 109),Z6832,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3566⟩,⟨⟨Z491,(R Z4981 u100 100),Z491,Z491⟩,⟨(R Z1437 u60 60),Z6090,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2549 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3850⟩,⟨⟨(R Z616 u80 80),(R (R Z5218 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2942,(R Z7786 u64 64),Z2942,Z2942⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4567 u43 43) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z5521,Z1005,Z1005⟩,⟨Z2171,Z6586,Z2171,Z2171⟩,Z3337⟩,⟨⟨Z249,(R (R Z4816 u72 72) u100 100),Z249,Z249⟩,⟨Z1327,Z5962,Z1327,Z1327⟩,⟨Z2382,(R (R Z6932 u16 16) u80 80),Z2382,Z2382⟩,Z3633⟩,⟨⟨Z509,(R (R (R Z5047 u56 56) u112 112) u120 120),Z509,Z509⟩,⟨(R u93 Z1484 93),Z6146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩,⟨⟨(R Z721 u80 80),(R Z5270 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z3023 u43 43) u60 60),(R Z4268 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4679 u43 43) u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1107 24),(R (R Z5594 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2222,Z6660,Z2222,Z2222⟩,Z3422⟩,⟨⟨Z308,(R (R (R (R Z4864 u56 56) u72 72) u100 100) u120 120),Z308,Z308⟩,⟨Z1359,Z6006,Z1359,Z1359⟩,⟨(R u49 Z2490 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3733⟩,⟨⟨Z556,(R (R Z5098 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1501 29),Z6206,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2628,Z7498,Z2628,Z2628⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5328 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z6392,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u124 Z3080 124),Z4318⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4744 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2255,(R (R Z6782 u16 16) u80 80),Z2255,Z2255⟩,Z3489⟩,⟨⟨(R u65 Z434 65),(R Z4939 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z6046,Z1407,Z1407⟩,⟨(R u113 Z2514 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3794⟩,⟨⟨Z580,(R Z5156 u100 100),Z580,Z580⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,⟨(R u102 Z2770 102),(R Z7617 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4095⟩,⟨⟨(R Z931 u84 84),(R (R Z5368 u84 84) u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1840 u40 40),Z6438,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u124 Z3097 124),(R (R Z4407 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4532 u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z5450 u56 56) u120 120),Z993,Z993⟩,⟨(R u109 Z2121 109),Z6548,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3261⟩,⟨⟨Z167,(R (R Z4785 u72 72) u84 84),Z167,Z167⟩,⟨(R u29 Z1255 29),(R (R (R Z5785 u56 56) u100 100) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2323 109),Z6841,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3581⟩,⟨⟨Z497,Z5005,Z497,Z497⟩,⟨Z1445,(R (R Z6110 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u113 Z2553 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3855⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5231 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R (R Z6324 u16 16) u80 80),Z1606,Z1606⟩,(R u62 Z2963 62),(R Z4232 u43 43)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R Z5532 u100 100),Z1009,Z1009⟩,⟨Z2180,Z6596,Z2180,Z2180⟩,Z3353⟩,⟨⟨Z268,(R Z4831 u72 72),Z268,Z268⟩,⟨Z1335,(R (R Z5972 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3641⟩,⟨⟨Z518,Z5066,Z518,Z518⟩,⟨(R u93 Z1488 93),Z6156,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2590 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3886⟩,⟨⟨(R Z747 u16 16),Z5297,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u38 38),Z6362,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u124 Z3030 124),(R Z4286 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4695 u56 56) u112 112) u120 120),Z88,Z88⟩,⟨Z1140,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1140,Z1140⟩,⟨Z2230,Z6676,Z2230,Z2230⟩,Z3434⟩,⟨⟨(R u103 Z341 103),(R (R (R (R Z4890 u43 43) u56 56) u72 72) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,Z6016,Z1369,Z1369⟩,⟨(R u49 Z2497 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3756⟩,⟨⟨Z560,(R (R Z5111 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1505 29),Z6216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2652 u60 60),(R Z7521 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨Z894,(R (R Z5335 u84 84) u112 112),Z894,Z894⟩,⟨(R u103 Z1809 103),Z6406,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z3084 124),(R Z4347 u43 43)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4751 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R (R (R Z5713 u56 56) u100 100) u120 120),Z1193,Z1193⟩,⟨(R (R Z2266 u43 43) u60 60),(R (R Z6787 u16 16) u80 80),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,Z3496⟩,⟨⟨Z455,(R (R Z4947 u84 84) u112 112),Z455,Z455⟩,⟨Z1411,Z6062,Z1411,Z1411⟩,⟨(R u113 Z2521 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3811⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5179 u43 43) u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1564 29),Z6282,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2802,(R Z7696 u64 64),Z2802,Z2802⟩,(R (R Z4107 u56 56) u120 120)⟩,⟨⟨Z936,(R (R (R (R Z5378 u56 56) u84 84) u100 100) u120 120),Z936,Z936⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6496,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u124 Z3102 124),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4537 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,(R (R Z5460 u56 56) u120 120),Z997,Z997⟩,⟨Z2151,Z6560,Z2151,Z2151⟩,Z3317⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R (R Z4795 u56 56) u72 72) u84 84) u120 120),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1287 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6850,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3596⟩,⟨⟨Z501,Z5011,Z501,Z501⟩,⟨(R u124 Z1452 124),Z6120,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2557 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3866⟩,⟨⟨Z671,Z5247,Z671,Z671⟩,⟨(R Z1655 u80 80),(R (R Z6332 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u124 Z2976 124),Z4251⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4655 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5547 u56 56) u100 100) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2185,Z6636,Z2185,Z2185⟩,Z3373⟩,⟨⟨(R u102 Z283 102),(R Z4838 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1349,Z5980,Z1349,Z1349⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3647⟩,⟨⟨Z539,(R Z5075 u84 84),Z539,Z539⟩,⟨(R u93 Z1492 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2604 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R Z773 u80 80),(R (R Z5309 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1737 u38 38),Z6374,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u124 Z3034 124),(R (R Z4296 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4733 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R Z5642 u43 43),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2236,(R (R Z6716 u16 16) u80 80),Z2236,Z2236⟩,Z3456⟩,⟨⟨(R u103 Z346 103),(R Z4911 u100 100),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1381,Z6024,Z1381,Z1381⟩,⟨(R u113 Z2506 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3761⟩,⟨⟨Z565,(R Z5133 u112 112),Z565,Z565⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6232 u64 64),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2682 49),(R Z7538 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4058 u84 84)⟩,⟨⟨Z906,(R Z5345 u84 84),Z906,Z906⟩,⟨Z1822,Z6416,Z1822,Z1822⟩,(R u124 Z3088 124),Z4366⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4758 u72 72) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1202 24),(R (R Z5738 u43 43) u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u124 Z2284 124),(R Z6805 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3505⟩,⟨⟨Z471,(R Z4960 u43 43),Z471,Z471⟩,⟨Z1416,Z6074,Z1416,Z1416⟩,⟨(R u49 Z2525 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3820⟩,⟨⟨Z599,(R Z5193 u84 84),Z599,Z599⟩,⟨(R u29 Z1568 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u103 Z2827 103),(R Z7726 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4130⟩,⟨⟨Z960,(R (R Z5407 u43 43) u84 84),Z960,Z960⟩,⟨(R u102 Z1969 102),Z6508,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4451 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4491 u43 43),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z984 u84 84),(R Z5426 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z6530 u64 64),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z160,(R Z4769 u72 72),Z160,Z160⟩,⟨(R u24 Z1209 24),(R (R Z5768 u43 43) u100 100),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2313 109),(R Z6817 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3547⟩,⟨⟨Z486,Z4972,Z486,Z486⟩,⟨Z1425,Z6084,Z1425,Z1425⟩,⟨(R u49 Z2530 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3843⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5204 u56 56) u84 84) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2835 u120 120),Z7748,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4552,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2159,Z6578,Z2159,Z2159⟩,Z3326⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z5956,Z1321,Z1321⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6873 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3619⟩,⟨⟨Z506,Z5041,Z506,Z506⟩,⟨(R u29 Z1473 29),Z6136,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2577 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3876⟩,⟨⟨(R Z718 u80 80),(R Z5263 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6344 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2999,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R (R (R Z5573 u43 43) u56 56) u120 120),Z1095,Z1095⟩,⟨Z2218,(R Z6650 u64 64),Z2218,Z2218⟩,Z3385⟩,⟨⟨Z300,(R Z4852 u72 72),Z300,Z300⟩,⟨Z1356,Z5994,Z1356,Z1356⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7188 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3710⟩,⟨⟨Z548,Z5090,Z548,Z548⟩,⟨(R u93 Z1497 93),Z6196,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4023 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5321 u43 43) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z6384,Z1765,Z1765⟩,Z3044,Z4314⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4739 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1151 24),(R (R (R Z5668 u56 56) u100 100) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2241,(R Z6778 u64 64),Z2241,Z2241⟩,Z3465⟩,⟨⟨(R u24 Z365 24),(R (R Z4933 u56 56) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1400,Z6038,Z1400,Z1400⟩,⟨(R u113 Z2511 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3769⟩,⟨⟨Z574,Z5147,Z574,Z574⟩,⟨(R u93 Z1531 93),Z6256,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2734,Z7582,Z2734,Z2734⟩,Z4079⟩,⟨⟨Z928,(R (R Z5358 u84 84) u112 112),Z928,Z928⟩,⟨Z1833,Z6432,Z1833,Z1833⟩,(R u124 Z3093 124),(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),Z5436,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z2110 109),Z6542,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z164,(R Z4773 u72 72),Z164,Z164⟩,⟨(R u24 Z1218 24),(R (R (R (R Z5775 u43 43) u56 56) u100 100) u120 120),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2318 109),Z6836,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3572⟩,⟨⟨Z492,(R Z4997 u112 112),Z492,Z492⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨(R u113 Z2550 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3852⟩,⟨⟨(R Z617 u80 80),Z5224,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2946,(R Z7831 u64 64),Z2946,Z2946⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4568 u43 43) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),(R Z5522 u100 100),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2175,Z6588,Z2175,Z2175⟩,Z3339⟩,⟨⟨Z255,(R Z4819 u72 72),Z255,Z255⟩,⟨Z1328,Z5964,Z1328,Z1328⟩,⟨(R u45 Z2385 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3635⟩,⟨⟨Z510,(R (R Z5053 u56 56) u120 120),Z510,Z510⟩,⟨(R u93 Z1485 93),Z6148,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2587 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩,⟨⟨Z722,(R (R (R Z5273 u56 56) u100 100) u120 120),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6350,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3024 u43 43) u60 60),(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4680 u43 43) u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),(R (R Z5604 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2223,Z6664,Z2223,Z2223⟩,Z3424⟩,⟨⟨Z317,(R (R Z4884 u72 72) u112 112),Z317,Z317⟩,⟨Z1360,Z6008,Z1360,Z1360⟩,⟨(R u49 Z2493 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3735⟩,⟨⟨Z557,Z5101,Z557,Z557⟩,⟨(R u29 Z1502 29),Z6208,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7500 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5329 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1789 u43 43),Z6396,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u124 Z3081 124),Z4322⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4746 u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1158 24),(R (R Z5704 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2257,(R (R Z6783 u16 16) u80 80),Z2257,Z2257⟩,Z3491⟩,⟨⟨(R u65 Z441 65),(R (R Z4942 u84 84) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z6048,Z1408,Z1408⟩,⟨(R u113 Z2516 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3797⟩,⟨⟨Z581,(R Z5172 u43 43),Z581,Z581⟩,⟨(R u29 Z1554 29),Z6272,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u102 Z2779 102),(R Z7629 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩,(R Z4099 u43 43)⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5369 u56 56) u84 84) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6444,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u124 Z3098 124),(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4534 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z994 24),Z5453,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z2122 109),Z6552,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3263⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4787 u72 72) u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1278,(R (R (R Z5839 u43 43) u56 56) u120 120),Z1278,Z1278⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3582⟩,⟨⟨Z498,(R Z5006 u43 43),Z498,Z498⟩,⟨(R u124 Z1446 124),Z6114,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2554 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3856⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5237 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6326 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u62 Z2965 62),(R (R Z4237 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4587 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R Z5537 u112 112),Z1042,Z1042⟩,⟨Z2182,(R Z6598 u64 64),Z2182,Z2182⟩,Z3357⟩,⟨⟨(R Z270 u38 38),(R (R Z4833 u72 72) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1341,Z5974,Z1341,Z1341⟩,⟨(R u109 Z2420 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3642⟩,⟨⟨Z524,(R (R Z5069 u56 56) u120 120),Z524,Z524⟩,⟨(R u93 Z1489 93),(R Z6168 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3975 u72 72)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5299 u43 43) u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u38 38),Z6364,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u124 Z3031 124),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R Z5616 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2231,Z6680,Z2231,Z2231⟩,Z3451⟩,⟨⟨(R u103 Z342 103),(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,Z6018,Z1370,Z1370⟩,⟨(R u49 Z2500 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3758⟩,⟨⟨Z561,Z5114,Z561,Z561⟩,⟨(R u29 Z1506 29),Z6218,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7522,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨Z897,(R (R (R Z5336 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨(R Z1815 u100 100),Z6408,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u124 Z3085 124),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4752 u72 72) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R Z5716 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u124 Z2271 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3498⟩,⟨⟨Z459,(R (R (R Z4948 u56 56) u84 84) u120 120),Z459,Z459⟩,⟨Z1413,Z6064,Z1413,Z1413⟩,⟨Z2522,(R (R Z7406 u16 16) u80 80),Z2522,Z2522⟩,Z3813⟩,⟨⟨Z593,(R Z5182 u43 43),Z593,Z593⟩,⟨(R u29 Z1565 29),Z6284,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2805,Z7702,Z2805,Z2805⟩,Z4119⟩,⟨⟨Z941,(R (R (R Z5399 u56 56) u84 84) u120 120),Z941,Z941⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6498,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u124 Z3103 124),(R Z4431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4538 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,(R (R (R Z5469 u56 56) u100 100) u120 120),Z998,Z998⟩,⟨Z2152,Z6564,Z2152,Z2152⟩,Z3318⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R Z4799 u72 72),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5853 u43 43) u56 56) u112 112) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2333 45),Z6853,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨Z502,(R Z5014 u100 100),Z502,Z502⟩,⟨(R u124 Z1455 124),Z6126,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2558 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3868⟩,⟨⟨(R Z694 u16 16),(R Z5248 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6334 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u124 Z2986 124),(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4656 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z5550 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2186,Z6638,Z2186,Z2186⟩,Z3375⟩,⟨⟨Z290,(R (R Z4844 u72 72) u112 112),Z290,Z290⟩,⟨Z1350,Z5986,Z1350,Z1350⟩,⟨(R u109 Z2424 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3649⟩,⟨⟨Z542,(R Z5081 u84 84),Z542,Z542⟩,⟨(R u93 Z1493 93),Z6178,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2605 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3990 u72 72)⟩,⟨⟨(R Z774 u80 80),(R Z5313 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1755 102),Z6376,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u124 Z3035 124),(R (R (R Z4298 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4734 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1146,Z1146⟩,⟨Z2237,Z6724,Z2237,Z2237⟩,Z3458⟩,⟨⟨(R Z347 u72 72),(R Z4916 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1382,(R Z6026 u64 64),Z1382,Z1382⟩,⟨(R u113 Z2507 113),(R Z7214 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3762⟩,⟨⟨Z567,(R (R Z5134 u56 56) u120 120),Z567,Z567⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6233 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2688 49),(R Z7551 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4060 u84 84)⟩,⟨⟨Z907,(R (R (R Z5348 u56 56) u84 84) u120 120),Z907,Z907⟩,⟨Z1826,Z6424,Z1826,Z1826⟩,(R u124 Z3089 124),Z4367⟩⟩,⟨⟨⟨Z139,(R Z4761 u72 72),Z139,Z139⟩,⟨(R u24 Z1203 24),(R (R (R Z5739 u43 43) u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6808,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3506⟩,⟨⟨Z472,(R (R Z4962 u56 56) u120 120),Z472,Z472⟩,⟨Z1418,Z6076,Z1418,Z1418⟩,⟨(R u49 Z2526 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3821⟩,⟨⟨Z600,(R Z5194 u84 84),Z600,Z600⟩,⟨(R u29 Z1569 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u103 Z2829 103),(R Z7731 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4148⟩,⟨⟨Z962,(R (R (R (R Z5408 u56 56) u84 84) u112 112) u120 120),Z962,Z962⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6510,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4452 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20518 ok20518)
