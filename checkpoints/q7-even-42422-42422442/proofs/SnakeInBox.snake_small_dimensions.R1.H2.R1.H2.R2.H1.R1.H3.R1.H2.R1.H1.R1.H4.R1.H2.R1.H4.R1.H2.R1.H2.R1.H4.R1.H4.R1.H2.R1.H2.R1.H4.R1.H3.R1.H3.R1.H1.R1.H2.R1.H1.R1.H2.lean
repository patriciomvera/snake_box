import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s40427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566525) (lf 9076536755975767752724) (lf 57349)) (node (lf 105014031999119) (lf 109964249595968) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558540946620442) (lf 139649252048936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 747682760361295894) (lf 15101304989) (lf 15101304989))) (node (node (lf 92918464454791) (lf 3490073) (lf 9076545771971115532324) (lf 92918464454791)) (node (lf 7046766631) (lf 92368640737296) (lf 7046766631) (lf 7046766631)) (node (lf 5704884229) (lf 1008905279020466228) (lf 5704884229) (lf 5704884229)) (node (lf 16443580645) (lf 130852286480454) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 3457357) (lf 129749620490310) (lf 87420906365067)) (node (lf 91277957943849737030778894) (lf 9371756723147742019612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040845455) (lf 1144052852273938496) (lf 16040845455) (lf 16040845455)) (node (lf 139104396091627) (lf 738665111048454152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 878294295977984016) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 131951999451166) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 1130531058946473992) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 747674509326467084) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 1062930883168305172) (lf 1597579)) (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 9224227824150015983770) (lf 11543248940) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 828752501791981604) (lf 15101321375) (lf 15101321375))) (node (node (lf 80396297311661228071944203) (lf 3309861) (lf 1062939679261327396) (lf 80396297311661228071944203)) (node (lf 128104447402149) (lf 9371729694952907980816) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028807) (lf 138550545711156) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118569510) (lf 1044953871208480856) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 6420178585566483398790) (lf 3440987) (lf 1071984262045827152) (lf 6420178585566483398790)) (node (lf 3154485265) (lf 9371864809538799108124) (lf 3154485265) (lf 3154485265)) (node (lf 12396644407632368042000) (lf 131955086458956) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8855504637150434525356) (lf 9002839845076273135624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963857191810515078) (lf 878294296783290396) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772698647) (lf 7379481348182792060968) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 747682759690207244) (lf 6510288983) (lf 6510288983)) (node (lf 64329148440629) (lf 1062926485121794060) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 747680006884605974) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 16107462768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3391797) (lf 91264834388006) (lf 42334217805837)) (node (lf 15772000427) (lf 8855355968876922372112) (lf 15772000427) (lf 15772000427)) (node (lf 15571026121) (lf 123157516910646) (lf 15571026121) (lf 15571026121)) (node (lf 132506789404873) (lf 1130538762238869612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724123619464) (lf 3342697) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583637521) (lf 7379454321087469649950) (lf 7583637521) (lf 7583637521)) (node (lf 7852433491) (lf 139652339056726) (lf 7852433491) (lf 7852433491)) (node (lf 17114734831) (lf 9003074032256896827400) (lf 17114734831) (lf 17114734831))) (node (node (lf 1261056275651919880) (lf 900827139132686376) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 135802102669463) (lf 100066832859176) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 698140415144149006) (lf 1007709) (lf 1007709)) (node (lf 1135041811574325428) (lf 6789140487533087719438) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 1044917583902015510) (lf 4765048839)) (node (lf 127004935774343) (lf 85771570872336) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292319) (lf 116559910174766) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1062950677531951160) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 3350935) (lf 1071957873766481976) (lf 112710479093893)) (node (lf 130304812884133) (lf 6346436651858344083484) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996941) (lf 1008922871206674496) (lf 5167996941) (lf 5167996941)) (node (lf 16040960235) (lf 5534689829625983565832) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704687637) (lf 3309943) (lf 5704687637) (lf 5704687637)) (node (lf 8929043885775664726162) (lf 918821190502973470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 738675560167014408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211049) (lf 6789077436038792790028) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164998020038606868) (lf 900827139535339566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825655861) (lf 7822338313941447966760) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 1130534357884059662) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365782) (lf 972855590743752718) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 9518673074317735018500) (lf 1139548161054703836) (lf 828743699994705940) (lf 9518673074317735018500)) (node (lf 15100797073) (lf 1597504) (lf 15100797073) (lf 15100797073)) (node (lf 1548443) (lf 9371729710346070769708) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 85222218055702) (lf 16980353229) (lf 16980353229))) (node (node (lf 110510650499205) (lf 3440925) (lf 8560118002699601379364) (lf 110510650499205)) (node (lf 3825541157) (lf 774698305040252944) (lf 3825541157) (lf 3825541157)) (node (lf 1459221260487163908) (lf 7822320306140008218676) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16443547813) (lf 135250333057094) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3211601) (lf 1044953867785797702) (lf 96216999387271)) (node (lf 105015105872015) (lf 954848888547180572) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528078) (lf 116561655005256) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127639725) (lf 747672309632122888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691241495) (lf 89619861864464) (lf 3691241495) (lf 3691241495)) (node (lf 101716973625493) (lf 139648580960286) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1130534357481406472) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175169768) (lf 828739302619283468) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 1089541) (lf 8523751521) (lf 6125057705276382412822) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 13691805772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 109962706092076) (lf 4362575901) (lf 4362575901)) (node (lf 2089183) (lf 137999715794980) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3227943) (lf 8560262117887677497380) (lf 11476787339)) (node (lf 101716168319113) (lf 100065222246416) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 1008906378532094006) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3375457) (lf 1108015258624950352) (lf 44531361898509)) (node (lf 7583686697) (lf 116558702215196) (lf 7583686697) (lf 7583686697)) (node (lf 101553901350691461164236816) (lf 117661971955796) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 1044909887320539144) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 954852741669879836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 95668786282536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 137998105100300) (lf 6510288969) (lf 6510288969)) (node (lf 13724904574675183108148) (lf 8707836057283482812428) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 828744800177422358) (lf 11074183301)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 7896026214343152943150) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1071947981182058534) (lf 942187) (lf 942187))) (node (node (lf 86321394720907) (lf 3424567) (lf 1107976775717666854) (lf 86321394720907)) (node (lf 1417261) (lf 8855401004873196158992) (lf 1417261) (lf 1417261)) (node (lf 127557845983368) (lf 918844280247222336) (lf 127557845983368) (lf 127557845983368)) (node (lf 132506789388457) (lf 6051162634893771505672) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161132302352) (lf 774706001621647390) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 7852499029) (lf 139653010145376) (lf 7852499029) (lf 7852499029)) (node (lf 140203773485231) (lf 6789041407241773760524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 237595) (lf 963877533915988008) (lf 237595) (lf 237595)) (node (lf 105015642742935) (lf 963862685005905960) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 1130493675953225742) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 8560027918612425900046) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 8707836062781040951318) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 6715326490739862650896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325151) (lf 117659421818926) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1130534360702631992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 1044936275599687736) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 7527028272577902870556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 1144030862041055296) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 7969660047360073564168) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412517) (lf 1080950779504230430) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194665) (lf 8559964867118130970636) (lf 7584194665) (lf 7584194665))) (node (node (lf 14832345237) (lf 11678277678) (lf 14832345237) (lf 14832345237)) (node (lf 3825639465) (lf 9371864816135868874792) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 828743703551475732) (lf 6510321741) (lf 6510321741)) (node (lf 1144050110474928310) (lf 1062927584633421838) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 8707691946493453205524) (lf 1335429)) (node (lf 15033680028) (lf 918844280247222307) (lf 15033680028) (lf 15033680028)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 1044920335768289302) (lf 8523620447) (lf 8523620447))) (node (node (lf 900799099506311300) (lf 3359007) (lf 90165322760228) (lf 900799099506311300)) (node (lf 57728185999397) (lf 94567664025616) (lf 57728185999397) (lf 57728185999397)) (node (lf 1468229559387750471) (lf 9298077846437966217268) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7047274567) (lf 138004279394384) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745239183) (lf 3424597) (lf 1099005860212703302) (lf 11745239183)) (node (lf 855780147877691534) (lf 1134992876326354972) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418185) (lf 138551887888456) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 8781397851398063046664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488019) (lf 918841536031588368) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322458773) (lf 7379472340983537303592) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 1130538755527983112) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443662547) (lf 9002839847275296391180) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 73733) (lf 8389533761) (lf 7969732112650693017622) (lf 73733)) (node (lf 125905692598437) (lf 14362632278) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107765) (lf 116559775957036) (lf 8389107765) (lf 8389107765)) (node (lf 6510338129) (lf 1062939682415673380) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3375405) (lf 9076843009546522525732) (lf 1155085)) (node (lf 828755251310133384) (lf 1008885487811166224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047094345) (lf 7896125297933001785398) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1108013062084804712) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3195235) (lf 9076897092324469669996) (lf 1140957193)) (node (lf 4362444841) (lf 123155772080156) (lf 4362444841) (lf 4362444841)) (node (lf 16309199059) (lf 138552693194836) (lf 16309199059) (lf 16309199059)) (node (lf 13503584177088541573166) (lf 1107960283043250184) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 3825393673) (lf 86865713848350) (lf 3825393673) (lf 3825393673)) (node (lf 101717107957927) (lf 7379508369780556333096) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 1044920335097200652) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664461525) (lf 6051198666989325418510) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 8781478923887937257494) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 17046986878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 963865983540789294) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 101165472202808) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 3277113) (lf 1071947978161913894) (lf 112710479093899)) (node (lf 7315234853) (lf 9298239956233342550032) (lf 7315234853) (lf 7315234853)) (node (lf 1679563) (lf 1144024264971190336) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461608) (lf 8707493781512778776584) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (node (lf 7717969971) (lf 810734798640676894) (lf 7717969971) (lf 7717969971)) (node (lf 119311307530389) (lf 137999849668635) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286299) (lf 783720904101576748) (lf 1286299) (lf 1286299)) (node (lf 7010591510958326464662) (lf 7527172394363048755240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 85221681184782) (lf 1810587) (lf 1810587)) (node (lf 113039213249465437307715638) (lf 747675608838094862) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1122313) (lf 3326223) (lf 8781713111068560949270) (lf 1122313)) (node (lf 8486322024707295297670) (lf 86871082516496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575929) (lf 138550143057966) (lf 4362575929) (lf 4362575929)) (node (lf 860261) (lf 8255045702) (lf 860261) (lf 860261))) (node (node (lf 7527046286980976582788) (lf 3162439) (lf 1107986671322398776) (lf 7527046286980976582788)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1144031961552699456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 675614715594063880) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864341) (lf 109961766567966) (lf 64325255864341) (lf 64325255864341)) (node (lf 65427317907527) (lf 137997836664840) (lf 65427317907527) (lf 65427317907527)) (node (lf 925805) (lf 738667309400621068) (lf 925805) (lf 925805))) (node (node (lf 10551816850382935736334) (lf 954862087988478004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717040857256) (lf 9371900844932887904296) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369941) (lf 137998642053140) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 675621313334919188) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335431) (lf 1148555360443678942) (lf 972858889278636052) (lf 1335431)) (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 954857684640202796) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 1130534358420930582) (lf 8523603999) (lf 8523603999))) (node (node (lf 900812294115631236) (lf 3178789) (lf 1098968476817080356) (lf 900812294115631236)) (node (lf 7046766601) (lf 7379481334988652527632) (lf 7046766601) (lf 7046766601)) (node (lf 1468229559387742214) (lf 9371909858729212428340) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449927719) (lf 134150821412944) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3473751) (lf 1044953867785797712) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 109961632350236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418129) (lf 9298113888429124780108) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590573) (lf 7969822176946659196936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532423) (lf 1080971122617221136) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 8855211866882985787432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 1130484879725854732) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 1044912086343794700) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483200005) (lf 1729451533659799616) (lf 9002749780780306956310) (lf 2483200005)) (node (lf 99517413499013) (lf 15033720928) (lf 99517413499013) (lf 99517413499013)) (node (lf 95509714830349899516968988) (lf 123156845821996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101305049) (lf 91269867552806) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957921293) (lf 3211569) (lf 8560118003799113007142) (lf 24740957921293)) (node (lf 1044936279962452104) (lf 7527172381168909221904) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028745) (lf 8265105215404137693238) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 1130537662727225452) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79724190736521) (lf 3211625) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583834157) (lf 9372080982320913285148) (lf 7583834157) (lf 7583834157)) (node (lf 16309182611) (lf 131955757547606) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 1071931485487497224) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972860937) (lf 13087522846) (lf 5972860937) (lf 5972860937)) (node (lf 105015777091735) (lf 819747495453573160) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687688) (lf 1071941932861472780) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980628) (lf 6789077437138304417806) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 1044917583901933590) (lf 2617368583)) (node (lf 96218610196615) (lf 6641530507245635469328) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228243487) (lf 1144009971319963694) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 101163324801080) (lf 1990887) (lf 1990887))) (node (node (lf 95118293082253) (lf 3473723) (lf 101160439038008) (lf 95118293082253)) (node (lf 95119232770189) (lf 711654507326717980) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 13690830912) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 6789041405042750504968) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946329107) (lf 3309941) (lf 1946329107) (lf 1946329107)) (node (lf 16308936883) (lf 7527091324072197799966) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 1130481580922486792) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 8559955859918876213260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 1080958479508570156) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 8855337967672552390696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1044920335231418382) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 8560117990604973473806) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2751602697) (lf 3277077) (lf 747687703466000420) (lf 2751602697)) (node (lf 22542605918217) (lf 7379454313390888255504) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 900818886352961588) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 127553751547974) (lf 958565) (lf 958565))) (node (node (lf 9961376916589078724614) (lf 3293511) (lf 9003074058645175894072) (lf 9961376916589078724614)) (node (lf 7449468967) (lf 7379508363183486566428) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464460) (lf 16107044928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792233005) (lf 9076473698983914684424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248530) (lf 3506559) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93091568025198314593222676) (lf 8265105202209998159902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 137997836746760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161873) (lf 8707601870102859120652) (lf 7584161873) (lf 7584161873))) (node (node (lf 10671546511) (lf 900827140072210486) (lf 10671546511) (lf 10671546511)) (node (lf 12416614568) (lf 123156577386536) (lf 12416614568) (lf 12416614568)) (node (lf 8389369885) (lf 1062934734143586324) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 738671707447132180) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 90117) (lf 114852565098911132447113276) (lf 6789149498030877360148) (lf 90117)) (node (lf 8191210140077751713934) (lf 131952334995520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 783720897457799212) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1130494776001740822) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499207) (lf 3522841) (lf 828752496087728164) (lf 110510650499207)) (node (lf 31338833174537) (lf 9297915697060171284496) (lf 31338833174537) (lf 31338833174537)) (node (lf 1459221260487196744) (lf 12080119860) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15638241445) (lf 138004682096710) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 3490125) (lf 130849266335814) (lf 96216999387275)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973728458) (lf 8855355999663247949896) (lf 15973728458) (lf 15973728458)) (node (lf 132507057873101) (lf 8560027915313891016712) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080563219) (lf 774708755769425936) (lf 2080563219) (lf 2080563219)) (node (lf 103916265447589) (lf 9298239963929923944478) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 1062934733338279944) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507124990184) (lf 8560036924712169029644) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1335443) (lf 8523849841) (lf 1107966880113098772) (lf 1335443)) (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 1135001672419377196) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 90170355925028) (lf 1827031) (lf 1827031))) (node (node (lf 9597722763) (lf 3326245) (lf 1071946878650286116) (lf 9597722763)) (node (lf 101716168335497) (lf 7822230214356251344912) (lf 101716168335497) (lf 101716168335497)) (node (lf 4899528713) (lf 139650057355316) (lf 4899528713) (lf 4899528713)) (node (lf 16040927463) (lf 1130533263338471512) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3473755) (lf 1099005860212703312) (lf 1187857)) (node (lf 7583686701) (lf 7896161312436369653788) (lf 7583686701) (lf 7583686701)) (node (lf 12396716465226405969936) (lf 9298239989218691383372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007368015970476) (lf 9076626821371245559816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419851410) (lf 810737553593761820) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 65424767508519) (lf 7822203205952626606120) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 1130494775330652172) (lf 5973401673) (lf 5973401673)) (node (lf 68727329169461) (lf 1071933684510752780) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 8707610882799672016918) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 16107724912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 8264952088618760306734) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 1130531060959739942) (lf 827427) (lf 827427))) (node (node (lf 80999653353768227677749252) (lf 3424565) (lf 972868784883286054) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 112159850332176) (lf 11745452171) (lf 11745452171)) (node (lf 14497161352) (lf 131953610063926) (lf 14497161352) (lf 14497161352)) (node (lf 132506789404841) (lf 1130538762373087342) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3506539) (lf 1204243) (lf 1204243)) (node (lf 7583834129) (lf 7822176178857304195102) (lf 7583834129) (lf 7583834129)) (node (lf 64327672078421) (lf 9372081014206750490710) (lf 64327672078421) (lf 64327672078421)) (node (lf 140203907735727) (lf 9076861008551869251592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261056277933637652) (lf 918826688060915747) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 100617327796375) (lf 900812289283194920) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 738668406630473742) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 738668408912248846) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 1062931982679932950) (lf 9597689991)) (node (lf 100617059360903) (lf 6198817656675055681552) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 9371900848231422787630) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1062950675384467512) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 3547567) (lf 1098979471933358136) (lf 112711552835717)) (node (lf 130303739076749) (lf 6420223628153316507676) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241787981) (lf 1080980466318344256) (lf 6241787981) (lf 6241787981)) (node (lf 15906726091) (lf 6789068426640514777096) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 954849988058808350) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 747672307484549128) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584211025) (lf 675616914617319436) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606860) (lf 918841538044854318) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543159) (lf 8855355982071061905448) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1130537656418992142) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365750) (lf 1044913185855422478) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1106053) (lf 1139548161054703804) (lf 828743700665794580) (lf 1106053)) (node (lf 15100780689) (lf 138551552344128) (lf 15100780689) (lf 15100780689)) (node (lf 2056381) (lf 810742495222071340) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 137998776188950) (lf 14832738461) (lf 14832738461))) (node (node (lf 110512261111941) (lf 3473693) (lf 8707691955289546227748) (lf 110512261111941)) (node (lf 2751766537) (lf 7379472327789397770256) (lf 2751766537) (lf 2751766537)) (node (lf 1459221260487196676) (lf 109963242962996) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1892455) (lf 138005219033158) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3244369) (lf 1062968266563715142) (lf 9731956871)) (node (lf 131404458746023) (lf 963856087936139292) (lf 131404458746023) (lf 131404458746023)) (node (lf 15973728398) (lf 117661166649416) (lf 15973728398) (lf 15973728398)) (node (lf 139104396091621) (lf 747672310303211528) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838725143) (lf 900809545336029200) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025317) (lf 9372080983420424912926) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101266) (lf 1098963530357309448) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1990771) (lf 7969822179145682452492) (lf 1990771) (lf 1990771)))) (node (node (node (lf 872488965) (lf 8523751489) (lf 6789140491931134230550) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 14228414548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389140541) (lf 7822338316140471222316) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 1044925280483049499) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3260711) (lf 8707836070477622345764) (lf 13624270987)) (node (lf 128105521160357) (lf 900799095143661584) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 12214337590) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1130534363923857512) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973577) (lf 3408225) (lf 9076861052532334362712) (lf 1140973577)) (node (lf 4362461201) (lf 9371900838335818137628) (lf 4362461201) (lf 4362461201)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 1062924286098456584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675913) (lf 10940022812) (lf 1543675913) (lf 1543675913)) (node (lf 93696104730989123407855638) (lf 9297942731852075089960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 85221547048972) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576213) (lf 8707908114877520871436) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 738671712145571973) (lf 3326211) (lf 7969822184643240591382) (lf 738671712145571973)) (node (lf 30239724216359) (lf 16912449571) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 100067235512366) (lf 4362592311) (lf 4362592311)) (node (lf 13060808272824844976162) (lf 1130534359494672422) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 95117487743115) (lf 3506487) (lf 972868784883367974) (lf 95117487743115)) (node (lf 3020251173) (lf 117657408552976) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 963880277192015936) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 6789032397843495747592) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835160998084624) (lf 94568603549726) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 7852433429) (lf 138554572243056) (lf 7852433429) (lf 7852433429)) (node (lf 16040943791) (lf 639588118269378572) (lf 16040943791) (lf 16040943791))) (node (node (lf 253979) (lf 11275624488) (lf 253979) (lf 253979)) (node (lf 135802505322663) (lf 1008898681950699560) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 747682759824424974) (lf 1810643) (lf 1810643)) (node (lf 69826975162423) (lf 9002749776382260445198) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11208351879) (lf 3211535) (lf 8781623039076013375510) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 711647910256951312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1144019320927797406) (lf 8855446057362144362542) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 1130537659237564472) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 1062950674377605176) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 7822176177757792567324) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315628109) (lf 1080981565829988416) (lf 7315628109) (lf 7315628109)) (node (lf 9224444023324234301610) (lf 8707529810309797806088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 3391869) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286613) (lf 10603724830) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254295) (lf 828747552714588168) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 9076473701182937939980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506572181645) (lf 13087653934) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543145) (lf 8855392010868080934952) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 85222083837972) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 9076861011850404134926) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 8781478922788425629716) (lf 1597573)) (node (lf 15033680016) (lf 918844288233209928) (lf 15033680016) (lf 15033680016)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 1130531059885998102) (lf 6510338079) (lf 6510338079))) (node (node (lf 7379454313395251101828) (lf 3408159) (lf 972867685371658276) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 9297933711458680799248) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762355195910) (lf 7896161325630509187124) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7047274535) (lf 129752774836304) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3539285) (lf 1108013059601662022) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 1144000075715313692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 139651399532616) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091565) (lf 9076545756577952743432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532435) (lf 963877532305375248) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 7527046293573482151976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568621101206) (lf 698136016963354636) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16443662515) (lf 9076626823570268815372) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 8389402689) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 99517145063557) (lf 14362894422) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 9371900847131911159852) (lf 4094009373) (lf 4094009373)) (node (lf 6510288977) (lf 1071946881670430756) (lf 6510288977) (lf 6510288977))) (node (node (lf 42332338626571) (lf 3457325) (lf 9076861023945032040484) (lf 42332338626571)) (node (lf 1044936279962468516) (lf 1080943082922835984) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416009) (lf 9298077847537477845046) (lf 5436416009) (lf 5436416009)) (node (lf 62129453998121) (lf 1130538761970434152) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 3020234769) (lf 131951865233436) (lf 3020234769) (lf 3020234769)) (node (lf 14295916691) (lf 139652204838996) (lf 14295916691) (lf 14295916691)) (node (lf 13503584177088541540398) (lf 972852292208951304) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5972877321) (lf 900827138461597726) (lf 5972877321) (lf 5972877321)) (node (lf 101717107957911) (lf 7527082322370501181480) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905638600) (lf 1130531059214909452) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461493) (lf 6789068429939049660430) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 9002839852772854530070) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 17047249022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 1008901980485582894) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 138001057890360) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720901) (lf 3359035) (lf 1107976775717748774) (lf 86321394720901)) (node (lf 7315234829) (lf 138548129792016) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 954875276826345536) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 5534662808028219293704) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161436819) (lf 3482023) (lf 14161436819) (lf 14161436819)) (node (lf 92487031301390908245950482) (lf 98966650126366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319253) (lf 698134917183275016) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114718383) (lf 6789068428839538032652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302683) (lf 94568939257900) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925158) (lf 7822320299542938452008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 137998239318030) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 828740401459822606) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1140924423) (lf 3358995) (lf 9076861016248450646038) (lf 1140924423)) (node (lf 1384489) (lf 6346436645261274316816) (lf 1384489) (lf 1384489)) (node (lf 532541) (lf 139649654702126) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 16844980294) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3211591) (lf 8707836081472738623544) (lf 1171471)) (node (lf 3154468903) (lf 9297933718055750565916) (lf 3154468903) (lf 3154468903)) (node (lf 129757137707210) (lf 1080987063388209216) (lf 129757137707210) (lf 129757137707210)) (node (lf 68727060930637) (lf 675614716265152520) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 3359103) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 7896125284738862252062) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232641372183) (lf 74772159619080) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584194641) (lf 738667310071709708) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960965571011592206) (lf 12080930868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12416630964) (lf 117659019165736) (lf 12416630964) (lf 12416630964)) (node (lf 6241820701) (lf 972858891627593748) (lf 6241820701) (lf 6241820701)) (node (lf 1007723) (lf 7969669061156398088212) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1597575) (lf 1148555360443678910) (lf 1044916484390305812) (lf 1597575)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 963864884029161516) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1130537656955863062) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3195173) (lf 1107975676206039076) (lf 1138699)) (node (lf 57728185999369) (lf 8264925050528321617936) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 138005084799056) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 3539287) (lf 1062968266563715152) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 7822338307344378200092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 9371900864724097204300) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127393965) (lf 8560117987306438590472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782210711) (lf 10939924496) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 94569274638376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 698140415009931276) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056519836713138) (lf 1062926485121712140) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 172037) (lf 1729450434148171840) (lf 9076536757075279380502) (lf 172037)) (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 131952938975276) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095064) (lf 137999849930790) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42333143965709) (lf 3244337) (lf 8707691956389057855526) (lf 42333143965709)) (node (lf 3154485291) (lf 7896107262643771342864) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 8855401025763917086774) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 1108015258624950299) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956877) (lf 3228009) (lf 9731956877) (lf 9731956877)) (node (lf 7583670289) (lf 6346436652957855711262) (lf 7583670289) (lf 7583670289)) (node (lf 8929188018558074372242) (lf 9298239994716249522262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735783) (lf 1098953083654373384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5973155861) (lf 774711505823563816) (lf 5973155861) (lf 5973155861)) (node (lf 135802505339063) (lf 7379517376979811090472) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866671304) (lf 1130534357749841932) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513980596) (lf 675618014800035854) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 1062931982679851030) (lf 4764852231)) (node (lf 127005338443943) (lf 6715317483540607893520) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341871) (lf 7822320302841473335342) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 138001057972280) (lf 1892547) (lf 1892547))) (node (node (lf 112710479126669) (lf 3506491) (lf 972878680487936056) (lf 112710479126669)) (node (lf 130303739125925) (lf 7895918118056491204636) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 1135019264605519936) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 639585918575034376) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190509587) (lf 3342709) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 698139315229851656) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584211053) (lf 8707529812508821061644) (lf 7584211053) (lf 7584211053))) (node (node (lf 33537050976269) (lf 11544059948) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076653868811560468630) (lf 109962437656616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1130531059349127182) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 9002839848374808018958) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4899086345) (lf 3375385) (lf 7969741127546529169444) (lf 4899086345)) (node (lf 57727112241189) (lf 7527028265980833103888) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704884297) (lf 918833285130879028) (lf 5704884297) (lf 5704884297)) (node (lf 7852564517) (lf 138004279394374) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 9076861034940148318264) (lf 9961448974183116652550)) (node (lf 4228243471) (lf 7527082315773431414812) (lf 4228243471) (lf 4228243471)) (node (lf 1062970472097464460) (lf 1135039055815114816) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623630630956) (lf 6125057697579801018376) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087049461892) (lf 3244417) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 8855401012569777553438) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 972862740790706184) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 925777) (lf 8781388846397831544844) (lf 925777) (lf 925777))) (node (node (lf 12819095703) (lf 1080971125167358006) (lf 12819095703) (lf 12819095703)) (node (lf 516157) (lf 131952670539816) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 1130533258775068692) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 738671708118220820) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 90119) (lf 139104664527069) (lf 747678907372978196) (lf 90119)) (node (lf 10671595665) (lf 131954482479168) (lf 10671595665) (lf 10671595665)) (node (lf 1548467) (lf 8264925065921484406828) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 828744803063103510) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261111943) (lf 3375389) (lf 828752496758816804) (lf 110512261111943)) (node (lf 57728185999399) (lf 6420241635954756255760) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459212463857270788) (lf 1144013269854847028) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16443613413) (lf 134150821412934) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3539277) (lf 134148203872326) (lf 9731956875)) (node (lf 131403384971431) (lf 900805692213428252) (lf 131403384971431) (lf 131403384971431)) (node (lf 14899822734) (lf 112163608428616) (lf 14899822734) (lf 14899822734)) (node (lf 132507057873069) (lf 8707601867903835865096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691175955) (lf 783715955024183312) (lf 3691175955) (lf 3691175955)) (node (lf 103916265447573) (lf 9372026940224896368670) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1130533257969762312) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186156) (lf 8707610877302113878028) (lf 16175186156) (lf 16175186156)))) (node (node (node (lf 1597587) (lf 8523849825) (lf 9003074038853966594068) (lf 1597587)) (node (lf 1351717) (lf 1080976073842098252) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 1144008871808335916) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 137999715713060) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476770955) (lf 3162407) (lf 1098968476817162276) (lf 11476770955)) (node (lf 128105521160359) (lf 98965710602256) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852103) (lf 918834384642506806) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 1130537661385048152) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3539291) (lf 1108013059601662032) (lf 9346855575561)) (node (lf 4362461225) (lf 8265096193911231774748) (lf 4362461225) (lf 4362461225)) (node (lf 12396716473473078755344) (lf 138552156323916) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9298226494919463764140) (lf 74772159971336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870385950048390) (lf 900805692213190684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424767508503) (lf 8264925063722461151272) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 828747552983023628) (lf 6510288981) (lf 6510288981)) (node (lf 64328208916533) (lf 1098955282677628940) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 9076545764274534137878) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1135039060579942512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091037) (lf 98967723868206) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1062940781927301158) (lf 876647) (lf 876647))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 1044926379994955814) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 9298077826646756917264) (lf 15772016811) (lf 15772016811)) (node (lf 15570903176) (lf 138550679928886) (lf 15570903176) (lf 15570903176)) (node (lf 128108608430249) (lf 1130538762775740532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1543675923) (lf 3539307) (lf 1543675923) (lf 1543675923)) (node (lf 11215908652483279650832) (lf 92369580261406) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 7852466261) (lf 131956428636256) (lf 7852466261) (lf 7852466261)) (node (lf 16175194287) (lf 5460875833932270125068) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933637640) (lf 918841537642201128) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 135801968418983) (lf 918826688061112360) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 738675560569667598) (lf 680011) (lf 680011)) (node (lf 69826975260759) (lf 738668409583337486) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 1071939182068891670) (lf 10134560903)) (node (lf 127005875364007) (lf 6346391609265000529936) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 3178821) (lf 1107986671322316856) (lf 112711552966797)) (node (lf 846771849111306380) (lf 6641584557038233780252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7315529805) (lf 14227767360) (lf 7315529805) (lf 7315529805)) (node (lf 15906726059) (lf 666607516339306504) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339638579237) (lf 963857187447767070) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 925807) (lf 675616915288408076) (lf 925807) (lf 925807))) (node (node (lf 10537312397) (lf 954870335063883822) (lf 10537312397) (lf 10537312397)) (node (lf 3825655849) (lf 112161460944936) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 1130538755930636302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280234678) (lf 1062927584633339918) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1138821) (lf 1139548161054572732) (lf 7969822183543728963604) (lf 1138821)) (node (lf 10604478608) (lf 139648916504640) (lf 10604478608) (lf 10604478608)) (node (lf 1564851) (lf 7822230229749414133804) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 85222218137622) (lf 16980353181) (lf 16980353181))) (node (node (lf 110512261177481) (lf 3490077) (lf 8781478931584518651940) (lf 110512261177481)) (node (lf 7046766629) (lf 7527046280379342618640) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 7822338320538517733428) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 138003205521488) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938927759) (lf 3342673) (lf 1098997064119550022) (lf 96217938927759)) (node (lf 131403384938639) (lf 1080949679992602652) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528078) (lf 123158724870216) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823949) (lf 8560036922513145774088) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5838921751) (lf 900827137522073616) (lf 5838921751) (lf 5838921751)) (node (lf 134702591025301) (lf 6420241649148895789096) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917878962176150) (lf 1130537656016338952) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986913395) (lf 8560117989505461846028) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409359877) (lf 8523620417) (lf 738672806958759958) (lf 1409359877)) (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1044925283906158628) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624500363) (lf 3309863) (lf 8781623046772594769956) (lf 13624500363)) (node (lf 128104447385737) (lf 918813493921579024) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1144014369366474806) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1099005862830047336) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 3514795) (lf 9076861061328427384936) (lf 44531361898505)) (node (lf 7583834159) (lf 117658213859356) (lf 7583834159) (lf 7583834159)) (node (lf 5839167571) (lf 131955623329876) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834670) (lf 1071931485487415304) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3825393685) (lf 13087506460) (lf 3825393685) (lf 3825393685)) (node (lf 93696104703966975552176150) (lf 6715425583125804515368) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441764553) (lf 137998105182220) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576181) (lf 9076842996352382992396) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8560117995003019984918) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 16912769148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 900815587818078254) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3178809) (lf 1044926379995037734) (lf 112709673787531)) (node (lf 4094009381) (lf 123154966773776) (lf 4094009381) (lf 4094009381)) (node (lf 7181279307) (lf 1080973869248479296) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 630578719320277000) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 783713200876404766) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 139654083887216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 8559928838321111941132) (lf 17114718439) (lf 17114718439))) (node (node (lf 221203) (lf 13087604776) (lf 221203) (lf 221203)) (node (lf 135802505322647) (lf 1080956277062369320) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810635) (lf 1130494775464869902) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 9076536752677232869390) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208417415) (lf 3244303) (lf 8707908120375079010326) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 7379409277394614468624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592313) (lf 123156980039726) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 1130538758749208632) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582794) (lf 3293509) (lf 1071957873766563896) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 92369446043676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241755149) (lf 14362001472) (lf 6241755149) (lf 6241755149)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 1134993975837982750) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 1130504670667014152) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584194665) (lf 6125057699778824273932) (lf 7584194665) (lf 7584194665))) (node (node (lf 8117414155484147122316) (lf 819754099167117364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11511056563710617616424) (lf 116559507521576) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321693) (lf 137998641971220) (lf 6510321693) (lf 6510321693)) (node (lf 2056315) (lf 6124994653782087483412) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 8523800687) (lf 9002839851673342902292) (lf 1138823)) (node (lf 15033663632) (lf 954873085252239432) (lf 15033663632) (lf 15033663632)) (node (lf 1466539) (lf 100067101294636) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1130533258909286422) (lf 8523604055) (lf 8523604055))) (node (node (lf 900812293645844612) (lf 3440927) (lf 1044925280483328036) (lf 900812293645844612)) (node (lf 3825541129) (lf 9371720687753653223440) (lf 3825541129) (lf 3825541129)) (node (lf 1468229558448218118) (lf 116560312827956) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986864231) (lf 138004547862608) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480971) (lf 3359063) (lf 1108015258624950342) (lf 10671480971)) (node (lf 1071952929991475342) (lf 7527172387765978988572) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 8265096220299510841420) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 828737102924939272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145171) (lf 1008895936393117712) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 7822194198753371848744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 1130481581190922252) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 76971183226892) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483134469) (lf 7584096321) (lf 8707601875600417259542) (lf 2483134469)) (node (lf 125906229469349) (lf 1080987066810892384) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107757) (lf 8855401020266358947884) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 1107975678689460260) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888523) (lf 3457327) (lf 9076870031144286797860) (lf 24740957888523)) (node (lf 1044928033423917192) (lf 9664200720) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047159881) (lf 9371864823832450269238) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960349040712) (lf 1130534364192292972) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435957261) (lf 3539303) (lf 5435957261) (lf 5435957261)) (node (lf 7583670313) (lf 138548935098396) (lf 7583670313) (lf 7583670313)) (node (lf 16309215443) (lf 8855446079352376918102) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 1044909887320621064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5973155863) (lf 1080953531370700830) (lf 5973155863) (lf 5973155863)) (node (lf 135802102669491) (lf 7822230227550390878248) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687700) (lf 1062934733606715404) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664330421) (lf 666610815545278478) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 9076626829067826954262) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 1144052856904466556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 1080959575597252654) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 101160438923291) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3391803) (lf 8707836071577133973542) (lf 95117487743109)) (node (lf 59926403915789) (lf 139647641436176) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 963882476215304256) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110232232) (lf 6051171642093026263048) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 819741997895434270) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 1130480481410842632) (lf 134705007239381) (lf 134705007239381)) (node (lf 9372026984762366017710) (lf 666609715362562060) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 7896107275837910876200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 85221681266702) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 828740402130911246) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4899020807) (lf 3391763) (lf 6789149506826970382372) (lf 4899020807)) (node (lf 2751782949) (lf 6420223621556246741008) (lf 2751782949) (lf 2751782949)) (node (lf 532537) (lf 819754092523339828) (lf 532537) (lf 532537)) (node (lf 893029) (lf 118757658394694) (lf 893029) (lf 893029))) (node (node (lf 25840603766799) (lf 3227975) (lf 8781623057767711047736) (lf 25840603766799)) (node (lf 3154468879) (lf 95667980976156) (lf 3154468879) (lf 3154468879)) (node (lf 120960038027404) (lf 15033172032) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727060930605) (lf 7969669054559328321544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93089501971846011145191444) (lf 112160789856286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 85221278613512) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161873) (lf 7969732107153134878732) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960982613777399830) (lf 100066497396790) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717040857256) (lf 9371909852132142661672) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369933) (lf 1044920335634071572) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 8707538824106122330132) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204363) (lf 1148555360443547838) (lf 972858889278717972) (lf 1204363)) (node (lf 1351843) (lf 13423108168) (lf 1351843) (lf 1351843)) (node (lf 2056363) (lf 1008900880973955116) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 1130538756467507222) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3227941) (lf 972867685371740196) (lf 1006739467)) (node (lf 101716168335525) (lf 95667175669776) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416071) (lf 131953475846196) (lf 5436416071) (lf 5436416071)) (node (lf 7986798631) (lf 135250333057104) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3359067) (lf 1108004263508508752) (lf 11745222791)) (node (lf 3154485289) (lf 112160655638556) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192721) (lf 117661435084876) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167116) (lf 8707691939896383438856) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782145159) (lf 13087408144) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 9297933724652820332584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 1130485979237498892) (lf 5973401685) (lf 5973401685)) (node (lf 2007157) (lf 972854491232206860) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 3162371) (lf 6789149499130388987926) (lf 303109)) (node (lf 125906229436549) (lf 1135030264486920288) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058205) (lf 9298239971626505338924) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 91269867634726) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3309873) (lf 8781478932684030279718) (lf 42334217707533)) (node (lf 11745468587) (lf 109960827043856) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877768) (lf 117659958689846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960348811304) (lf 1108015261108060268) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9731956873) (lf 3260777) (lf 9731956873) (lf 9731956873)) (node (lf 4362412049) (lf 6420223629252828135454) (lf 4362412049) (lf 4362412049)) (node (lf 1744981) (lf 9372026971011221946454) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 1107960283043332104) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155849) (lf 878296496611885096) (lf 5973155849) (lf 5973155849)) (node (lf 101717107859607) (lf 7527091329569755938856) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 9076473702282449567758) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2617434119) (lf 3358987) (lf 1107967979624644630) (lf 2617434119)) (node (lf 100616656707719) (lf 7379400270195359711248) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341855) (lf 109962840309806) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 1044936279022436408) (lf 1892515) (lf 1892515))) (node (node (lf 112711552868493) (lf 3522875) (lf 1044936275599605816) (lf 112711552868493)) (node (lf 130303739125901) (lf 86871887822876) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448843) (lf 1144026463994478656) (lf 5436448843) (lf 5436448843)) (node (lf 7181262891) (lf 639585919246123016) (lf 7181262891) (lf 7181262891))) (node (node (lf 3557007381) (lf 3252619) (lf 3557007381) (lf 3557007381)) (node (lf 16308953267) (lf 8855256897381701435422) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854716114) (lf 698140414741495816) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856946257) (lf 6051207673089068548108) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478020865789331144716) (lf 1135014320024813612) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1515577) (lf 9298059825442386935848) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1062934733740933134) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 9076626824669780443150) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4899282953) (lf 3408153) (lf 8560036937906308562980) (lf 4899282953)) (node (lf 3825541159) (lf 7895963147455695224848) (lf 3825541159) (lf 3825541159)) (node (lf 6778626121) (lf 954862082686713908) (lf 6778626121) (lf 6778626121)) (node (lf 827429) (lf 129752774836294) (lf 827429) (lf 827429))) (node (node (lf 9961448981879765196810) (lf 3457353) (lf 118753162035270) (lf 9961448981879765196810)) (node (lf 7449468943) (lf 7896017197248293535772) (lf 7449468943) (lf 7449468943)) (node (lf 129757137707148) (lf 16912449600) (lf 129757137707148) (lf 129757137707148)) (node (lf 110016382146554406048989228) (lf 6789140484234552836104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957683957892) (lf 3342721) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025331) (lf 117658348077086) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215052822) (lf 1130522262853320712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 9002749775282748817420) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14966579351) (lf 12215148598) (lf 14966579351) (lf 14966579351)) (node (lf 1007677) (lf 9298239969427482083368) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 1071941933398343700) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 8560027921910960783380) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 286727) (lf 139104664527037) (lf 9076545763175022510100) (lf 286727)) (node (lf 15100797085) (lf 1335360) (lf 15100797085) (lf 15100797085)) (node (lf 1548459) (lf 9297942734051098345516) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 1130504671606538262) (lf 14832803997) (lf 14832803997))) (node (node (lf 92918464454789) (lf 3391773) (lf 7969822192339821985828) (lf 92918464454789)) (node (lf 57727112241161) (lf 6715389541134645952528) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459221259950292996) (lf 7527172400960118521908) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 15906676901) (lf 138005084799046) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3178833) (lf 135247849717830) (lf 87420906365063)) (node (lf 131403384971407) (lf 918820090991345692) (lf 131403384971407) (lf 131403384971407)) (node (lf 15973564558) (lf 9371864833728054919240) (lf 15973564558) (lf 15973564558)) (node (lf 139104127639757) (lf 6789149491433807593480) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838659603) (lf 878297594512916496) (lf 5838659603) (lf 5838659603)) (node (lf 134702859493557) (lf 138549069316126) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 1071941932593037320) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175186152) (lf 828739301948194828) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 7158066364012550996100) (lf 8523849793) (lf 9076861015148939018260) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 13691543628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 90170356006948) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3211559) (lf 1107975676206120996) (lf 13624254603)) (node (lf 128104447402121) (lf 7379517363785671557136) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 963870381587300406) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1062977065811017832) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973581) (lf 3318163) (lf 1099008059235991632) (lf 1140973581)) (node (lf 3154452497) (lf 8855392004271011168284) (lf 3154452497) (lf 3154452497)) (node (lf 12396716473473078722576) (lf 139651667968076) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9298240007367613317292) (lf 972852292208869384) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386419851398) (lf 900827138327379996) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 65424633159703) (lf 8855220874082240544808) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 85221546967052) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798452) (lf 1107962482066587660) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 828744799506333718) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1144046257687216240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1135011022027194524) (lf 819750793988456494) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 843811) (lf 1130533259983028262) (lf 843811) (lf 843811))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 1062940778772873254) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 116557896908816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557845983368) (lf 139650191573046) (lf 127557845983368) (lf 127557845983368)) (node (lf 132506789388489) (lf 5239505895649074839560) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82814444134824463330082835) (lf 3195245) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124825265393434640) (lf 6420241643651337650206) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5973385237) (lf 138553498501216) (lf 5973385237) (lf 5973385237)) (node (lf 17114718443) (lf 6051171644292049518604) (lf 17114718443) (lf 17114718443))) (node (node (lf 1261056277933621256) (lf 954870334661230632) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 135801968418967) (lf 954855485616947240) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 738668412469018638) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260727) (lf 7969732108252646506510) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 1107967979624726550) (lf 11208302727)) (node (lf 127005338427527) (lf 6420178585559972954128) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325167) (lf 8855401021365870575662) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1071957876786708536) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 972878680488017976) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 756690503600504860) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448781) (lf 1135023662652096576) (lf 5436448781) (lf 5436448781)) (node (lf 16040943819) (lf 666607517010395144) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 1008893184392560670) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254343) (lf 747672313188892680) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211025) (lf 7969669056758351577100) (lf 7584211025) (lf 7584211025))) (node (node (lf 12684861589) (lf 1080959579020197934) (lf 12684861589) (lf 12684861589)) (node (lf 4362543157) (lf 9298077839840896450600) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 1112522164304265398) (lf 1044913185855504398) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204357) (lf 1139548160517701820) (lf 8560117993903508357140) (lf 1204357)) (node (lf 123155906789520) (lf 139651063988288) (lf 123155906789520) (lf 123155906789520)) (node (lf 1564843) (lf 8264952087519248678956) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 137998776270870) (lf 6510338135) (lf 6510338135))) (node (node (lf 756683911430455428) (lf 3522845) (lf 9076626836764408348708) (lf 756683911430455428)) (node (lf 31338833158153) (lf 8855211853688846254096) (lf 31338833158153) (lf 31338833158153)) (node (lf 47833655336967) (lf 112162266251316) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 127553751547984) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671497359) (lf 3391829) (lf 1062977062656868422) (lf 10671497359)) (node (lf 131404458745999) (lf 10469507100) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 131954818023496) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447049751) (lf 918813493921341456) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460757) (lf 774711499179786280) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571222) (lf 1107970729612066824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 8707691942095406694412) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 8389533793) (lf 738672807629848598) (lf 2483101701)) (node (lf 95119098552453) (lf 1080981569252753494) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 112161729380396) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1044925281758674980) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 9076770951952484466724) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 954842291477413904) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973352521) (lf 109963377180726) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365787996326) (lf 1130537662458789992) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5435957263) (lf 3162467) (lf 9076870070726705397868) (lf 5435957263)) (node (lf 7583686673) (lf 9371909845535072895004) (lf 7583686673) (lf 7583686673)) (node (lf 14430150867) (lf 9372026969911710318676) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 1098953083654291464) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5972877333) (lf 878294296917508126) (lf 5972877333) (lf 5972877333)) (node (lf 93696104730989123407757334) (lf 810740296198815784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509769) (lf 972854493581082636) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706483601589) (lf 9076861010750892507148) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 8707691947592964833302) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 16913031292) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592287) (lf 954858784151830574) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 3211577) (lf 1062940778772955174) (lf 95118293049483)) (node (lf 3020201997) (lf 131951059927056) (lf 3020201997) (lf 3020201997)) (node (lf 5167996939) (lf 13422362688) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 630578719991365640) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 95668115193886) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 139654889193596) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773452463) (lf 5534689831825006821388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 1135014319756378152) (lf 221195) (lf 221195)) (node (lf 135801968320663) (lf 11274813480) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1130504671069667342) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 6789149494732342476814) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 747680011046158471) (lf 3260687) (lf 9076843001849941131286) (lf 747680011046158471)) (node (lf 8486322021408760414342) (lf 8264852992934283558928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532543) (lf 131953073193006) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 10402529350) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 1098979471933440056) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 9371702679952213475356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7315496973) (lf 1135024762163740736) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930667) (lf 6789077433839769534472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108525670533) (lf 3506557) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864357) (lf 1144001175226941470) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 85221278531592) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584194641) (lf 6789140486433576091660) (lf 7584194641) (lf 7584194641))) (node (node (lf 1302559) (lf 98966985769012) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 9298113868637915480104) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 85222083919892) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 81369229738004) (lf 1204359)) (node (lf 303139) (lf 963880277192015907) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 918828887084367916) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1071941933532561430) (lf 6376054815) (lf 6376054815))) (node (node (lf 900812294115631238) (lf 3490079) (lf 1062939679261245476) (lf 900812294115631238)) (node (lf 7046897705) (lf 783705504295010320) (lf 7046897705) (lf 7046897705)) (node (lf 12027736550504451858438) (lf 117659824472116) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449927751) (lf 138004682096720) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 3424599) (lf 1108016358136594502) (lf 11745222795)) (node (lf 1071961176664260750) (lf 7822320292945868685340) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 116561923440716) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590605) (lf 828737103596027912) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488007) (lf 1080953530431176720) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 8264916056523206393896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 698139315498287116) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 972854491232124940) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 106501) (lf 1729451534465237056) (lf 8781388851895389683734) (lf 106501)) (node (lf 125905424130181) (lf 1080987068958376032) (lf 125905424130181) (lf 125905424130181)) (node (lf 8389107741) (lf 117659287601196) (lf 8389107741) (lf 8389107741)) (node (lf 15101321433) (lf 1130504672680280102) (lf 15101321433) (lf 15101321433))) (node (node (lf 42333143932939) (lf 3178801) (lf 828753596270444582) (lf 42333143932939)) (node (lf 1044936279962468488) (lf 1143993478645547024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973286921) (lf 116560447045686) (lf 5973286921) (lf 5973286921)) (node (lf 13282160193960349040680) (lf 1099008061853302892) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435957257) (lf 3178857) (lf 5435957257) (lf 5435957257)) (node (lf 4362444817) (lf 139648446742556) (lf 4362444817) (lf 4362444817)) (node (lf 14430134419) (lf 123159664394326) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 1062924286098538504) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825377289) (lf 10940039198) (lf 3825377289) (lf 3825377289)) (node (lf 105015777091751) (lf 98967321215016) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374647496) (lf 1130533258238197772) (lf 119311374647496) (lf 119311374647496)) (node (lf 134705544077493) (lf 6051207674188580175886) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1543626759) (lf 3227913) (lf 82468741365782) (lf 1543626759)) (node (lf 100617059377319) (lf 6198808649475800924176) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341879) (lf 11677466670) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 101165472284728) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 3440955) (lf 9076861025044543668262) (lf 112709673787525)) (node (lf 90673421238057828838834188) (lf 6641539521041959993372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1925323) (lf 1080976068271767616) (lf 1925323) (lf 1925323)) (node (lf 1080992018976014504) (lf 6124958618387998687240) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 698136016694919176) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 666609716033650700) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 8265042157312772997160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 137998239399950) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 7969822180245194080270) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1140924421) (lf 3424531) (lf 747687702794911780) (lf 1140924421)) (node (lf 31338833174565) (lf 756683906530738192) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 100067638165556) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 138003205521478) (lf 7315693605) (lf 7315693605))) (node (node (lf 81604190059559036492267526) (lf 3260743) (lf 9076770962947600744504) (lf 81604190059559036492267526)) (node (lf 3154436111) (lf 810733699129049116) (lf 3154436111) (lf 3154436111)) (node (lf 129756131049612) (lf 1144037459110920256) (lf 129756131049612) (lf 129756131049612)) (node (lf 62129722466349) (lf 8707538817509052563464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954848892909928580) (lf 3441023) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93091568025198314593337364) (lf 116558836432926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 74775045734408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 925801) (lf 8560027917512914272268) (lf 925801) (lf 925801))) (node (node (lf 10551960982613777399822) (lf 107214598045750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12416630952) (lf 8855446054063609479208) (lf 12416630952) (lf 12416630952)) (node (lf 6241755165) (lf 1130531059751780372) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 6125057704176870785044) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335435) (lf 1148555359906676926) (lf 1044916484390387732) (lf 1335435)) (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (node (lf 2056347) (lf 1080958476085624876) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 747687708499165220) (lf 17114603743) (lf 17114603743))) (node (node (lf 5033517067) (lf 3260709) (lf 1044925280483409956) (lf 5033517067)) (node (lf 92919941079177) (lf 9297942718657935556624) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286983) (lf 9298239976024551850036) (lf 5973286983) (lf 5973286983)) (node (lf 6912794663) (lf 138005219033168) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 3391835) (lf 1062977062656868432) (lf 11745353871)) (node (lf 4362461229) (lf 9298077833243826683932) (lf 4362461229) (lf 4362461229)) (node (lf 12396716473473078755400) (lf 123158993305676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368016167084) (lf 8781478916191355863048) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 819742003734659206) (lf 1135014318145765392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 783718698434543656) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 738675560435449868) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415253) (lf 1044912086343876620) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 747680006213517334) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 138550008840236) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 137999850012710) (lf 876645) (lf 876645))) (node (node (lf 42334217674757) (lf 3195187) (lf 9076626837863919976486) (lf 42334217674757)) (node (lf 11611234443) (lf 7896125277042280857616) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 9371909859828724056118) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960214593576) (lf 1108015258960576620) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9731940489) (lf 3309929) (lf 9731940489) (lf 9731940489)) (node (lf 7583834153) (lf 756691603112132638) (lf 7583834153) (lf 7583834153)) (node (lf 64327403610195) (lf 138552827412566) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192058031) (lf 8560262102494514708488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261038683465875464) (lf 900812289282998307) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135802102669479) (lf 8855256902879259574312) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1130538755796418572) (lf 761939) (lf 761939)) (node (lf 1103514964915290292) (lf 6125057700878335901710) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764917767) (lf 3490059) (lf 972859988790345750) (lf 4764917767)) (node (lf 127005875314855) (lf 7822122127965194256400) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 8265096203806836424750) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3277117) (lf 1062950674377523256) (lf 95118293049477)) (node (lf 103915460010125) (lf 9371657643955939688476) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 963886874261880896) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261412394) (lf 8707502788712033533960) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5704491029) (lf 3277175) (lf 5704491029) (lf 5704491029)) (node (lf 16308920467) (lf 100066161770526) (lf 16308920467) (lf 16308920467)) (node (lf 990910679573217428) (lf 1130485978969063432) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584211053) (lf 6124994649384040972300) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164980977407000588) (lf 1144021519279570988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558581) (lf 9371846801737359360040) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1071941932995690510) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 78070694854670) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 79791760605864921497911300) (lf 3424537) (lf 8707610890496253411364) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 8264898028930557345808) (lf 2751782921) (lf 2751782921)) (node (lf 5167980549) (lf 963869282075672628) (lf 5167980549) (lf 5167980549)) (node (lf 15906709733) (lf 138004547862598) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879765196806) (lf 3391821) (lf 127550328799302) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 98966515908636) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 17046683712) (lf 16040681615) (lf 16040681615)) (node (lf 110016824881924623227781164) (lf 738665110377365512) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 954862087519248516) (lf 131954482479139) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702322573477) (lf 123155906297886) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 1044920334828765192) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 9076536751577721241612) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12819095695) (lf 13087719478) (lf 12819095695) (lf 12819095695)) (node (lf 516147) (lf 138549740404776) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 738675561106538518) (lf 16980386013) (lf 16980386013)) (node (lf 8389566573) (lf 8707601874500905631764) (lf 8389566573) (lf 8389566573)))))))
set_option maxRecDepth 524288 in
private def p40427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c2c18467103e11d4370834525770b2439052b98cbe1e2c390871d05921ff41a283df0f4d4ad63c792b90fce1ee423c84770b0620142f252998eae4a626f0d09100aa00c403f885512ce239c95280310d4e087c33f8e29256a09c44ff8489257242942a58ffb0362378481752b98f1e1f9c3f185930b06119c40f52b78d3e481a6f0c5871bc14ad61e792aaa56706f484e52b1910e224a957c2c5084147ce8f988e6a55b00c4935529ba142424494d909ea55706c481752a984321a7c12952a78d4e46e294dc03125364a96853869b240d4a7629e8488a5374a4483c8055006201fc42c8927117a4a74817929b077e4a8e0d89084a54300c4903529f92da24ac31a529b8d4e087c1378271054a0bc494d9084a53b1a9c10f91b9079e421413882f125371dc494cc47506914a5e0fc8fc4a5270bdc128529180aa4a44949529592ca214c949c03100fd4a4642d928f91c223ec900528d83ca01148e8528b8d36159c24b528989124a1e8b488f2a50b42942a58ffaa507238447d52818016005c2ac838d02f549fe49388aca43f487c472527d8cbe1d5293dc5850b02179293cd2730d7549de35d9275892a49ce8f08936a4e30f04853526f85f20942936c65f0f7149ae33c8545091149a642d926791c223ec24a526583ce1f022c9c7e30e9219a22c8c5910ba6164a931c0510062121c03f84db0356048c09581311ff63f1492f8f72a4c3011492fc1e5242149761d3923ea4b71a6c2ba8496a4b307f49115257924e21621ecc06501290f5e1eb840d07b1495601f81390fd1494e34086d2a4a3015c04e8008a3af085c8eb524f8f720d64393523f843248fa926c1a50346003c0878090a497086417b8251249303dc923c8a9248b25744365243801e002c0cf52418016068291fc69300ba094a1cec2af097e02621ccc39d080a0e6291ec6230b1548ee3148741103145e62339178a473173c2e484631039069e01f808f002a03aa0d1c1a7002e068a91bc21d008e08fa91ac3eb190548ce26885048f8305240ba47bd8f462ca2393c7c10ca21ef2391c7270c9e1c8a459c953116502ae285850301560482918c6910d7548be4789200a45b0f3c915c3c1056548a63708754a44f0eec1da8420a44b117c1e8522382920682910c64d0c9e1d524a0c8e11281487e4b288f1092948760a4817aa43705c41cb52198dc21c9290bc0a302411fa605180ea8fcb1f9432c87e8a42b087c909c6ad04e1237620088e311b925de1d589771193258c4645211814603a2907c1d703a203a2906c5310f35482e4b38954a413088415f8026a40f01548f552058746094a901c0190cd1480634f8494a3ff018424b4957913e253c4ab51fd843e1aac33451fb925e214a8fcc61d0a0947de15186ab00ce09b28fac07f1137226c8f9c96710a922ee4ae88baa3e324bc49b51ef92ca22da8f6d1e1120d47ae24a807f11e2259442951e98976129c6b8491192c624428f3c1210a09479635186d0a3c7085c8b2822aa3c3259447851df8ba2178c27a4227842e089a8eec065012147663fc91d8a3b719c42588486a3b31e442f251d786da19cc01c8228a3ab0af40548120a3a71ed440651d1829205da078c62d08d2207a076c0ed001a03c28e7c60309e947363fb86250fba20728e5c1cb08aa06240fa51c98f621eac33451c78af247164278894901f182440751c389ae1fec3148747103e103c37551c18fea2034407878f0d0a19a20bcc179001e05fa8dfc21d00861a241c582a90489026604c800b012d46f6032809690870024421884090ff258c43f51bb88ce20828dcc21f077a0a9413751b78ce6089a8dac46322c146ce2ac85b4a3630f3c8cc51af8426180410651978002465a8d6c35d084146ae1aa83d2a35307e4090801d0341469e21f8443048d46964b28936a34702e458e80bd15e137860a481a490431fdc41048d1929e23424acc6030bc9212642489589bbf37846ef85e4a343466c49c519f924e23b28cec1f9033e0074090519b92ce226a8ccc78f0fcd228e0a58420909b213445140af83ae02ba8cbc6710d7646568af8488a32717f48c1c4d109e922468c18890a3231fdc40f518f8d5a09ba8c6c21f04e1462e0a7819ea31305240cf518789a214228c2c11f062d460e4ba8928a30305bc0b48026a2ff047c8bec2bd062d45ee301855ea2f31fdc3148753103d45de474917592ba219243cc94f10f125264ae8948a2e71e3c3dc51718bfa13d24bdc95d12f545be2ff916d887e45ae3fa880ea2d3259c473516792922574474491592ea245248bc8871255132636684c8909f213c48b516591da249c45051639186258c44451618fee206a8afc8e712ce24e28aec6e10e3d456e15e8312a2b31a9436746d78c9a1f8a2a9c5530bc91b5636a864d0dad455e35487e2a2ab0f6c20a831aa2a708841118420a2a30af4175488792da221a8a7c22d229b10ec17248c192da23028a5c47708f217924c5c98d1316009a8a4c52d0af1451e1aa9145857a10ec2105143839217e40f05141913224be4b288a4907f20fc497864a916b254c45a45618a5e15824b5c96d12d544fe4ba8890912f24b444b497392ea25ca89ec43b05cd44ee325893712ca24ba428c851111902e605c8c2f01762a4205cc0b901822b0a89cc1cb0c26113c0fa513789a613ca89ac6eb08361792899c4d70a05) (ReplayFast.packedGroup 6 0x255481792a720f2018434f9283097e4274925808f001e00a4020803f24e23fec7b984970a8e23cc47c88f512ce249c4ae88e712c221b424486412512490c0f781f91f8a027417b80f6a5130e7c1e087cf214d4a0e4aa902f254e41e415780990d3e018410c83f7027a0e7c7e282f7258d2556157805f250612fc84e81af0ad23fec96f80411ee6023c01b813d1f8a027494490790d3e210417b84970306255447a528980be087c353826f04da0efc17890a725ee496a941c05f055e026404a80110052010401f8ffb1ee6051409e8fc5108241e4353826f0da6494c1df866b214a429c2a5928924b549c62b2856724e20692928c5650345492e030813d1f8a0bdc1fb869f04320e7c1e08255214e22bc941928a92ab257443680f690831a7c0308219013a0bdc928884b108e2104470892712ce23ec456886b092e09540c780f690cb4244842895510ca12fc84e81b5037640bc7fd92df00823dcc047813d1f8a492c04e805b043e1a9c137826d079e0bc485392f72515219604c8095008200fc7fd8f73035a40bc09e8fc510ca492e83c827d25dd219635388650cd61b4a4aad08504e60a9c83c80610d3e4bc425f808b011a42740da81bb205e3fec0a4899b133a009c9258f7325de3f140fc92012312255447c524b813641e40f280a31f8a492c0f7820ca5e309cc8428abd25f640bc09f92f11ee54a3e9549205073e4a3c85352fd8d3e018445388af12ce238447388fb092e15942db803725394bee34f806107424aa4457813f027a23847b98fc511f60274925818b092d4be624a92f781f6491447a527fa4fe095297ac6a50da14bce2ed85d50b154bc6977813d1f894bbe34f806104320bdc04e82512496229c45781ef12ce238442088fb092e159491181a11ff6050c0198008a5db41e4842813d1f8a09f417b8bbb17424ba6912845f082a0c42972c6d10cd20b1439c831690cb00dc35386d30cfe4284277848711d2257443282d3018e02747e2813d15794ae6473896700c24ae296fc03f027e023a961c251069247be8f788a4a50b1a7c0309266a373101c1884271807e04fc048417fa13e05fc13846438c8618f41d082528fa323e43e887ce82ff05fc8484e278ab24b0a0bfc123025604c47e28f7325d24b940988f7302563f1403c817f024638a471392df210a4b84853928520f2087c35391b904da09bc817830906060ec40d584211ff64bae1c283f8a5c319ac97052e582623dcc0958fc502464b94974d09d037206cc7fd902f03ca4b9e0fc820ca5cb04c47b9812b1f8a01e40bf866b02464b7c84282a520f24a1485392e18cf242943c792e11ff606ac81781f925c7161c1e081a2a5c30e342ac87bea5bf06c40db902f1ff607e402281e5029247440d085ab041d4b761c683f8a5b70f041fb52058432481296cc6d90df94b5e1c68178a5ab0794074417f80f205fa969c1e5041905fe0bf9090a3331c543c2417f82fe466483c52d1874e496c95492cfa4fe23e28ccd199250a429a948c39f24c64aa2942c2190d360154091812b1f8a4a4447c8927115a4aa4128839f074e0bc48ce902e82ff46648538055025604c47e28f73252223cc4b388e700621a9c10f8e291c4e4a1484291b9054a40bc136826f0356117c18183b11ff6108402281e5253a0e140bf52918d3612528ccd0912522466483c52918d4a087c948812b1f8a4acc0d8902f079e161c966c1f903454b2e31185e4a51f161c0d2519980621a7c0298219024604ac09891991f8a3dcc842928f255209441d082f1205e07e490b4955924e0e7c4aa528f914e259c4739285836206dc8178ffb029201140f2929d02ed498e94788aea33304c47b9812b1f8a1a7c02982190d4a048c01892bd12a20944178920111e22594429926292a304c47b988a7115e259c47088e711f6121c244849709b615944a8919925094b262a590a4a4c7014c8ce902f240206ac4798ffb12ce01144739262a57b014c1cf83c1255240bc45388a512ce2594473885324c606ac0228ffaa5574aac842525f8d2e12524a8c045024604ac92f8fc48e5b079402280e884e3427c13889510e5a4af2963c25524cf499c457472d92a21a9c33a90a10e5a4242962c0530746094c94ad29511494b0e33c90a4a5831e4c21052a58c7a481a4a8d0910c7a4a82138d09f04e24a94848872d0d4e4af2498c9671262192a3e8c92712c11cb696090a70d36015433f82730da21d5c3be90a3102a0a5413f908520f246e410f826f04da40bc1cf82f124b615d447c892712a2258439686490fa14b0613986a5052a09fc8429079077e4afe10f826e9093212447652a5a12242841398295210a4a9495ec27f20f14ae64799200a54b015410f86a7237209bc136902f077e0edc853925b11e6259c47392a4a56b06cc84e52a5806206ac7fd929d1c52389c24384db09de3dcc02281e502fe05dc8a3801d01dd4a6e10c8053240b1a7490252998dc21c82948d085054a37861df826e903700c4244427184e2206c83c4955915a4aa240dd2912121160e2b2839f034909c684f86a7043e4a6c33f8e2904e24214152826f0da20efc1db877d214e206c8518815180109c6959909f0d4e087c94d909100aa19fc018807f10aa21644b3892711ce255445e8de1073e09c417892990912121c29e84db254a0bc41cf8e291c4e4ad485292b90fce)) (q (ReplayFast.packedGroup 6 0x4244157849f213a0e7424d86d30cfe428492990a50cd61b543ab812500c63f140339079009a1ffc42c82f70d3e086412a88a712ce251c37f813f1ee51bfe16984ef0dfd20de848812510823c0403390790d3e0194817804d213e421413e8865115e238447d88370d4a4a8a41bc12510823c04033907900ca40bc84290910d3e013413e8865115e238447d92a3024a013484888411e020194817806720f209f443288af11c225f447d869f213e2334340867f214a4284713881308ea1dc43ff88369c4f194440f87e0919b04944208f01009a4244032902f00ce41e413e8865114a259446680631f8a0bdc1d0869f0016005c04b849b213e1b3c3ab847507da21b40d68363024e3fec713817490832104848528192ce251a4adc8e704a9142e26885e48a0f141c2ea850a92ab19e42a587a891db07bc0d04125a122025c09288ed093e4272434c96510d125364ae894c91db025c24d909f12b60abc1ce83cd012a3fec01f8f7311da1a2c353895520f1498e169867509de4b624aac12307ee0e7c97748ed812e126c84f86d50eae1b4c929866b0cfe429485082d309de2554476892712961ffc37f495b90823c023e8d1ef068d049684881250fa1239e45788e111f612623e8c7d1213921b610c92c2824b049484843cd80820252092c12520f21a7c0308219210a025c24d909f04fa210478092b3079a194c32a867f2142256c7e282f72502094445388a912ce2574473886d24c625547fd81490082009c04dc09b01f54a3e161831092ab19ac4aa803b0915498e277926292b7427c1e6867f21421954329812510823c049599079210a09f404b849b12b60524020817f251e009c0918139114e026c7b98967006e0b4c2778863018d256e84f83cd0d02429433592b3024a41e4842827d00c2025c24d8ffb12aa0dc496290a7240a1e3445787a911c2256a962c5870b6e16e42fd85630a664af60fc81a0879b04944208f0120f2421413e869f00c2086404b849b079a3f1417b825111522574436928101f6027493143cd90823c0404b849b079a04f40bf528f80c24a3a1e6c12510823c049599079210a09f403080970936427c71483cd214e481445788e111f604f4048800f03f21a7c03081a1103f159424c43cd8d4a161c36785b70b7217ec1e6878f0f2a158a1e6c7e70fc20f3430f881f027a1d0c8d452b5827a0242959c12510823c0483c90850d3e025c24d902f074206b47fd817f02464bba951d0a7252b15d424c5281824e498e1388f7291a718a48a548418946025a3e8c49f012d049684280970936427c42087d10d0219fc85290a109463c0415383d9008200fc7fd83991ee625541b884ef192a04946474841a05e427c842809709364a8c78082a7258d1f4684f86a7012e126c36982a709463c021fac97511a61002092c60309f9025e04b909f212204943e8806720f2018c7e282f7009a0194817869f04320abc0058015108242742b4849711e623e44b3892711ce22b412a839f07ea06bc7fd838d214a49ac2a28679006e120c7b984db03ca04fc074484180ce41e40318fc505ee0134032902f0d3e086415784bf073a048c09f8f7310823fec94090a50cf24bf412a8859873e0fda420c145006621023e8d09f012e42443e890790d3e3c049318858a52710ec1cd526380d23f14026827f02564a544a8c21904fe4a4a42cc7d120f2013481790911e02216403c92d1214e1a940d9909d006206ac7fd806f0d3e0494005801702623dcc97081e502ee498c95e88e512a24aae4b292a911e24a5e0c6849690b33c0481780310fa2424483c804d04fe01fc34f885b10b2238449388fb115a125c0c692a8a52346bc10992898c3a18ea917c78f0fc1255634092c88fa33c04036902f256a01b48178125054a4244026801903563fec940895507ee42941cf83bf214e1a6c92d878d0fa1389e0f28f7292ab0a9435385650aea429c1df87e522f209aa092d091024a4214032902f12aa019c83c80631f8a01948179085009a002c00b8015097e06b47fd929101024a249178965024e23947b981e502ee03a429e8e2709b6120a948d079210a40bc1d092ed01314a260408abc824b42148488f0125664214026800b255601b403490791f8a00c40db8ffb251204949178f7312ca4a344729262a5131a7c1418219006201fc962885510b2429c4b389270b0e239c4569263255247442da839f040e068a93fc67f0dc21df439052639c4e4a724b0c63d092921961d092a882ff0104048409790ca048c0bf8f01213e424404b82af011e2584953927f20f125860bf8f01213e219404b82af0246023c0208ffb073a42740d7902e812f4244091908512c2025c04784bf0082498a4b0d08512c240bc0918273054e41e410c80610d3e49fc04884bf25124a4424b88f9124e22b49548251073e0bdc94b9188a523159483c806102924a440d25289a10a498e931909ca4ff1a7c030821902460034007803f1ee6049c7e281f90242067c90082f1073e49fc47c496182464a244b08096a513017c0918273054e41e434f83a1255222bc47088fb092e15a484e84bf25120242977c219027e04f47b98fc5013a0bdc02c8255248e03ea963c095251301040d68ffaa50715642dd52718082023a931c1bb1ff5492e03092632409258625f8955836a4272432d09102fe3c0484f8865055e) (q (ReplayFast.packedGroup 6 0xf3c84f87530fc94a9e84981bb1ff1499603291d30122499493cd22324eb08242dc526580ca48ec15380970122048c1398271093a497a931c5d30bb6141292fcfc320ee3fe47b8821905ee0164019809d01f621ac92288a9049a0e7c0d28143108549360a492590a0a11dc26c8026a477025c906c49d012e12c484a51d392be025a8dbc77d0d9d46a614b9094a33b16147d88ff7226b424434f82f712cd25d607d924704a125b6848869f05ee09f44b3c8fb115e09424b2c29704fa41f24b1c6ab04d9257e257849d212525762e4893492a71de484a49518d9e16dc2dc86810bf6158a4a7c61d246525160f78943873e068a49ac5cd0a0924ce8a592748b271aa42c9492d80d249322a8c66d0aa1249e034919c924b01a48d449238ff644d2490c75f24c5247e02989508c870174321491d80c24b42481c217236d238e3fa91d283c307240f041f1839607c20fbc1cb03ed200e3f788028457085c1154229842e08a20f1c1c903c507760e481dc83bf07240ef41f5839607d20f9c1cb03e5095610c8254849b0864126425184320942127c219049d205e3f88816911f238c447488391c6220a422c92d108923864968902910324b4440484b91c2212a438c8e110e1216e470885a908f249c42348f9924e23e2433c92710cd24064a9890091fb254c47e485f92c6217a461c963118522fe4b688be90e725b4439485d92da217247fc96d11fd23564ba88d4828f25d40a340a192ea0282462c975118910e64a784389217253c4af48df92ba242a1a9c96706a5218e4b38862907b259441e46df928a1b7a46dc9430dbd1a8649a86a08c9724cc32545c7924a171a46cc9210b8d235e49185c691ab24742e348bf923e171a21cc8df0871100646d840090ef235c200487591b21002439c8d508010d4e45f8352828f21cc0a3485f90ee051a42ec875028d028642e80a0908b217c0504009908a002241ec83d0011211e42380089097212c004520180b6497a8fbc06525bd475e03092a8a39b087c8fb51a78ff248328c7c7f7247542460309200901f1fd440750858522475a83cc21d234d05560ea81548f371fe43cd42c784420b1a40cc7f7103120763fb881c84db087c136426b843e09aa0f6c1d103d9091e10e8246848b08741224241843a0902121c21d048509a610f82688dd71fec375480d8fea2032405c7f5101520263fa880886c3088c1b0453b88f214ea11fc21d047d080e0e9820290231fd4408502f80da463a37fc6290dfd3f1603692a6919b118c8e640f18fee03c22c2c05b00c23efa137c415081e0f4a04bc97d212209bc02d8fc5027a4214848826f00c241e44be902f00ca4994139918f00b63f1404b86b1237a023c00684c10b0a49e418688cca4f3087c134819b024142169328273212209bc030907900b63f144be902f00ca025c9769279077a0a5c84252eda12209bc4be902f00ca4994139805b25da3f1293cc21f034604341345265a4ca126c84880970d2249e42b2849111f2249c49f8de0a4f34244137805b1f8a25f4817806524f204f4976c1f9260e023a93cd265212209bc030907900b63f144be902f00ca02340fc91a904ae068a932d2650aca424404b92ed09421a4493c8490a61314bc2c55265a12209bc02d8fc512fa40bc0329265237a02540879307801e0682932d02f212209bc030907912fa019402d8fc5249a095c09e897d205e4244137805b1f8a01948d4455b871e49920f4c1e90ab64742982c86911c94c0e0808026a3e307bc07f42538d2608648f8825285df0e0421042e985d2101c17753018b9a142297ec7450f0540be137902f00be424297dc7590d694b1e3a28786a52f1b8438e51a583de084a478c69125fa4694918426f812e424425092ed04de025c8488691050249da452c2190d2248c449b8965114a23c494b8252a28f117c8a3426f84de025c2509090911b2234200892d11b509be83c826f258d428e09e850684df09bc47c8927127e025c848869121454bbe1518067043e47dc355830506164bea963d2ed210a025c9779090a14f0d8c0bd50a3a5da1ad43bb809684df25f497f90a70546019c10f809721221a4424b925b0aca40bc1de826f04d21aac96390a2a5ff019c1518946915f23844574551852e154297ec219114a23c412985838b06125a97dc26f25e30ec421052ef8d220a5c93b52ed8ce2025a970c4d109f14b263709132a4cf1a4493352c785e225f40d181a503de003c0478123021a3f1492f88f5248a03fa8f8d1f10d75463e10f83cf231d4b162ed8594a5871f3c32086b4a5670efc1fb52a3843e0efc356826aa53f13442814947843e251a487c96d121d49d68ec85e502a214ea937c54b0911484e10c8252a14b0e7c93392a8a14310fc210509f80da087c1e79212a13b1a4424a4ffb822e009a7b9c569092d3c0610c926e9c5304c403f4e27a53e243a4bed091012e3c042568691053225f46f0c7770d7925f602a8097095a256e3489274928f1ab46f0494185ba1082466d0a30ec2428c85380970d6238a43c38819102a3532432c7ff1a9521668af92309083216c4a086b8906f250442d46ff8ea646ea2a8c76d0d710bfe3a08784824b15442f24097824a0134848909f10823c04032806700c640bc83c8fc504321a7c04b86a30d4a428c85382ff0aea0e9c4ad409790823c0441b909f012e) (ReplayFast.packedGroup 6 0x48c553931f248e41f43488779092a23d446f92ed0a45491e02b924721224c8447d8189115e2d0617b8254934b42640198097025e44d402b827314da04fc5a089a5266a41f49998f6ca66b4c2c0c49320934b015c2b489a5266a41f498bc6910ef212542dc88f50c5e4c5a99ad30b031e4c825a0d09520ee3dc4349934a95770e7c9854aa7954e49e45ea818b16812a9e5ea818d177529b655d818d03162a9c53692798c561184101520d85ee094284cd099241a025a84cd1d3012e49e4033923b054e1a9c04a9253007e16e436986390cfe13f4404849d1ee2139c84c90970ffe349293cd1d30066025c93c9335093a14929a6c40307b5002600480fa8a4b015c04c813f0246025c83b8f7105ee1dec04e85b90c5e139c29280faa67f1d142835279812e4cfc0979278a67f127483b5279812e48ec157933f012e00cc139923b055e4d3402b83a105ee1dec23a9278a69b40b4815902900b61a7c09782f70ef64aa29a5c09d12e9491e349869f212925d617b8974921b04bc92348718d4a1b4a292c52510e22432974d083205a41dc1d0812f05ee2a9c9748a9892db016c815896d20514d269899032a68f125493986bca68b40c42b3903aa26b40a402c902d20660a0489a534387424c2a9a0c0a701d14cfe24e9082a67b0a9c0338092a6771a949175339843e1aac95f8027266f0d6c0aa496592ca42241409074a66b12748164009a48a0022999c0370d2242049438496a66300dc8408691243d4cbe7ae9033205a4cb6348805b006e487c840532b8ad215ac84d532991be23a235fc9370d7b1afc31e86bca64f3d742b48f74a64b254c29142538cde094a991cd0b031e32ba8cec35f02a9455631682029c4b187c31d495f9c4638942f2495188be45522d9c41507b5076e42388ac8067025c03281db001e00a401f80410066257c0d081a503de0e7c8ce8099024616cc93a8f4709ce4c447d88fc50d4e3f049298950a62316147df930b21221a7c47a88fb11be22bc291832904a949d602d932124be40bc353826d05e203fc435924522d223d424a863d0d363dfc932c4e7090d497e02d8f6d25da027407c924d90d649148b488f512c3258424345b3a33a026409181db001e01940d081ef034a257c0198041007e00a404b8fc31ee23fe404e84e704124934353826d05e216cc24288e510d203f22d9c53d0a8e16cc849524d9f863dc404e839f249a41dc932805905ee0f0407b909b248a1a74988524d9f863dc483b812f2499467601982a703b6021c1398065001e06941cf81a112be010401f8097233a4c2c7df812f25da2ae43159232a33b3f0c7b8812924bd257e032803303b600fc007809712be06848ce92750131499683b827d21054676906806504e60a9c8ce524d813a016417b924ca41b12747e1519d825e12748ce4033a4ca0264091809703b600fc906802900663f247a384e721024c7647488df0ef2148a019d2650132048c03281db001e06941cf81a103de025c01f920d008200a4283895d0c560824919931d205e0ef4355826d05e21d1499191a900b600cc07f8691248a23d424a51a9a352420a991cbd717a214545ec531da63a4c7c02d93211eda41f404e9081260a03e2990c05b212223d492282f701fd4c7e84a828120ed4c768ce8bd126164bb2988c8a904a949960ed803f0052025c139920d24ca3f247e18f470d2242048b489392621499604b806503b600fc00781a1034a4834043804124ca04bc315895d246609cc032839f241a4c2c02d8ab925da0f3c01993138d2212548f0893726231de498a52ed89ce3db2932cf7102522af28cad15f2629251698a8671007646520edc065012a01944a281db012e09cc15382af20ea3f04841869f05ee016409782511152491407d809d012204fc7b7494583b6019404b8091012a048c09f827324ca25141519089260e420a4a2c273233a25149838fc8928b16144a2913525da41f2932c065012a09cc048813f0246076c04b931326224674253858520fa49947bb531ba61a424298cc05905ee1a4c128494592a61de483e869f248e2514985531791be149a98ac6710d714c4e1519089094e420a988cfc9094e3f0a987c6910ef21254986d1ed0a4d491e02c82f704a2491c07f530ba1224b4696791d6a55311d44365279869247bc126526585ee027434f8974a49b03dc923824ca33b3f0c7b8809d20ee0bdc02c925f01f6052492281a511520e7c1264951873225447e5508189ce476a4a8c37108ea31e20edc065012a019493281db054e024409f919d24f2048c28386a324c62574139809724be16e42c2862f0c6e082428281a3034211dc26b839f004616dc4a887570d92149c33489070ac624bc8f0878f23ae125434d9080a33b048c931895d233a0524911925903a607ec102850523a21f0423b85e109b2009c8a9838f0ab94676139925f233a06ec4d2c5851f8e44d483d496780b644d2211c9672121076e1ee80650566087c9268065012e09cc9328091024609c428383dd0566257496892a9260e00ce0c08fc91c5638bc8588f771ffa016c34d809d0066125447a88fb248a03ec07c82f505f607bc0d081431096086c50b857103ea224c439842303b607b44d253078eea4bb634886bd126e24ec8f088df092a148c02d84e71e8d4b4684a8ff912a63dc401984e70a4624248b491daa553)))) (q (q (ReplayFast.packedGroup 6 0x424c8d48520a4bf07940f4820f0c56141290fc305084147de16286688aa7469407e41e989a2136496a40ff83d2154c49940fd81fe001407e51f1877a09a40d182f123e144d62ec85e30a091cbe17e872ea0f71aac28350778d2219c493b50398cae1c727fbc62b04053db637480a5814a0b1a55dd095097e424a4a1cb4109ce4d422c9d15f0d691616019849b012e164c7df8fc30d3e16147e384bf1f920a04476c779266916162c98abb012e23b409a8f4723ee3edc7df80331f861a7c2c2849b0ef615a424b88f511f625ec4578bf3064e0cf412a839f074e3f343f288130c6620e2476c5931f7e025c0198abb1f861a7c2c2849b11da3f1c25f8fc905021de498a8939126e45a449791e11682484c24b8f4723ee06347db48ed8b263efc04b80331f86126c3bd86332635164e55d80330936025c83b805b0b2604bc476907b097e41f434887790ce2125447988f522d2218c92288df1286149c291803f027e4b7c31784db002a16d496a935491db025c2c9812f20ee016c55d8033093623b48148569092623cc47a8863248a237c4a1813f1595250e0978f6d25da027401b8523018e0c8c07d48ed825e126c03291f71eda016c976803724be07bc9118ff70a8e23b42428647243d164e83b805b012e00cc24d869f212223d447d9245115e44d425f812f05ee03fc12a89430b2606248184593a0ee016c019849b012e424447d88af0d3e0bdc12a812f11ea491407f818920ee016c019849b012e424447d88af0d3e0bdc12a839f025e23d492280fb013a000c4a19135097e23cc8b48abb1eba49ac09f92df2072006c00c868115962a749a285070f1e164a89ac033093641dc04b909111f622bc47a92450d3e016c09782f701fe09544a181892269250e4a180fea0ef4c7c83b53318cea027401b82d322ef031c8bb8486a63f025c0198abb263e12fc849849b26be3dc401f813f23ee4b7c8168015002e4cc40d78ff903ca4b540ba81770c060e34931855ca6bf0bdc097805926bd4c7e24d931ea6bf027401b84e701f621ac434916910c6241c24380c70a4618f419a8974a6bb07bc9adc62f0421250e0f7894304a94d66351867f0efa1b429abc67f0da14c7e98f86bf21294d567fb853d007612229a9c4e523b54d469948522a69f1a0497a534b8bfa18ea9a4c603268f13442795331a05a06d4841532f88c61082990c0ff0312095298bc065011d4c162ff8808a51f2574944524d87660692476c129013a139c0a188e50909050e434883d01f2050c4764abb8066126c139808b011a021492684bf0d9a0abc04b8abb1f7e04bc3bd8ace9577025c9478fc11f8e3f0c55d81b51f6d2aee55d8fc7034a0524953c1bb1f614a3e09782f712ce26744cd8a9d2106424c95381b5205a052491181a5004e1184947524d806649349825311a35e18ec10953078bf6157a982c49b04e63f2483e8967212914860978520a49b00cc04b8273093649349a58fbea50f1de484c86bca49b1afc83b877900b61a449a346bfa6321de449786bea48f07940bc50a98eea025a84cc937154f47848484a6d8bfa13ca4b6d1e1126e48c2292c603230514863ba863312da149a019c0970066426429080670a4a3edc7e1805f14da0254014803f00823d1c7d884e7154e3f2435381ad24a63f047e592ff0cf2152c7e6848b250e496a553c05f266129b60338273054e3f243bc86bd127245a41388b411e8d149629080670a4a0a9c353826d0daa1b4c33f87450f09285e07d9305090926968168f5d00b6027427388b7a49a03ea292c52100ce426401980970a4a015c45b8099012a048c014803f008226945538a1714da4bfc85493171eee42c4273925b0ef647b429150a9a48e42a40d78ffca48f1a443bc849511e623d48b488df0a4e19c45a084890b4a3dd2536d08926623dba50bc297035a3ff24d2c0990246015c84a8f711ff22d04273809d028a23944748869107a45d450b89bf018e062c18e80f6916f025c01990990a42149413982a3134a04bc536813f248e16e41048d0b03162dc205fc0570ef602740978187031603e44358869248a22dc48388f508ea148c24a834b0c8e02fc4215247a48e4c1c8445247836a4c1c854508182d60552665c66f0d75269684a895313492d0601b9080934b04bc1398a6d027e3dc4273852312db237c49d86bc8a4b019c2928095007e4cba292d02d00b609cc9a445218a4226947e18fbf00663edc84c8097212223d446f852501322a9c091813f1e8e139c9888523031a0cfc665452584e60abc9234521934a4264019809712da026409185210a4a40a409f8f6d013a016c9a780968a4b148402d8097006642644d2896d0132048c34f909111f622bc292932103122d02974c6790911149684888f5248a016c04c812305ee03ec04e813f1eb914864d2907705ee00cc8168057012e42644b680990246149409f90931ee2027427380fb10d2241c319852092db09cc15792e900b625b44b3812f14da04fc7b6809d269f4bb401b877b24be148c0c1818b1212285c42152e9855e40b483b92e9025e0bdc02b8273055e420c1d0824d1152491407d809d027e3dc25abc18d03162d5a4d2c9a51f7e42647e4934f012d4b3e90992cf092d4d3e140934b8ef21a4c7e19335a122478449b9314a48f4d0c7e049a5a13200cc04b89a5013204fc89a80570132) (q (ReplayFast.packedGroup 6 0x44a204dd0730ad23fac02b849b013644b4348849711f622bc42c90d70502483242cd129013644b483985691fd61de40978ac90f061d148e688588137126c83985691fd6015c894812f092623d447d8507248a22bc351899321ae0a9c033850704da49c4178809a9327015c17b869f2641241e4858faf007e018c0479073225609cc4c990b31576126c48390d7054e44b4339911500be15a4348896d092d241e24d9115132642cc139869f10b22a9c1578937225a19cc4834abb92163ebc0318a17807e02424d2c569094a125a4c9c2a910b1263e021809092c319f411391650911242e88a912b20e6242c2b48591016244a427b84e7157d242e09a9128920f1ae447bc779225123ae34f9114916f1a9c34192bf04da09148a38242916b0abc87d48b3881e0baa458c4a7225121d68cd822890b306d487d48398a8e4ae424447cf8086023a397c4b12251190603180908c7f126c0484593807a19cc35c893922d2466c243822709b60b2492a45858272023a2adc03d091208a429e90a68aaf1a4c143825089fb231c1d544f789ee173427e45538d3e018417c84228a4319c442c8b4089070c341b5c6ab23190d9e0a4930324450c06186896285af46545a041258a721e5c0aa40338aae0492001c00300663f0a07dc53d06c605e2019c0fb0246000c2c28067012e00cc047803f026a3d1a07fc6710b262d0207ec05f1ee500ce01980030b0a025c07d8507054e3f2424d82a31f8209cc3bc86bd127a234449d897b126e478449c916901fa3edc02f902c81fb1aac09a8f470ef21a4424d80fd0a2e12548cb853d251a3ec42a58fcb23623f34248816108ea20e43e683ec81fb19c424191db0a7a00ec9468fb081f7000c2c28033012e3f0c07e8fb701fe03ec7e382d70a0e37246e292ef035e4bac7d841ef83de084216bc00301fa3edc07d8fc7036a3f0207dc003006612fc7e480970b0a3f0c07e80ff093603ea07fcfb700be126c13982a726263f2207ec0031f8637246e2858500ce00cc24d809701fa40bc96f8fcd1e8e1a6c16b8fc70ace0c043538fc504da4afc7e0839f08be0f0c01b836701120dac7e581bb1f6203fc2ad921e86d71e3493587cf121623aa1b3d271254d0c06001858501fa40bc7e68fc3012e00cc16b8fc70ace019c2838fc90d564afc1de8fc1052e2fca16bc49b097e03ec7e440fd80063f0c6e18dc70b0a0924019849b012e09cc15382a31f923f043bc86bd127224dc49d916923c222ec46f8b410a0e1ca43bc8691092212542938523232e183c2f484e509ba14b446a88d7116222d423a834906960aec16b83fb060103ee03392df1e8e02fe273931d1681000e04b812f0b0a02fc153806725be1a9c13682f1006612fc24d809706d6016c07e80031eea02742738037116d000e03382a70d4e09b417892df00b60d9c9938f5d092623cc47a9169248a03ec0d780031ea249ac7be81b525ba3dba1b3c05b013a00dc07d89a5248a15a447a849281fb0dac02d80970b0a02fc153806725be1a9c13682f1006612fc24d8fc5205e03f47ba90af013a1a6c97c40fd80b60d9c91181ef01fa49d4922803711ea4a2c7bf436786ce3dbc0dd8f5086cf016c04e803701f60d9c922854711ea4a2c80040ff80ce087c02092710292496491181d3040a0c5c3e08407083a0b0c1ca802708ee03fa1b5c585017e00cc153806725be3dc404b84e70936141c9989359212d03e63bd85228137016c249899311ea498c922809b267102fe2c280670066126c04b852100b602fc15192ff25be03e48588f770d3604a404e849511ea491407d82f1239a141a07cc097025e025c290805b0066126c348849511ea237c92288f322d202fc2c2806705464b7c8f880f90ef2149c31786710b6a14f41b591cd05e203ec001848886d7016c348849511e645a49968f7b0912000c7fc40f9812e126c03382a325be1de402d8691092a478449b88f7121623d44a6924525fe0a8c03386b50c7e190439780f90d56473495f82f1073e03ec04e8f7f264e1f3a07cc05b092a23dc48588f5248a42d47bd90ad206e159c04e87cf031203e2052c2dd0dca02921b3c09d09ce285a05fc0970066126c2c280670a422aec8d4812f00b64b0c0a18f77007e4b7c09f8273211241ec05f8506828700dc27381e8817f025c0978e2f1c56016c24d895d017e02c40a18ffd007607a4272890721621a6c24a88f511ee491445d88df11a2149c317855305e20bd417d918d073e11d41a583ed06d60d9c16b88b310e9241e23a81ad2066427c3a28ab283d3148c484890722d247844b04143a4be07a431b8504817f025c097805b1eee460c04e803709ce263c55f8523017e241c0a19032a5871dec04b51a980b640b6348849523c224dc3bc86710d693fe602d920105fa4bda55dc4c10065254e1aa839290df1ab413645218b0a019c019849b012e14842cb8abb10de0a8c96f8f7102522d0427388e911be4c92437c0330a42165c55d849b012e254c8d4812f0d7a24e449d916911be2d042938f710c5e00fc09f886f24be3fe2437c6bd127245a4338803b10d3122429e85b48a43025c29090952126254c2c282a300ce4b7c7b8809d012e04bc019849b0a0e4bfc84d868f0546019c35591cd257e0bc41cf83bd205a015c99580fb10de21a4485893725854b561ae91a68a4300cc24d8097212a) (ReplayFast.packedGroup 6 0x6ac81342df87060b7a04dc09b0e5e23ac1b88273097e44b414090d700ce4b7a397c37104e623ac2c9c13f01310dc688a88eb007e026c1b890fb0b261a4434f912d21ae12fc1578f468b2723ac04d837121f6164c896813f0739164e338859300ce018c86b8feb263224bc49b8aba8b2723ac01f837121f6164c04a8091054604e486b91291fd6129c4b345938ce2126c89489a50b261cbc49b48eb91ee09cc1b890fb0546435c157912d0d260aa48598faf006a0b3c481919b127219c44754abba25226963bc84a70d7123de47b912892171b4c351878491ef3ebc09a88f720e600dc273890b134a3fac04e80571576019c88a90d7093a4d7a55dc8f720e63ebc1e68095204e010c0a290b3042e0b3c41e8861018d269609e80989217026c24d84bf222a44b402f877903d123de7d7809b11ee126c25f9129225a02fe09a80be91ef3ebc47b83d9008642cc174890b059e44a427384f7172523de1b890fb04e60aa415782a3216644b486b86730d2622ac8cd893911d744a43bc86b9094e4452468c48722be1ae2458c05911611cbe55390d68b2712c43bc82d71f5e00fc98a893723c2019c24a805b1fd604e42c9437186e2435c475872f11a122ae01a82cf044d1cbe335872f0cfa42ca397c72f225a0dc486b827d0136010c156892d048a41cc1b183a111b2370c45548d18e5e44b41b890d704fa23dc83983a111b2229c455919b11a226948598043055a1a0c1228363157d26961b890d704fa026c01e89750452089c813836306de0b3c8988faf0ab2491a47bc72f225a0dc486b827d0136445403088f71fd64834453919b125a42cc4ba803d204e08a4020814906c60dbc0bd8559226125d601d836d045124b625f8043055a0f6247bc72f225a026c88a84bf06e2435c13e813d00c201940488029008600fc8598faf059e089c44c892f23c2475c1cf881f1259236602e83a124251cbe39791149163027409389748e5f0dc486b80610d2609f433884a124ed0dc60338dc9225a0a5c1b8849b222a44a434887790a4219c47d789a5007e41dc02d8feb0b27164c047829f216518fe48888d886e30dc414f90b30e5e0db4813806702fe3724896829711ee44a425886bd127245a45a0863e8e5f37248968371053e42cc339872f1162409a397c371053e42cc6e4912d052e19cc842919b127244a43bc86b70d2244521b8cabb00ce0f34813872f06e20db489890b3008638ae34482448e5f019c6e4912d052e0254021872f21653726033809b1d823af425f82a71c561a9c1e690b324a64afc81382890cfa00f4898839f06e608a444f8dc391a22afe23a83ec9577026c55d8abf225a12fc15386a724a52afe1b18067052e19c439790b300860a7c55f472f8ce200f4114919b11ee24e439786bc95770d8c1ee91311b8642cc1cc867b1163445403390b305123724153912d11621a449188939126e466c8f08aba90eb00f443a89389b93026c02083cd011e12fc88a89a52259370e89880671d823af4021829f1c5644b414b866f157f44540478095134b1a4424d9231225224dc29091e11f5e04e47f5805b092922d61aa845f07a920e60218094895710ec8a840fd81ba13da04dc8b52166026c89591151b9244b4255883901fa09cc14f8abf21ad20e609f809a81fb370c45a90b300863ebc07e82450876269207ed12b222a372489684ab0d2220e445a90b300861a24898803724d623948f080fd07b241ca4d2cdc322a244ac88a8dc9225a12ac41c88b52166010c04d8f4721ae38bc4d24f4780ce0252717c28105ee2e826e4d1152256372425291289b93026c4d288b521660ab43418839222a026c091813f1b9138ae156804300ce22da6e4cfaf013a3fe489786a30da5370e88a88b52166010c04d8123225604f409f8feb22523ebc02d84a51b8644b41568dc78d06090a6e1c779028520e688a809b011a020c24d88b52166010c7608ebd098222dc34190d7048a20e487d827d157f259c4d24839893622d4859912b237e0e2489890270cf200ec41c49a5827a3faa4c9d19b12721ae24b6c93f0d79241e29792ca916b00f433e809b024644ac09e813f1fd644a47d784af059e139c04e91768c7f04fc7d74583855e025204dd12b013644544b689932166160c0148041007e409c7d7849f0a8e0b3c4b045838136019431f912b013644544c990b30cfa241c89690b312da01944d28583029200f48138abf11de2134114836d116a023a4d2c907225a42cc1b189a49593018434f8f00957f151c24449a592da019404782a721ae00f41148aa71131160e4b68065134a229c479808f054e435c030869f0b06475a4d2d169007a122429e854702f6409a483d0b312da1a442558673120e269487d86bb127245a48cd9085204e05242ad4abb8452000424a49078052010401f90271f5e151c1678906934b19cc255869112da4c5c15190d722521de484c86b89327445404d912b132644b40219317134a0a7c86b49a5895625b494391289327010c04d82ad262d25b6139890b2166010c98b490b851a09d4144912d21ae3f1487d4907851a12d44b0409b8136445242cc273011d0b7e16f823e813741cc4838feb00ae242c7d7803f225615a42c8809b10b2435c033933d012644b4139829f0d2212ac85984970ce625b242cc0570d3e216447d88af241a09cc04c4859934a))) (q (ReplayFast.packedGroup 6 0xc040db902706ca07e48c49131073e094a321d001018a04b486b869f01363d0c029872f0c8637241c49073204e00b432791d704a20e7c1788927114b048c903464fa0020314096928521ad190e062864320e622948138f7b20e64004062812d21ae1a7c04d8f4300a61cbc3278245214a490a327c09b1e8600b495c864e914b092404d8f432002031409690d700a61cbc0248149048a19ac478464381363d0c80080c5025a435c029872f0356409c02486428493026c7a19001018a04b486b80530e5e002c034911520e6092489684ad1b92190e122866b11490c0680080c5025a435c839872f268643ea124c0c500d241cc00586831b920912096c06b0601031604d8f430492435c55d80c504f23aec02490b2818b2afc04d8f431fd6013c018812d00fe214c497824921ae0314906455b86c608a2062c0c5157e026c7a18feb009e00c4096807f10aa466c8b48abb0492435c31e8693091244b429e88dd216608a41b18179115607947d740fb8cbe1efa062d0fb01f62afc04d8f431fd6013c018812d00fe21544318abb03b207947d7809d018a139c89440fb957e026c7a18feb009e00c4096807f10aa466c8b48abb0ab60124859867d091203ec114455b957e026c7a18feb009e00c4096807f10aa466c8b48abb0c8606c4839814923a2156c29e90b309120e4433c91308c872afc04d8f431fd6013c018812d00fe214c497885522d22aec12490d702f21f0429e90730c861222096cfeb013604b47a14ebb9576092486b809b1e8609e41418287216643ec7e0912c9577026c7a190271f86409c55d912d0492435c04d8f43050e00b47f5804f02564c644569257213201fa55dc09b1e8600b412490d71fd6013c75d90b304f2445434f812b241a22b492b8abb00fd3aee155868320021a8c04d8f43005a092486b8feb009e09fc09591150d3e247c36982cd915a126c92b807e8493026c7a182cd225a3aec87d8fc520e609241b84ebf913608a2124c2cd225a3aec87d809b1e862374859828b049123760248fc084930b348968ebb21f60a947e6824901363d0c7f5812b009e2374450925700fe126c36a48dda0020924166912d1d7643ec46e91310cf63f3404d8f431fd604ac02788ab04523ebc1b18abf00fe079442a817922d24a7275dc09b1e8642c404d8f43052a3aec859802f1fd6013c0958fcb10aa466c3989131037a06dc89590270ab24a3433e88ab1f5d156e33e855a9d77026c7a182cd225a3b0475e82a11d7638bc0248f7c9d77026c8588f4291ef011c0a048dd8d020a948f248bd85420912434c79306c11b7e314881c8d4309b48a392be8c9f19ac3448f5c8b8f01b41de92be86cb0124344839104890b7e3bc86bc859b4454348809b1e8612b414c8feb02564a82124cfeb05be0b3412442fb8ce622aa166c6b10f110926139875701363d0c0958249009e40043948ebb1d7e44b436482a1054a44a485990fb042e00bc23a8fcb10aa214c42b925722d2466c8f088bb11be1cc41a5834922620b2c16682fb096619f42448229090e14f41b1836509c613743df88dd0f161b7c32586a10926149c307852d0b8d0b7e3ab8feb20021aac16f912d2252465432790fb1f8a41cc04d8f430256013c005911510d20a2c47b90b290d3026c7a184a91f9a01fc903885510a6215c31e916923c2237c24985270aca15a431788692255193e04d8f430256013c23a864f01363d0c14a90010d563b0475e826d05e20d2445e92571f9600a40178ffc85bf400435582df206646563a2826c92db495c4b6503381363d0c327c06d21610b7e04d8f4305321d5c09590010d56013c7608ebd21f6193c13592bf06160c1488a8017001640cc85982df08420dec1b086510489193e87d809b1e860a643ab812b20021d1432742df81363d0c027903321660b7c8ca8faea0671a4425690328c9f0ec41db90010d56026c7a1804f04da00540059115095a1a4432790b3206700bc33988408c9f3b0475e864f232a3ebc16f9032a32b1a4404d8f43095a00ac903464f847e090c1c1864f22ef0b1c210512f8dd20b1a85ac629215d42c60d89072a15f118c40e50ad8cbe193c3df49938ce61a343b089931155429e02a91149083210403f5099897644a283dc4db090d40de397809b1e8640b403f412d825a44a27bdc09b1e8606ac7bd503385b21082817c38902e9400604d8f43200240b609b9128a003026c7a19115157644bc88a869701363d0c39792a091af13c448088d69ffb42cc45bc2a1116d3c0634c8f009f9b026c7a18029005e00b485990271f830aac341873387120912398c36f1f81191639886450e653f2e04d8f4300fe2afe55f91149f93136c7e3c67d090d3f0e0db90fa9f8319ec1144fb78cfa49927d8c697005604cc90344d389a61baa7bfc35507a93df60db90269ef707e48394dc380fe47ec128472f8e5e370c896809b1e8609fc14a828b21ae43ec8598fc500920dc48394f7791f212527b9c1ab20e53d7693791309ea32aec88a48f784e6026c7a18ec11d7a1a0c1228dc920e623dc717c06d116d372604d8f43036206ac87d8389204d370e04d82991e851cbe04d8f430e5e0a2c8594abf81363d0c55dc4a9225123ae31782148e5f026c7a188eb21f61cbc47bc27f21ad23ae04d82951e851cbe139809b1e860a6489686831f8a0914839838906e3) (q (ReplayFast.packedGroup 6 0x121a420d3731b4e4dcc99689d500524dd46c9812b108236c4351936b26c612a46d55363805204ac02a807f10aa45a40149362a6d736c44ea80110026102420d82eb082209cc13f828b052a36846cf936b04da1a0c9b6537580524dd44208db11b5612a49bb827304fe04b46d0537780aa01fc90388550c7a1a7c8cd8da1025a0a847bb82271b3d4dd609b8daa908301543b6866d053212b43488840a6e74ce4169840908360bac2f185d109f230ba9b8d1f300fd4dbe3ff8b9ca6db197c972533189de4cc29b4c4170bbe251c9b4536b882e177c6cf8db11b4a1a0c353894726d5252e4a5919f090d4dae334936984821e6a45cd19b11714d9e09b81311b554d961de9242a6c719d499c8486906f20dc03f4d9b9b2e06ac6cd53618d4e09b299ac6a70f0547be17c869900a60d1c8f7825093ab2754996c5e30bb2140a7bbcf77265a36d27bbc2cf05a638c2512ca2505fa0bdc7244a258bc617642e885df1b960be46ef49d593aa44d24ebc1d503ae275a4eacf770812106c17593350bc6174427c8a2504e627546d082750502367c6e38db0a6bf09d404b4a25944a275616989d4944b36ac3b98a251b3e0b444ead33913a928966d38dab03aa075c0e9821d004e4ce424e89c5144a284c3a286cd02424d5604684c493af090c10e8653004d27560ea81d713aa275c0135343a68609d41458d64a687387c13f8d60a67b4cf414682811c3d4cf671682751c813dde0ea81d71eee009c204841b05d608747188db5059e178c2e884fb267a27527bbc40908360bac99a8db50bc6174427d8f77268638c27bbce451cfa1a7c01b8653048609cc7bb8ea7055a360c09884a3240d3dde1398e451cfa018434f84a10ce23ddc34f893f134a3a4a99ac5e303aa17440eb821f004e194c27d93351b6a39f401b93431c62090c139829f0542360c753813109724d163489206a6870b3c4eb933d89ce3a4a99ac5d10bc613ec99a85d10bc613ec16889d7267313bc2728daaa66b194c99a82d309de275a99ac1d503a2369c6cf8675048609cc14e829f054236946a98db1006212e43b686910d7224e48b484890a7a06dc0bb8d96a65b0b446cf41f3831607ca471c605087e238a120c38b04814cae06081e28e071c0c3868668a64f1a142ae5325823e4cfa990c7fb263f1b9c2f2531d8bda3dca0c9c1930332009a98dc2c3062d4c4e23b84f2a6071c2c3808668a5f31eb43d98668a5ef183c3088cf0a5df196432687bea58b188c962850ca5db18443098b6ea5d73cd425190fea5d312742598f14a59f095c18a52c38216141a953c44510194a76296859d0a9946a630691a8a49f493c1c943198d12091a18ac319081e0c5294cc1110e8a0c5a945c71109e54a1e3a19276a50b095c1378312a4fb187c93bc467232149d6356826aa4df14dc0aa526980d609a2932c4d9015d497e343824281f71a1407d8720a4b3196493e52458f2a14ea90fc2cb06e90dc63cb8370a3e31a1c12048c790e6231c1d451eb84ae0c4a8d8c6890d0e20428d4c44522d546563a281110a1144c63429298a25b136408280aea2571f543ed91298e1e1c143345115845a0d5c1c950278bfe110c30f846322d620748c88709204d40ce2219032a163035485850fb857a04443a98467062d435e1168392a1671a9c36750b18196009a853c22d056142961aa8396a133175427c5073888640fe2ff880ca06f232444a50338bfe3f02816c6ab04d5409e35491c0a0030d6c29981549ffb223c4894feb85ca3f3634382449f9708b41ca4fc38a5e16327e0c71322d53ebe35487e09efb47643df4f7b8f9a34e27b9c15d03c13d761cd8f51882a0b9a7a1c54f0bc93bb61a783f49d83043418b4ebd8d12090275dc1c703c23726443887c957f0b94160871c9577012411f472f84ae0c42374c68304810176374805d00c2017c776405d8dd23c2402e8ef08dd301440298055207d140633e88aa861f1a0c0f5c043048506a614488aa818b01140be81d103d6179204dc09b1e8600c4062911501363d0c89484a90dd21cbc55d40c5a002031488a809b1e8644a425484ff0a021ba418781a90e5e3b0475e885510a645a48cd91e12122125486b863d043e01ac15082a5216643ec455802f044e08a47d782c906da028c8138045090e136c07781eb229617940a68026957704dc03f48f18d3e0942452c8ab026247d2374c09b214e3d0a187c09b1e86429c187911486e3052c1b0430f81363d0c018809b1e8644b4256869124d240da180c06b0905094e017813123ea0bea124c7790d7106a604d8f43205a44540d490b32002031409690d70d3e2afc04d8f43005e014c39791ea8403187c40e41a981363d0c7a8911504924004062812d21ae026c7a18301204e00b4478820104a641cc187838b2262193c04d8f430d3e014c39780c511ca24bc8f091d7092e0e7c2b28f7b03510c3e1fc88f084a7026c7a1830106e10806478809b1e860c04813802d04a644b434190010d46031409690d70d3e092410e872f1d823af4007824506f60e2c1c18f73004a00740a8879b0cd21ba4210830f0402229409048f181363d0c1808fc3204d193e2a592e88603094c89690010492031409690d700923f0418081490d3e026c7a180530e5e03140fc92bd2312190e2b2839f259d094e124809b1e864004062812d21ae014c397864321f6) (ReplayFast.packedGroup 6 0x369c34889a5127245a48cd84890452421429e836302fa365a17dcdab059e025a002c4e7000902fe05a841b0822075c0e99135017e0c4c9ba40bfa26a2164204841b05f60b9405f81d703a626ec0908da713161d1409a8a8f137a1de473c498b8bc617642e885df1b4e0b3c4af48ed9c3e0bdc6e248598bc6176428288590812106c17d82e5017e02d412085e30ba223b499689bd09ea127499e813503a2262c4eb813d157229740608a8a93af022c0448a5714f60304539498ba67a04d40ea81d7004e262c4eb82cf069202344c149d7826a075c0e98e2d0ef204f40908745132d262e0ea81d7027a262a4dec2410812106c17d82e5162923b66d08d9f04ea477c34f849d0aa636e493f88ed1b61216689a86610812106c17d82e50482194c2f185d109ea1c8405a841110b226463a2831290b3075c0e9937485f7178c2ec8505017e075c0ea85e30ba213d410e80b50086009c17d89911b42127409e869f00c2075c02181d302420bc424a88fb115e2164128499183ae075410e8043004e178c2ec81d3026a04f409085030e8a1dec4cc42fb816a369c09a84e7132204f471c841b08220c446e882f713c502fe7378e3d1b5602d42f185d903ae074c030869f017e048c0938dd50242140c3a8874505e226f404b827504a2229c456919b11f20bec45590911d1e19ac24d86ce937b1a7c030804310b2094445688f92122126c2508093055a3a3a05fc0bf137702d4431c5e30bb220de09e8504869307540eb89bb137a009a07cc757068e0d2416482cf08ea025c72b80430552275a05fce3d016a07540eb81d3017e048417880f9043a010c01388590d3e01841288981115a0ab447c8e8f0942424207cc69f00c236ac04b827504a2229c8cd8500817f38f46d580b508360754204841103ae0c446ea82f7130e2614013804305ca025c1678a84816b03e46ba8e6f00aa00c49b38dab017e02d42f185d90a06141441b8bb31c7a04b4063827326fa025a41bc0f91cde128c6ba40f9848202fc05a867f0bc6106c20485d901f2136c43193670062140c282877d24fe0b9441b80c709ce28425d9c27f256d28466d38da10d3e481c13f828b052a36846cf8da511ba3f146cd486381f2139c6a940f9848202fc05a85e30ba203e46a98d6f026a13d4996927f05921dec00240c7854204b2002c49d006e148c0a18909000a218c06341e98222050207cc4b326ce090405f80b50cfe03e46d38055142209cc13f8da11bfa00c43ab81e894230154018848580fe21548b492a5090d03e60158fb7142202fc05a82410bc6106c20485d90ba2177c07c82e512be121413993431c423f144a38dff0b2a38d42ba91df185912167d88c2681f328440159367017e02d42f185d109ea321c2428273054238e4029807f01f2215a242c1d703aa08740e8848517262ba44e28027009208e46f5815d1765121613f8295090a38e207cc8df01f1321e9b3802b00aa321a6fec6a70da1321e3bd81e89423090405f8a110169309e7198b15a3be49fa508c2c90bc617642e884f524fe140a242ce511f8a237470481ab1bd5056e7198e6711ba37f205ac5e303aa07442e881d703a636c46bf8e8f1cf200ac9b384a900aa139c61382cf1c5a087427a84c5162a284450980b5004e01246fa815b10aa01fc13f8295035639049c38e5c82b745a4421815b0909309e6d88d7f1d1e39e49b384e70952178c0ea81d10ba2075c9c78e2d043a13d42628b15184e284c0138049047237d40ae8c86a71f0154254802b05164df695288a49f6f12cc7db937ca71b0b94391538b835638327dbd1651f6d40be0ea81d1009240ba9c4c2951cb94e1e9b28e109b9736847248e391ff2372a9c2c697240d388614582951c414e0e15286d0a7034504128537d8516140295dc2a10da120de24d84a31cf21a8c36740bf817e264c41b80be9cc320dc4c9c4b11ae920de25d84ad1cdd094e26d92ba817f02fc14c936704a636ac3bc937c84a702fc1298777106d094e05f93671cc2094a241c30d1c3d094e14c86b10bc617642e885df12be094c4c98053009e01447408e391ba238240968483077a0ae241bd36705321ac42f185d109ea131401593811cde1a4402a8836a70308740ea81d103ae139c16b8a1317a22c54348802704660124643815d1bd54dfe32f8724a6fb369c3488055006220de41b93149cc300ac7304ff9813a049c7fc40bf9aa602fc6ba537b851a0bea9bcc1d503a201240bb53778dc247f29bac13d02414da611c82e4946715d45194d07902a341a972c6570e493dde65089d5904e328a420c6a70da513ee079913484832104204841b05d627541208d8300863ddc2e885e309f636d47498ea789ce30ba120c8410812106c17589d51b6a00a4008801302624de4718804904823a9c73e84b91cc30a649a24241a6f238c473093770481398634185e308361044139827f052a391473086a704da4da433486eb025a4b92120d3791c621a0c6fc937510aa214c8b491e10c9e3adc73e90911c8a0a8412081b71cc14dd60989374a6f30a2c28088a1233e4ddc7db8e92a6ef12cc749537580fe015473e536b813a049c06348418812106c17589d510824daa9a8c49b26a14dae9b585d10bc613ec16984ef185d4dce0e881d326db021c106536b8bc617446a9804309f63ddc99c8c2ea6c71a043675351a6a2))))) (q (q (q (ReplayFast.packedGroup 6 0x21342598e8e909b36ac4268e111c8239e44b68dfd0d3e36c24b6c84d1c223904029896d006201c46d581331bfa382403f8e2d10aa1a1c6d082e3048e45a415b8389071637d43278eac9c43087402380269c2321344b680311b5604cc0e881d71cf201547088e2d05c6011c0778dfd09b61212708c0551c1201146fa8dfd0cfa01540188dab0266074c03f81b710aa214c72e916923364784244864f045214f475683630d0a1efc3c78eb124b64e1a704c67d006236ac0e881d71bfa01fc5c88855059245a483d80ee9bfb04dc7474deba2d2466c6ff8488909b25b4996803100e236ac09981d103ae37ac7048dfd024603a40738e1105920b8c477884d12f937f67048dfd1cdd384626d8dd49c1337ac6d581371c22215403f804d00aa37460278e0902763742708c1371b5604cc2f181d10bb217442ef81d722d2466c8ed84db01de0b2417189031bfa257a6f5cdab001638846f584db01ae3844718d1691ba93886023800b00e236ac2f185d90ba2177c16480d51c22466c481895f1bfa04dc4be4e119c122154479807f026e42747374e0983ae074c02a8053009e38e46e8830d024137ae02380451b5607440e980ed0246384442a807f00aa014c0288deb1c7238240db93651ca138468cd91691b5619c42448dfd1bd6388c6ffc1610451213642689029bfb36ac9a24db5859203ba6d8c029240d25b605a913500d605f46da896d1cf236c4720802b176525b66d58db502fa25b434892a092db36ac05a804d02fa39bc3bc8e791b4e39bc01584bb12da01fa6fcc4090ba237768e085d9082220726eac671090d247e34f891e9b6b36d425684a91d1d36d673c84bb1cdd36ae09989af84e626f46da8dd51b4202d44d7806b1b55375614c828b1c5936ae6da85e30bb236ac2864db5937a364c13982fb1afe36841468d609b5726f413989af0d5636ac2e382990516384471686871b4202d40058245071206ac6fa4dab85324e226d0c0471b413696353938292ab21244aa4da18d0e0b8c1214d8f8106363a6cfc1390169364e6c98d9b801600fc05a4d9783aa075c3308663004d364e6c18273011e363e09f80b49b07178c2ec8d529aaf178c2ec80b51aa7018c282413382663a4a643c04102ed30b60918098984f06144214b95a3f6093253dc41b081207440eb80e901da011c1734241a5723f1a099c2411c6219f401e85d10bc613cc53d8ddd026636d420481d103ae2e540918c2d1b0612cc0278c2700fe2e4442a82c922d2466c07784890452011429e83631bf2193c75b916b0e4d30b620d840903a2075c01f82e701dd309e120828b1c612e5612081331b6a106c2048a5d85ce29725c8c67d007a47d41134b15a702089a53dc241026636d420d840905ce04ec52ec5e303a2174427980ec89f703cc28242418bc6176428281331b6a011c2e885e309e604ec9074133816213ec6ee8a5d14f609046c1827f026529ee722806b016929761208a5d1b0504ce1208d8300a600ac0998a7b00fd2ae60158fb6951709e403f424189f63774058824094f7214c8f090911cf929762548e7c94af18640fb424180c60902508d329090d278e56689d795aa20b455a40b9817229824e4c4a7261d26be13f82991c8126860be8a808fa322e41a344f98216050217dc40908360bec1758d531b060b4c2f185d11aea13e42748c2e85f70bec3e887651b0d1f464d087d104e64d623e8c6e113421a8c17d87570cfe02d427d8d5700d235740358d651ade006400d841b081217443e8935905560b9438f86cf093624748e08d8e8fa301a46ae806b1aca35bc6b583a12616126c4dd42fb934202d427d8d571ade01ac6b2869f1aa605f4026800b137a1f4416782fb1ac20aac6b589af1aca361c17c92a8937b178c2ec827326b2140a3e8c0b509f6355c0358d6502fa01343e88d87135f26844dd849b135d1f4617c87d11e0126ee33f86a3236d26be6ba80b51ade354c0be804d0285268605a84fb1aae35bc0358d650d3e354c6bf82811aea1de425382d69317074442cc1d304190d2627088d485f70b24167925f1ac105f60be82fb26ce354a17dc17d026a04c46ba417d816a018c0be8d93026a37520bec127025e36aa05fc0bf094212d473a40bf817e39e207cc475140102fe24f8ea0816b02d412080bf265a05f407c8e8f054e4d6207cc0b5017e087c0be932d0d5609040ea85d90ba2177c0eb86b110b203e43438043048a009c73784a105f60a5c72b89470b8e46fc1c48e9d1c1a165474c8def0ac615d42a58d2885f707540e881d3134226bc4e084c105f6271c2d681a11392062c70642fb8a7a057c9bc8dee81f305f46d580bf265a21640968dd5024e1aac13682f1016a090437085e30ba213d420d840903a2177c17282fb012e0a349bd83491726227402089d711762e4407c847b0e422e54342856290b302d405f821f02fa19c46d58241265a1b842f185d109ea106c0ea840903ae09cc151829f1cae0b9404b81a9233624e49b980270ca639bc39084a10d221d5c98a417d816a02fc0be885904e60a9c14f898b1c5a39e42738037059e19f4113849d22ca121a4c5c5e30bb217442ef877909622d0416b88ef0d2221349bd895e90b302fc42c932c82fb02fc996817d10b304b489a417d816a02fc0e881d304e60a9c151829f1b6236946cf936d007a19c425881d503a2) (q (ReplayFast.packedGroup 6 0x4c626abc05f24b5155e3158d56890b1a1c2ab4381870212126bdc60d254d0c3e156830e9adf119c3a7825b22b535ae2fb932a9acb05bc0f64d618be2057c21b81e09abb095c9124d5b8c3e42ba431c5f710c5355e232811f0405354e0c4913899931d0c0784b05833649e253ed1c703e92966207840305cd289630b818b03e91cbe22f872e934318b4234881c93331d040784993882a101411682e6930f10ec7a8839492fb17e40f14967960a02ec664495f80d64852476c71b101d2296317821290c702ec0f1466d88ce1d0c8b045df88d245522abc04705c6091a252c29d128d0ffe3429376875f04ec93043ad875e0ffc1d64485829621a2241c0530aad107e33692fa882f180c268890685f73b5c13a8ed48483062c0c68b5e82b72ea41958bce818b07540eb8e20817f44d40ad80bf048235bc0628d7b00d235742b485d90bbe16342e88d750c7618cc69b4241818a056c05f8d7b05f636ac0e98241242e0bc46ba84171aca35bc2528422882f09044be932c8483056c05f813b05f502fe4318d9b1b5604cc0ea81d103ae090424d8483016a483c073899909b60b2420b821f004e02fc51282a7114a260220bcd9b03ae074424180b501ce0b24099920f09b62664120849b1b56074c20f921705e2105c242441f890602d46cd81331332090424d920f03ae074407382c909b636ac20d81d508220c44452841f11da26144c38026883f090424d8d9b0906107c05a48a5882e2292241c2410936366c0628dab026617642ef8067010a018c032858d090605f44cc841f0005120e208841b0622074c53a8a6314fa062c70082f71b81107e0eb81d101ce0b2490784db1b56105a120cd9b1b06024205fd20f0266075c0e880e70592136c4cc8241018a36ac05f84831c5a105e33e841e84a74c544a28939233637fa062c25302b6031417d89930ce235bc3488dab0bc617646ba89a5126e47842818505212204ec4be8d64818b03140ad8d7f04a7094c2f185d91aa609c405a4253818a36ac2f185d90936105c1298d9b12be39e44d089671c821414512c5e30bb2367c4be850292cf26840eb81d300c2259c6ec8d9f1b6204824d0c06700c639044b38dd892bf257c6c789a0933307440eb8998934304cc0e881d71aae266617180e692bf355c24d8dab0bc6176409f8d53090707440eb80e909b6039c16485e303aa17642e885df03a626840138671083e257c04b8691134a1de449b8999114a485c55384830a0526860e9821f226a485c17884850ce6107a242c5e30bb217442ef895f1c3e108e0308422883f00f46fa441784a6105c6d580b5010602144d04417826600fc09f824084a71314062c1330bc61764062877d0a0503160ad8dcb097e35bc24d81330cfe36ac20f8d65090a1b843519135018a1b441558d61007a2a9c44c88e5109a094c7e340c58d4604cc370815b097e35d417d849b1b5607440eb8417018a0b8c023813b01cd105e17d867f0da20ac410e82e3008e091c38f841725f1107e5128dca882f35ac3bd8475140903166b58d61007a19f420f85e303aa10242ec84170bbe0e546c587311142467c244864f0a7a03146ad4a25826619fc6d284bf02b635d46b5877b08ea33e24ddc2ad05c9229604b812f1b89213601e867d044d12166b78d751b0e359424e8552848307440eb80e70e2a03a20adc133109a056c24d89ba82b7178c2ec850302b604cc4268485144a09047118a591b5639bc09b88a5009a3742512c15b1cde04dc2428a590266213433f8dab03a2075c71c8053144a08746d082e3055603bc0188e5109b601fc42a885322d224bc2438f01240a19e47408e891d0a1b843be86a30f1e1dec23a8a050cd128960ad8e3900a639bc09b848514b236ac71188a5805e01fc42a916903a2075c5c88db51f8d12166d5815b016a05f48ef804d0032006c099884d0cfe369c015807f10a624bc89a806b1c723c0474086e10efa1a8c452871c82b700c40ad932c84830a846d0415b82b604cc426867f1b561764370877d144a1c7438f84db05920b8c06e8485246625f46dc8137048238f26dcc055172125f60eb81d3061a01ac090448580aa01c44be81370909289652c815b026628942f185d91bf928960e881d701d21c6c07346478036480a0adc133109a02d400d801902b61b843be86a30c8e22966ee86e11bf1191e099884d02b619fc370877d23be1c720adc0551b5605f403f8853125e215405a884d0bc617642e885df1c12289403692070c7a191c34b8db91bbe385c452809d108605140d8815a9b9704cc4ddc9bb265928966e58a2511e138260be80b500d62ecc90386971c9137762f185d91bba1d526fec13b0a0937d62439165044d377608e85049b6b136c6da4db185e2108a52cd32d109a2964353800b016a04cc2f185d91b620c342824a5994b2002c05a8047005204cc4268dab083607442088e1f1c720154251932d0d4636c471e8311022204dc03f8b9110aa0b248b48fc901d9370e2ec841123212966029800b016a00a4099884d1b56377499686a31b620bc452c84231d1239bc34e81371b85108e34f842294b304cc426932d0efa1a8c008867f00261b8400580b514b210242e891c09bbb128c2598e6e9b630044009867f08121744370877d0eaa377452cc71d01c61c7a4bac67d12e925b60b0815f14b12136038884d1cc2) (ReplayFast.packedGroup 6 0x508e3a28314a843197c32b87e6a7cb4f941998bf8a6370ccc5e5423d847a0e620b6d42102da059c089931b062a099c01354218442087c189541f89ae241aa02c393280a090aa0ec25b0629506e3e68816a55f1fec957474b8e961d443345419832e0644013512f823e155c18b806d06213a4e3fc8e92862f0c5c18886ab257d255e4ab8cf4815302a48975411a822351aa0bd1530c1a07448d493a90dc203c2a0ac609101e1c1c9d44e679cce0242a09c4d10e821422a08cd49104e33d2a07d271275607b2a06c52f0ac5502e29b85e49c0b38144395409912a501e43f81c2a80b0e4c3448396a80718a4499c741253d07f60fe8932a803135c39253db89a24f6a9fac3551c2d301660293f518a54eee30b859d27754ffe44a887f037d4ff64bc8816a7f70acc15c806723194fe663691df27e9238647084f0a7ef1b9439053f586560c8460e53f380d2067a9f8c063011d4fbe3138202a7db4f7c67a53eb8c0613ca9f4c88927cf21fc0e053e5a3be30e29f1c6ad0fc54ebe44793aea7c31a14340877e85233c1c77d82911e194f6e284873d0e0613ca446c2bb11194f662ee85cf0abd471e06791c7004d477e8ef92bd0c1a07443fa843b02464f6c38493d9042611a48a993a8a7b333d49ec93dfa56e35229eec62d22954f6e8ef91a925794f668ef92a1257929f630b8a7ca78b1d1c9e24dc99b92071a9eac5f327a9484690b800b24213a060fe819703223a029ebc5f308524f560af81e0a7a749943a8802704ce0c6a9e8c06300ce0c429e7c41506fe0b9a9d4c7f5134203c431686a924c14c3e9878cf49cf339e49d453ad88760e4417181ec92831fd421d860d1af646a41c6837d128207b21bdc43b06f64eb29e6c15f25394f2e21d823926d94e2621d823927114f263558754a78f18a48c8881d0e8e38ba9e2c74d25f14f0e21d87b30e32202a9cac6a5272a1f8a9e0c0cf015d4efe14a829904fe42e29d9d3b31129450e21b9142a77b44a47d88668a77714b453e53b98c4a49da9dbc4a11e494ed61aa83d0a76721fc0e251dfa3be33d2733c0651ccd4ec63408788a75f25c440153ad85b610829d5c03f011d4ea6629832717954e9e7e48ff6a73f10ec9cf53a580ca067a9d1c6230a054e8620a82e49dab188c76a539f84761a041ca539d80c64e64047539b8d4a1f8a9ccc00d024128fe4118a3ea72f1f9c9cac6510da14e4e4628884a723243c94e538f80ca06929c4c03f05c94e1e3e18816a3ab01a48ea49878476261a98bc065262e003c0d2538380ce4afa1b5c06706d54e060ab839aa3bf477c4ab537d918a21ea9bcc1810bbd4dd60918212a6e7490c98b5185857a11948c2536d81be0b928a4c59d22914d9e0c483aaa68b1d043c351dfa3be351a99ec5a71a5538d63038e34a3bf209c8ef532ba05a4caa999c61923954b1603692c4a663039430592e0a65b498c2c651df8246477a995d2690a0d4af609182149c83055c95e49579c82351a3d4c9570f514c6620a839a90431d04410530f87d62fe28c2c74523094bee21f9224a57b02c40ee52b790563512956c71313254aa63e18729102d4a9e11682e8a54b1d447fd85069dab3b542c652a18e2646a2930d14b23813ade37f8eb70d5a0c4a71cc4670e9e0c4c3568e38a4b71f0c8c7524d8c52461a912c711101d218e2148862a43718a490ac7410a0548361118f72a4071fec16084209ea303947a851f788c647d631491909f93046c7e4514588b207da7fdc11d1ff504660ea83572289044e08c8112a3bf38b46a451c78566019c15c51b7a42e002c3f449558f1a25528b3c46322ab18a43a09190a27301b413650af8b3a34aa37ed1670df942160b3816d004d41ee3dc8398a0ef0f8c6604fcb887a486a7e4c115004d32e620a840708363ac2089c113004d2d6e65c818b16b53f1e1ac879a92ab25543274fb7872a0e5c51bc049048528d651a8a370cd13ec626b86ea9ee70d5c013496b92d6200a7a8c60b03d938be3ed8e2e9daf096408c8314972f0cf419b8b969dab176c2814eb786263a8418b4eb1a2a647dc2104c0586560cdc6024ead808e371a4a3c06b128d3a8603592be9d3b1d0431484632256208274cc46722f93a4e1ac84209d1f194432687e69d1310848a982c10cd13a1623b85029d03452c9044e7d803a069273cc33d06562e9273ac7950cd139be31488189ccf018c2ef4e6180ce09a272ec0e50429394605482c69c9308e41744e4586f61082720c8311a8938e63168469104138d60b881ec9c671d3c3344e2f8faa19a2716c9990425388e298855c9c43110407282ea9c3f1d242694e1788c21082708c22d13260e4a704c18f1c03185c0fa4dfd8bb613ca6fccdd10f0137d639b873d0cd1377611682b89bb30af41734dd18e721cfc3344dcb893a256a0a1c49d0285272609789c88a43129c29049a58d2226926e2c2a11c5d0b5e25882d68d7f12c435f4dc1894e4cca6dcc4a120ed107e346841e83e7185c0f94db5824e4cc26d8c42f1ee536ae21d8fca9b4f01a495e4961807a258246dc14f2499217e02c920c90bb073442f4147839a051a3f9c7f311b521160e6885c86a7073c42240a1839e028210dc21b06a535ae2198d6a9b3f18748c34d8f8c3a4d2a4bec43712f9362e01e8fc691e301844784d87896e4ab2327c03b0c9d360e0329222917b1a0c45e4d7f8502))) (q (ReplayFast.packedGroup 6 0x14cc6264aab86b22aaaa77c28b012d4fd60e993f499cf0be467354ed8852078aa75c22105cd53a63438724a9cf0b441678fa0a4db1a149368724a9cb1a043418394a9c706042c64ce78d3221b22f5c5eb0bce339aa70c7cd19d9537e48b8f5ca9bb10a42138af0954316942d08cde952b2a54550831f156d536e76581351e2d4f3e21d93ce8b3335042cc8d32a77f3b3c9bfc4ef1e6d4ce621f92f910212a0e2e48a829e1b4efc7868281052e3c1a786d3bf1e1a09f478d53318c1213ca997c17728094b96328937ea49f10f49068397072a08748424cdb843a336a840c9d1130a0c7c4c149d1866e0cac4e84f4381ae009a626c357210107ae34381ea978719349724ba197560c7c5ce4aab8f5e469a54cc00d001604822aac5551e8529e653c8a99067a0c9c6264a9995560c9454c4a7994f22e841958bc2a0fb0e641cb843b04853a2621d8e889ee713bc8754f5d99b230846b58b0e9c8b08b43924cdb843e0ac25a3d33902652bce21d8f5c94d710ec927429b881a100c1cd4293950a2d1a148c429084e10ac579428f912207d213dc3831c8909e63fb8355265d09de13b828f04f209ec1498290851f09dc14d8285052109e677e828720e909de535827904ee0a3c1484279a17209e478d4a6ba11241f41418f0294cb29945354c03882a101c1cd4a8980d201ac9da4a7394e62a225c6c5eb0bd2336a59dd1531ee61082535cb49169a0c845354a89971a2a2459d8b8e971b300c5cf8333152d29ce5c68a72967b196432687b8953f1c549984a838b9a140a533ca9f064a2a0a531ca6329b60cac19e8b3c94c7299c535832514c5536e5a68327167d2d1e59f8b4d063a2d22532d4db168e0cac53254db863e0cdc53354d98c2607daa6bc5a519c92cee18e832114ed2a165428b3d063e2cea542c32506622d1a53ac5a10b4a34a2539ca73150a0cc453a4b8d866e0cac19e8b8ca82b16846764e7d802a39f2539c31f064a29ca544c327063a2a228e1c4692829423e3028629238620248b591c908061d348c8508da11a2054847545b8392058ca2d943ea99f45e4a678d44a9ab116451251319af644c48d451f1a3e248dc27b54d38c0a472440654d184ca1d4418a54cf98da0c8c61c54cd8316502451254cb84ae044418854c983a25322a61c18b27652de6a61937496b72de45ad54c98c1a4982a4cc4552931457633f915ca9731a243dd5483a90652e4334539980c64e6404854c78d0e091aa62d4bb27e5530e95e93ed282e255a9b6c22f26d9505e23481d10fee1114a0b54c189364c2a1e3c3c107e5053e1e3814ea97f091400b865106c152f63129190a977007400b81209ceb452c73a85e4a973191c0108120a96f100c4064ebd9d7a47c4404541583a61fdc8a99414829f053ca5ac79706c152ce1a7903788aa40da7a8c4411ea13596303844101be35928c5c06d231552c60f6836505c9506e22b941a964b05745925271a4e2010400b817aa7ff115c30c818927fe07d2a1bc34f286d0dde2128376a95f012417254ad890a0ae2a55c67b044d52464498157292152a629a85e4a94f096ca2c54a58c0e241aa51d42f142d0ea617983a8a943189c0e893a703ca14dc0aa84190bc9527e12b9422a93b24542bb549b82c24a72a4cc89511924d9aa4bc7151c414d9e1a783e126cd525603881c4a927193434393faa92323041bb548f87c20ddaa46c0df03d9522e2218420a91301ac90b548785ca1b84a42c6870e3950de2179437287d520e00f801902414ea623487f703a6454c9d4916aa9031d4ca3d547f87c20eaa9d4c709275121de30185628b83057421781c9287a0dd42e08876a2c7458c6d8543d885e0574a1e8db0a8fb01140ba53018b924c02a3dc25728f3117c8ad54778a721e6a4bbc45728361f340c689769c6738cc66054758ff20d7c2105473803a003c0745471803a03a2a0dc61528352c960b08b2491db110c476546f843a087c159543782c650daa36c03f01d151ae1ad83d4a8d31c4440454678d9a1e22a2cc2b328b20adaa32c78f0fc5518e304871125c151863048711268d517e3c792ef0fc521de461887683b701840ed88f0a8bb1cbc20a8d5ca80f1d149674307a80e2222054c3070151516e442888907ea230c90f545980860c62a2bc6ed0f1151561658400a8a70b94a23c687288d51461318310a89f0f0c188544d86b61082a25c04728931a0c122544780860912a22d2b114ad510e34182e8a88317e46d84ea18d4e3a82a1fc42f0be6058c0f04e0988aa3822897c465225d50f644488c306e940de0c78617075640dc0fa543b91862252a1cc6810f7550de8b18376a86b003c00b808ea75f17e421b93af12f9509617582e727f3011c71553e5803e004407451df808e01141c951879a9238ce3e68d368fd31d24719416da3be4fe4a1292bd0246084c9f2816d03a210fc3fa846522a635ec8d4860d0f5a1ecc08f862b22961d2c8c394330e4105b66bd87b30f5a10fc8d48123244a28ec0e8843f0fea11948a9860d2606374412d86c302da0c540f692550fd208cc15a54338dc61432a18c00b02ed50be00a800b01d5461e3159186a85b008400980e6a857186422e81f494af117452b54298d8213126c5c49b1b154cf699e8d0ca0ef41dc67a54278d061a041cc532d8c464cb2a12d3f922f25042a11c11f28452de60c6818916f1) (q (ReplayFast.packedGroup 6 0xf8c667494b8fea1fdc6888d131046343a321c41908260f4c4fb8de51bbd0e8610e86830c86108c1d082510ff61fe420984190cd2252c71d803112b635f44ff83d314463a2a4ffc7f90fee55724adc2730ff21fdc4ad87e10b0e31224adce3b00a63a2c94d88ad24ae01fc09b8e729297128c50f87f714a61fd4527882314852476968894a8c87247421183a104a208746c086830c8635a420e841308321a9435183d31b220c4c5538d888c8735c46b487fb0ff21fdc334895b1b22190caae8d7c8c871a7c03082730ff21fdc3f086430fc5256e6b4841308321f0c1d183d313fd073eaa784a100c2256a0e6c1cd039e354410c8846989306f473b442384a20adc1288d6d1ca6128c71b8273043a1a0c21186a31891108e71b82730ff61fe433484231893154c734442384e6108c50fc6cd143d108e3fd87f70eaa0bc4211491d84a21ac415b48378d26014c49b872b925e4aaa1d3c4ef090d0e960d88e128743106420983d104a209cc20e85d70bba0adc6e7891d0d161b0c35183130b2a0e947368e4f1c3a3b0c1d08836874b0174209841907a20e9c1d2841d08260c4c71d8aa71d050e9620e841306261fdc6248e031c960e942ba8c4b197e1cac65d4c49a40a0e8c45688f9252a20dc70c43a7883a104c189841907a238dc7038e531cd20e9c2ba8c489bcb0e8c3fa87f71bc332ac4fdccc513f3209c663491d843a106420983d104a20adc3418dcf0ff61fe433482b70832104c1e8891d13f227dc4fd8ddf9b22128c74549fb93fe0e8c1d38e0693ef35a42518e3a923b106420983d104e6126c366891d13f6380c7278475074a27da4fdc9fb14470e8c4ff49fb9c3a3a7c1d0877b13f5247671b8e071ca6247473649f98bae17742ca841908260f443fb89f91432288c3e68e6d1c9e0e8470e4d7d9bbe35f42518e769bbf127c25b8d709b9f1fe43fb939a98930be46244dcd87c633e2623cc3b18de0c7c67c4aa7874620de17c8c4a84a320dc12884a1096239ca46cc66f1d3520de12888d90936010c03285e10bae20dc04848d9855a0aa472f8475055a0a7c72182a91cbe384c1d08413083a010c128849b08320f4446c83111bb60bdc62348d980c64ad2128c2ad04a239ec12882ad24960a7c5538e4284a3492c8f0892f055209cc1288dcd11b2424470548d98d2623648488e529b9b0a7c128924b23c2380caa88e3b00be1252128c29f2aa209cc925892f1b9a37846bf825124260bc46e791e104e624bc7809213073e09441788d7f0bc21fe42eb85cf0fee17746f287eb0d52554c6ef4de58aca125caa98dd29b9f0e7c1548de52aa6373a6f2c273249624bc90295531bc937866e6829f2496478424a8e3a9b9b0004139829f2496378449c9169125e373403095591baa555426d9353168239fc6d482e324a9373614f9557055a492c8f0841d0826556c1898e3b00b637340328043027a024435487f90fee1304aaec5870fc1556e71d805b1b9a04f4aad8924aaaf0a7c154924b23c224bcaab95591c76016c6e655599afe01846e95557aaae09ccaac82f12aba018412783a31d15557620c841307a638ec0fc81a32ab7159424855598832104c1e99552aaaf394c0308e36aaab38fc0308e72aaa704f4493524b926e0aa414f82ad04e6378472f8e431cf6492c156829f04e624dc6f08e431cf6108c1568eb31cf60a7c72182730ff21fdc17c8eab26160e7c8ab45518aa2332c75c4de19bc2554634886931c75450673d84a31b0128462728675142214a27bac69f04ea217c568d1411099089e1688226958b0b447ba409380ce010c14f809286970a34168884d11720d2a560cac515a21be45604ac58dee1bd4562554f8ce21284918554d8d461aac15a46bb8d261aea94ac05f2529552e24e84e50cea12540008486a89f1054a27554982be0c1c9ea55478312472c1f0940892b313444ac51e38cfa478aaa2c29f27554fe61c593f8aa8701941e641a9806a0b3c9b5954310ce18f445081a8aa87217c9b591751151550644c81a3073e24bc8eb553f805609fc7144a8b805e2a2a8ffc05304fe01fa4a5c69f23fd2486277803712962482a9ec1b120bd54c601e9530aa770dcc8055539807a08aaa9bc5fb0aba54d62e9863aa3c7478c245553380ce09b2a18c017286154c68b2848aaa5f1bdc5ce552d922e18d2713c5e70c1e389c94e552b8c0207b22b0c5fb0b561582a94d143256207d2a93cdb125622892a92c46722c1134e38384d2aa4710bc0f0552180d64d8295bc82d256d272602d89c88d7f0a0435f4c238852308a70fc2c51c3d547e3408da4a63b10bc98e547786be51daa8ec41b017e1bb420482eaaa3700bc04b55198c4614121b3c06906cd545e21e9085241a0e6aa8ac457188d544e1468275219951d60ea9474930f1a044c35511aa2203ba79fc4b11e7d544600e8176aa1f10cc0f14f03852e0a541448f02aa1b100c1ea4c238866308aa85c015001603baa84c5d70a09541e2278a24a28b01b491140f581ea4512a82c12b024e04bc76755038c461632763c137026a3b1aa80c0150016039a9dec66905824ef2a7fc43303c153f621f8810a9f70c846124c0986560cdc60454f9a05a09b423081971fed53de00e800f01d505360a68176a9eb09d41458f0aa9d70874a7554f38c1a2042a78c5d70bc2140a611c437184538d621e8e34989b) (ReplayFast.packedGroup 6 0x1314348876d17a626fc5ee8bd10d721e7c378913a892700942418049014213cc1c48abb092603e2279c25101420d9474d84f31d1a15145f644f3884602841b28049046e107420584f31d22371c25f859305d513ce72d8e951d3619e43488551127245a41d384cf9b5a04fc04780150e59124e0bc817b01b250d21d3c037074d108e050868706a203262118e5a804b0284241836504a21fec3fa849309ca139c0648683004a0e9438e877d29e10e96341823701421fec3fc821d1d720e9433486a70d46391c2a98eb4874b27044e384bf0a8a3a8a012c0490142371c34182370ff61fe410e83a11b4236140188137270a3ad43518669004a260406c817687431a0c11b87fb0fea35546db80310e3a1df409b93851b75032627384e5074203241d284cf1b66355402a8dcb2a9d133e0508da11cca36140d8928d1c290e9605095430b26133a064c4e509ce0e840508049098a0e9406491d102ee50d409f84cf9b3a017c26640c989ce028402480c9011e01340f284cd9b7236ca064c4e701420d9402480c90ca6090c06c813d1b66365402d8db8874b0124050824502f61a1c00b92df1b6d0e860508365046e1fd41a883890d0e2aec75c8db7074a13141d080d902f1032620e85e10106493c064813d015d12b6296863f25390e8e73580a1138a1fec3fc84130832087434186690d4e1a941e98e4d1d8a0e8c5de44839be2120c249c25101422f92241c0a109ca139c6fd8da11b3110e68cb8db8884711d45e742df8d120b7a1e0c7690d690e965ee8bd30f462ec21d0c043071250d40bd43538ffe3aba1a8c0490e650a0e141929a85bf02843fc87f506ca4f643dc4237846e0b7c251849d1af10b7e11b8d71096639ca128c0a10bc2173c27a8da109e508fe6d08784846f08dc03189fe846f126c050883883b708640ed40f981421074205823f048a1a1c17540a181f20b7c05082a104a235c473d84bb1ce503e607c82df1ce507368af864e81f3028407c868905be073473f82a11cf61de41d08137053a394c12887fb0fea131411b84db09ce1c941718da8846f19c4018848711d2237c294862f037a06dc73b92831bd9073605082a105be03e43448e7b0ef209443fd85e10ff2173c37684f3098a13945098d0323fa1e0a07cc1cd0dda03e41d082df01420a7415082731ca639ec2a8893922d208d60189352839b0f0407c83a101420a7413981cd0d0e08dc11a8e651d72154449c916906a2193c0d8853d1bf6487470a41cd878203e41d082df04e61fec3fa8e870ef2332c01882d7127236a48b491db09b6073473f40f985be02841508e7b04e60284150829d05be0e843458251043a0e9421187fb0ff21a3c1a986870cd2394c26280f886a7399404d8eb90d7a24e48b48d8703623a8c1a98e1488471de41e0c2df01420a8473d43a58ee618f401884e5090e23a446f81370a450e8616f82511ae10b7e12882df1af20284150825105be360433883a10d2209cc3bc89a505ae24e449b8d5522d24784aa583a50d0e36121d2c6910ff61fd484e954b000236146ea82e307810e8605082a104a20b7c6c091e91af10b7e05082a10742108c05082a107420a7472f8055006210e442991e100aa1254249869b0aca3acc16f83a4887302841508643026e3a421e0c4db0e490e8602a82731b710d4e2c3824885bf1fe43fb86ad079e1faa124c7f90fee1ab43f040a184a209cc4fb80a11ad212e471d82df127245a412442df8ce248c2124c0a113ee09446b484b9074209cc5538e4d06a214f449f92570062193c6f38049071205e40bd81491c0601440f2807f0262368a050c9f704a202841d082730d26092449b892f1afe35641a991e105be364492e8d5f1ae2018440f8a1e875712843274353a3ae35c216fc2df073e0f0491f8d5e85bf1fe43fb91571ae22b246c44249814209441d089f70d2609cc12486b70cde2a9c6c642498ef235e2050c9f701420924256805324cd0926050892f126e27dc34983a104e61fe43fa8a230492236425d82de86a319c425c881a849339cc25d8248839b0b8c39240a193ee028425d84ad1ce502861d087f90fea288c139805313ee35fc3499213073e120c17886bb127e495c01880a123fe378c0918e87124e20dc70d40a180a609cc1d089f70d7624fc92b953f127245a4940893d0ce2120c1798d7f0d26484c229821907ba1fb40188dd51036193c2a4854124d647fc0e68137065e0cac19080a112620d443c6879f0f421bec1a984cf1086061442284fc86a70d4c2788401120a10e40a3c88f03bd028613983a113ee1aec49f9257006247fc09b893922d249ac0298671103615042a4864f1baa54fc905848305e63c046bf8693242608641ee8649099a1fcc1a986ed0de2232c3d3834f075649740e1887b0142051c42143ab844a27dc241827307420bcc1ee869300a6484c229893f24ae00c48ff834f0b820c849b383ab0302063420e85e10816104c2e787f5043a30fc5278b35170e34fc11794a105d50d4e4408353184e070a3f9c4cd11c21fca35dc67104e61aea553c7f90fea288e1c594b8943f0e7c96649f793ee0e8415582511b02390c74881371cf600c45d949ff8bc254224fbc3a1055609448a0494b8aa63aaa321c25104e6450403f442389523a421d0c3a104a20ada1d0c42304a20e8436186a50d8a190c4a5495b995e)))) (q (q (ReplayFast.packedGroup 6 0xa16128800501fe0e8474883a31d3603e40038e950ce21a4411b80a10bc2175c1d3916912720b7c55d83891cb60a1471f841f004a3a5a16fc671074e45a449c84ef1d36173c3fa85dd1be2158c2a58c2b1a321bd435a40f9846e02846d0868705320a5c1408d791cb638fc02192ff06a203e474f82df1be1001e16480ff07423a4433882371d2a120c74b86d90eb2001c6d684ef0dfa0e9a003c0ff1d2a0e8474884831d2e1d6436c800507463a6c3388691046e028410e80470f060a6414b82811af2396c71f806725fe3a7c3c6841f127224dc8b4893123c2193c003897f092e355c9008df10aca383c6eb8367011d120e07f8e95000a0e8474886710d2208dc0508299052e0a043b68d791cb638fc97f86ab1d3e171c70786b524e6355a1d1c299052e35e48df8e5a874303fc00280a10d060e841b2824927b22a9c72d829504fa35e471f84bf10810e8607f823704a21a0c1d181cd1d2e02846d08dad1ff2375c3fd87f90bae177410e83a10d4e19a424189471f8a3a7c707859514650e8607f8e9b04a21a0c1d181cd1d2e1bb40028237083a104c2e787f70bba38fc18982f904fa396c46e8df10ac6152c6318c5b13ca20541d043a3a9e203fc74a868301421fec20e87f90816087435186690026371c17583a30907396c21cc47514110e8e07f80a10b9e1fd42ee88dd27f237c42b18e9b0a961ffc51640ff800a094405087fb0ff20874a7880ff0d061a8c32386690026371c0e6841d08160bac1d184e514510e8e4ff812d1c8e09fc6c2835382724eaa0e6c7fb0fea1df438e40ff814203fc27284e7039a3aa46d08db2839b53c407f84e7087103fea78800504a208dc05087f501fe0e940e68ea913fe04b43b98e431a46340c13e84c51cbe46fc1a941cd84a203fc1d294f1046e02844ff812d039a2d0447288e923c2237c09a90910a461dac72340ffa9e2028407f87891b4236cc1d181cd1b2910e62f085d70a0a073600280a1025a10e42418299039a35a2241c2810009073603181cc88730a046d143a38bc2175c27d40ff8eae53c411b80a10bc2175c1d1802501fe3aa4721867525720e9a07fc23701fd0e8e3ab8143006e53c411b80a10d0e03fc09a83a31bb604b472143a3800a094411b80a10b9e1fd43fb85dd04fe09f46c08e5f237e0d441d18eaf0ac637dc243854b11d2346c68c88df104a14a207fc69101fd050e02d81290285108e2f085d700490e963fd87f529090b7e1b18954839b04e43e740c980b64272012c12d0a09001612880a1000a13340648683000a19d4012803b02ae094411b80a1043a0734124853d27b2122455388e51cb647840db8d79008612fc1ec88711c1e355c74f42498ff21fd43dc41cd82ae1fec3fc85cf0fea17742b18e9b09fa152c5f28bef138e1bcc33486c117d5032600280250076055c12882370142173c3fa85dd01921a242b181cd0d22092474d854b17de2f84379894484934d4c8af8438839b3a4475784e50a962f82064c0050cea009401d8251046e02843fd87f90fea1fdc10e80c9039a3a442728be7138a270c5f4848717c61bbc33488e50eba1a2c4978eab107e47f43548e431d661f1c8eb41cd8192001412880a1039a13943b58be2839b1a440028025046e1fe43fa876d03990326a2b8005804a094411b80a10ff61fe43fa821d000a3a54343871d0eae03247488691039b251429e854b0f723a6a064c7fb0ff22f6c36089cd0cd1001600282df004a055c00293d9046e028406486b109822f4c2a3854b1d4903260128157000a4f64128823701420924249854b17a6271c26184c109060e92002c02504a208dc05080050192073412484930cf2152c5e989c709063aa41d28422890702843fd87f90fea08746d086871b6619a4360871c8493055c050840b0b9e02c427381ed17c2057c57441cd804a001406482370a42553c0e6849281931fe43fa86890f710016012815704a208dc2e785dd0ac603242eb85e10a0608742eb87f90bc21fec05082370d1209245538505025a028420987f7083200145f98c010f861f341e98bc0849316b42d589c117a22f5c334851517b21cf428140058d1208dc05087fb0fea120c6d0871d0e4a1d5c16482491b7e04d400242498ff21fdc99d82490fc2390c354894a89071fdc754933b0135032629e86910eea2512012c2510142032401284e717c90e863fd87f90fea087434186690d4a1b0438e809a804b0324050848306ca17742e780250aba09441d084cd89ca2f9221cc6910ed64c521d0c0a1074214f411b84391b4236cc3489197099910e675486910871124e0508eb91b4236f21d1c6710cf23aba1d0c53d01420d9446e83a309260e842118da10cf23ae2249c8dd0d0608dc05085d708261fdc20c85dd097e24b45ef83cd10e2165403183d517aa080c5dd8b570f9a3872211c23701420e846d08d8500aa00c440d813726e10e8e05087f509ca2f9c3ff83a28193120c21180c91d21108e241802504a214f42118e950d2202841b28e9b0cf2012411b876d0d7224e48b4881b074e133c6bc4025890608dc01284931af2015401884f31b5a0324748954f127e495c71440c991ba028406444f381420d9474d867904a208dc3fd841d0ff2104c3fa821d1b423a5427986830ffe273c33486a70d4638fc1898e9705f22eaa27ec7f50ffe2f72279c7f51d22) (q (ReplayFast.packedGroup 6 0x41d413f8efc8cb7139c7d5465389ce3e122e0c741041d13764cc820c899f14b426e88d488ef083c1d0c6b507410e8e87484a121b10e86504882d14a50b7e2ba8ef2841f11dc10787f705be0e8430493310dda1d721d0c3a3099d0b7e10783a307420b7c51d44f383161fb2267c4cf14750e8610783a10c52150451d863d099f13cc2678a4489e720bc52143a189e60e841078753041e0e8c40f8a3b0b2e17044d689b90bda184c31a45c18c5211dc28280f3125244fc4f589b908b25362279c99d041e1d4c4f5832f1485133e4178a4e8747083c40f83a30c721a3a1d1c61f08ee141400d83a3027618e405a829688f303748c9420f9486083c32d86610eaa0bc4329847708f218742fe84830a0a1bb418680bf22961fd438f82c90ef6001471f95551ce6025c34f8275007a19f458a4479947620a423c8123041e13cc41c833b13bd11e632d86610eaa11dc4ce81110a0a18742678a3a841f083c23c44fd8aea4182107c20f0c3a13f451d420f8cb619843aa84770a0a04443fa85c1229617fc31e8837041d2116002841d08160b9a41cc4770c16039427a483788ee18ac08f8504903f06a440d8a3a89e711dc279860911da50b427a481b941220d452147f3836e3fca377c5ed0ddd1fb621495488f8f0d54a02479fa7aa057c6e4476b8b421b64a83475d817e234a3acc44322d51a3e0e9868e83b30a340ec47338316415a38ec6cd01211bf60b095468ddf18d448b931c8db3224431a46bb88b2549a35bc15d03851ad623b921a8d2715640f6468f8fee4f72346c71123511a262218713101519de2218fc08a431824290466fa87e3ff42a64665aa0e062ca04464f81b638d2324c7131bb1190e30580db03d918fe22281ec8c7b1fd40e8860d2295175e4c98daa8747006c23b80210c5245e48f341a9941206a42eb861f0745175e266854994a6209c527452188ee4a2a266c5ff25110eae1568244835306a430e83ab0cc2194c00d8013004213342618d8f0c7617fc300871d01d2023c15682e90a4229144cf833b13b914865218831141111e62908a4508f22952266c653099a0eaa0d4c61d0352198432d84770a0a108c08887550b2604f426185491435171e2fb95268b83006c009920f0169164e2ff8e248a9328844188a008a830744300829688f3208c52743ab898206a4500861d0756180431d43ab835211dc30e8505134e0eac4c6820d03f2155c19589e0875710a4079861d035211e4104813b1366464c2278a130bee0eac442913f2a0e07c4a718a18875706a40f093d502ae0eaa290ca431046294a21cc61b0b190eae2908a14868b136c24541a983520d1424f84b5095e43fa1a2c43903520eac24d801b0026127c2578541055a474c33e8091054e43041398123027a04fc7ef8f9505ee0b3c1a288aa8a4311e498342278cee089a21cc1a90756127c25a84af21fe1504157847521b106a61d585410352148415784390a9116162ff85518c3618ea2a4c49d21cd151e168884c83530eac2a081a921860a9c2a441a98aa2424c2a08273075643f42589109055e436c2a3813f0352139c7cb434591720d122a8c54107560ab42a4d109096243f22a3c0130936006c04883aa8a830eac24d801b00260252291c2cf1f51148624e84a1223113f62678a05105a2922267c835099d124e31285e487570eac24944fb807a478a279c6610cb6194c33284f3146a28fc51e44f389e620a44128a4489e729244178a54899f20a450744cd8cb61b3a249c4931e4e127479944938966128c87e44838bfa4c4a211c61d1d09107e1678f74875712dc1d541a9827e04f47cb81a91fc10f0625c93b6875712bc24f8f24874f10ec1169319229d0e961aa843b21ad0e8e23b9214874311dc315810f0a090b7e23b8a290a2a18a490a8a42852f1fdc30f914a850f152c2454285876e4bc2141c64d0cae1c82128c16102ba2baa11bcbb502be2b9211ac67b059e1f4445541d9851243a20e6c673051a269207fd16b235217fc10840f98ed22192050c1d9042100962d8863a800f145c6904005800e01c407c8251000a08dc05080ff1cf613140128e7f1b4236a4273829917a1009600280ff1cf603e40038071098a094411b80a10bc2175c272823517a245a414389391c76009420f8e8281ff001c002803101f2094411b821d0d06073473f867509ca121c474894901fe0b2414182851d050a0e3ae92d881ff001407c81cd1cfe13940038031046e19d424388e5125e1a0c05087fb0ff208743748dc7002619a435286a701fe3a2c71d8e8705060e2c729400781f20944002821d000e1a0c0e68e7f09ca53c4142c7fb0ff21a8c5148668839b001434180f904a208dc05087fb0ff21fdc10e8da1074a07346d48e8309ce28a433486a50d82341c7454007800a35c407c80051cf6001c73f8043046e02841428da9052e38ec35f8dd300c6161214bd4f10142108a142c76b0ce224846da82851d0604b46e94007800a19c407c8251046e02846d083a5000e36a43ab82c9006e139c5a088e922d245d449c936b1ba60a140968e830d1a1ad2142ce3b2aa20a0416b40ff8d161a8c35286a71d063a2c71d86d90f1a086441f40f9800a39ca003c7fb0fea53a2002c2370142001407f83a11d221a4433883a31d3603e474a8007050a36b491b8297071237c41d5916912720f0214bc2971cb5) (ReplayFast.packedGroup 6 0x2a9c32a86670f761f741f98b1508c62f6450340ff81fe281a1c3c6cd268903fe4cd8019041603fc50e419f8c26472a07fc9db043e08744cd87dd154e0e1c00c838d0c1a07b409f82b50276081432186630caa46a439080ff13a500664cd8aa70fba004400c8023003e2f5450389db13562f7c1f7838d070e1ed44fe8a2b02be0ce418f8a4113d248945e880ef144e26dc0cf80c103123d3a5efca0707ba0fcc5ef89ab13e605745038221136e08442278be114620ce418f95270cca29044f485f70b2e289c397813b16752f5650389db149a20cc5ea8a389577074c55d4be18caa199c2a887be933726a44cd4aa7954e281c4d489db13362f7e5e889d297bb1824a344aa7940e26a43ee89db13362a9c5ea8a4d0bfe087c110821d10122034201843f07e60ce418f8a4113d21cbc189813d0efa0ad22a8c5ab0aa12f565ea882714a22ba44e94aa7947208446bd8aa697a3087c110846517a1291e41a882d148d2f664168a5097af29345eac83114812bae21e952a95771fdc2349152943b2a9c51c49f1906a29024d4ca1d140d268e4d189a913e1287619b89da93df2aec51c49d988ce264610f822113211f7650387dd19b627640468a1c93b3336ca378011003202444cd86cd13b11f764ed8cdb0022006424d8091027a087c11087dd140e27bc0fd831113a527be66d80110032126c048813d0442008c0cf872f13a70c7c4f447dd99b6004400c849b012204f409f87dd13a6281a31fc60d0c7d03fe10f8221062a0c443be840301fd274e10f83d7044208744fe83e3063e274c4f48189062211944db47dd99b6004400c849b012204f409f865d28de1954367821f044627bc1e88aeb0fba100c2308a0714a2209c52680ff13eb1df428349ef8cba199c3f185df140e08744db89fd07c606244e9d02b059e3d824c1c9d313b2260c19c899693a72624501833b13a527b64f789ed07ce27d25e9c5b125112eee5268bbb13e52f46086831091a312c44684bbda1160b3c7c74bbb8f4628aa5dac71b088653aa4d4c15d1351276619b834313b12ece3e6903697631f3454945518bf615424d1c15f02c2268a5d5cbab094612cc80b4bab9dca12747734b578b4e1e7a5a0c011003e039c47693e4967717fc9a58711213127be1f083e313dd2c560e887f5088a454a575c65d043e199c11183d107ae118c3f04ae98c3e4a1a572c82714992b0620183d09577281c553c83314992a4e1a7947e951f0f7ca5946eb8e022a3c8c885c90baa45ac20386ea951f100c207916b0b9a1baa546c98123692a2e3ec8a2294ab0f7ca1b4a5384ae46aa527d5051d8e3b740988f4a94932b045468a8f0de62a4a522ca451de641240db8ff0948b291477381b1201529160d681ab1e2d290e00a800b01d128fe3119232947b1c6c71044d39126221c9eb42c5858a134a51dc68122e528d63ec87d30cd128ce9c7800f23b903d630980f494274a745098a248d6b0af435a4a2d857a45f435ac31122a21ad41724a29857a033c08b92649447189440c4a21889e287ea0481f4943710fc4064a198c3e17fc40e8a05232119be2f981630cdd28560c593ba9427244444a47478e9a1d1c33442e185b60b842104a0f8d4a1e5c334499596f22652505c27f1e012826253851f23da4272502c6a922d61b844694039807237aa129c03904a513d607084f49403186c984428f8c260a3c31a45098c52135c3a385088027004c92749ff8026545a4fbc0131d1127ae00993bc93cb004c99c49e1802648324efc0131675277600994d2939f004c84249cd8026423a4e3c01328311d2e009874a8fd3004c3f449c580264f124e1c01327b5270600993d2937f004c6fa49b980264e9a4d9c013238d26b600993c6934f004c7fd49a580263f224cfc0132549044e0098112933b004c758498d802632e24c0c0131c5d25fe009912a92cb004c74e495580264dda1ffc01307fd252e0099128928f004c6e84945802637e20c9c013032524f600993028e07004c381493180264be2490c0132301245e00990b0920b004c813436780260d9a472c0132411238600991fc91b3004c8e448d380264702334c0130cd1009e00980269197129c98680c89173012445b43ab80860eaa448c13d03f24e62440c86f07aa09a2432c053151520e6048804103d9173e002841d0bc2102c2e787f509ea4e3241bc04123b9207e32687e08abb14bc2d5855c83bf057c0ef481b8026117c15e8355228e04640eb951d23be009c54494508ebb105420383928e3f004c0668f4284a32edc1f38bce846f094411b46b580261a1c9bb40c58026031405a468f801e490231ecd27105a33622e0c5c109de13947ce45c1a236139c7d443a1a27e541a009c013074228ea2a4c4651d810e861d0881a8a83118c8c8452181b20b92241c43327a911de23b908b052a3c1223bc28905163c72211c45d14490c0e4b2829785120a3413a90b8841f04ec28341a986060a12009c01308450086a7a8096802711dc51d80130a8200843fe85c0804311dc51d80130352008431b863c804311dc51d80130a821522009c20f002611dc51d84830a4217f437680bf052e00822a4c549141517062e08549141d17064138a088043152450440139412170400985488037102c20e800505c9004e23b8a3b035218dc31c820f0036004c01087f52066452c07780b48cc3))) (q (ReplayFast.packedGroup 6 0x35463fb91911b86100c48b85e51a471b8c8b54d1b8e6a1baa68cc4d12745341e0fc85069a07189c0e884d1147e179427a85371279336e22080d903d903863528ccb0da1034606880e1004d332e340867f168132fe29786070f6a05c42b14cb983021652644c7df0ac1318e306940c98b71cec5454101820e04040134c4b8c86084a125c24b075909c6138817f0c7d309e6bd91a90d0a1c044e2918e97af119c4df4b178bfe18ea57ccffd27a92aee22289be954f186440b4a9388922892546c463137d28d603c83e9038d28b60f294af02f520863148820904b50444128a27906620b46a74825a822209467e427b85b209ea089c113040520964128cfe943b0af4202835b05ce454402380269433181c3318562941b36c49c98a92940f117c9424a0587c20f8c64149ff993634ac3d18d4693e30114a3881768ad719fc36945678ad6159c82349ef809251224f4c46722b5279630e929e93bb411c82a85672095276e4ed815d02c22c5a4edcaf902be32224ecc6e12865093617b805904991ea63d48228939f0a7c55349cd8d0a1b8c11049cb851a08a2008c011145926de00889b6858b004416249c780222a323a3c0110e8d27160088a349387004450249bf8022286240dc01110351c7e008871e937300444ff49b3802227a24d6c01113c926ae0088e74934f00444ee49a58022273a4cdc0111419262600889cc930b00444e3474b80221d2a3f4c0110fd1260e00889c4930300444e1497f802226fa4b2c0111371252e00889b2928f00444d649458022269a49ec0111349044e0088112926300444c04921802225fa48bc01114392416008896491b300444a548d38022251a3eec0111289064e00881928e07004449e466980221c0a333c0111261198e00889208cbb004448b4655802224121b3c01106cd158600888d885f700444694221802219a2013c011004d087e1708242843b4b044064019827e0b92008ca0705f6006400882730cba195410f8221043a1b4418183f907ee1f7421f82791b264d0a17dc0191306276c0088331140d0a2617d827f05163efa07fc27d05123bea00fc601251100464e580ff00321fd400f8983088627c4a7586ed017e454c33184670022082c4c289888023272c07f80190886260c3318abb043a088417280b129d61bb44768a27043e004409f813b0ac20ad2331c7dd140d158632e86550d9e1fd405f9153089227c430f85930b5e14142658a07135617dca768885111644fc48085610ef613c200cc9ef13362f5c50389d90cc6197432a8667184e0064a418c498e82141a615c0330b6d28e621f87be8033082c00c49f1940e27c451c4bd797ae281a4cdc99b140d00962fd8024984f081c00c4bef8e8249325f5c46513292f8e1188dd897c340b493a881897bf1e1c370878897b308e44f04bd5856e010c15943c987920f0c2104bd3828a015c41e400980ae02740044bd186b649ba3e8c22705a21f42432c13710ca47ec5054bbb8baa174c8e78e4122f525662988958976b181458a4b41888a53ca58ac6810cfe2022572c38b1c550696007800b03492a9e0218f4687630ef41d8815494a72ffc5e7883117f507660ec8096945b117c15e831104c61fd42218a2d122e0754a264a2d88861fd422f82bd2a3a46b45164a51a01a06ac78c42e1800a0b8227ac60b09e9077e2f981de9173001445c428780760a1a1e0c4b107812936206944e948f019caa249eb825a27aa520c45f299528c60028dc4916f001445b4a0f8bf62f4a505c0531415088e1118a0e945f1df48ae4a018b5628022aec5fb0ab9032625380c8931b19f4a9c43ab881e26321c2c6830755079e1c281e702f128ae219945a9367037c4d94a1d8fea4982506c7f52991270632e89c09407106c74049f38d0636924f6c441296127ae35594f893d326fc4f549e78cfe524a4a0c1d112810dee002837a933f19744cf49878cfe261a13dc00504f5274622193a8935b118c4d6498d883a2632162c62523760b1451a49b78c4a28d440e49b586ba1e6a4d4c52f0b5a540a4d1c36505d1265e15e94969307110c4c14985930a0cac1968996932b1fd4a45499188ce1082290c4410a411986330827505163c1a1bbc3df069e0dda4c1c71329d519262218648803f26444d48443003e048c110821d13061c4c17691a9168126464d484431576048c00f82129307260c09189949307291c50688291405007e00f90331351007e503801f162a260c23387dc9307281c1a1832b13cd21661c683f2803f281c00f903310b2100c091899090b3007c81981230fea21648a98123041a11944e8401f82460046008801f1346260c5da80e89347088410e898308860b923eeca511056290235dc4290bee07822b0c9b5144a28ba011c43b0725006635d80190ac2008c3ee899a8047195400880230cce08740bb907a8ac3006435d856113da23344cd45618caa004401186670f7605d42b08bbb1345006635d899b119a0fcc35d899b119a004401189b70aa205dc50e801907ed26de32a86670aa21ee235dc9ab1336293435d899917ad1aee5eb8ae90bf2088410e8a31136e27a4a8386bb112627cc443897d01620c7c8a689da9347268c80a4a1d8446087494949fd8a5a19ba1d0c3a11109274e1f78a5293232644840499b95ca29423eec5fb0b56389207fc99b0032082c51c801901fe) (q (ReplayFast.packedGroup 6 0x17a458781c92296238c73583f3181639644428cad08b632ac6108eed190532b60e48cad184a32142298eed857610cc776514b8c7a17a4a6b8cff0c22537c31a502b821e081474d89a101e2177c66c85870b1217a48a5902b0c0a4c9c4c4502b960a0fcc73585df1342161ca6b902b1fad452e21f895d138524d6588810f126a3a7c644c95d0ced24d6588810f0c4e24d44e84c638c1a14bc33190850b2a32246315141a82e23aa605cd6b1b62302a815c7c301e6177c0c0858720561694873488d885e0d3c446513b887e1ecc405512b82be31f275ccb111d7244a6610911b8642315a86bc62f10493ae675c882d065631ca861c835105a35326e9c62f105e374c10a50b1865e0c8460f509da9f6316284cc9a50c7d091e1238049008e18fa721c03f1c853df631189071ef9263e159898f056d0d7615e835c862f52fc18b50939ffa1e22848c04300821d749c4426984d2188c95183bd0b29423ea898096a10b1feca0f4f478d523d1a160c2211baa0b0283dcccb0d9d3c667a880e51e3140b63fa91a90c1a41ea135c26b205a4cd2840c71528cd3f269ce85068b233f242c8507b843a375283ac6c90441417e37086a30efa1d5281cc685073540de217879e851304bc144502b965232dc64a8c6108a6283250ec36f2a750d76131835d018a10821aec35d04ca2872483c7f50c0a241a249c7f70925409e2f485e71a2d3ff633f94429ff710540aa88e49ff33f540938f888daf194436b4ff39faa04ac78b4fe1a8ee26ca7e4c5350fc53ea6116875d229d26d629a89b497a3377c0f28195832a2f424dac7d713693a1e15b8e8705613a0e74182951f513f0635193a29f7f01ac03182b69f57193481c48a383aa228a55fcabf05d11b665218a1684d349a4816826924ea4b1207ac6130db203d27d4c27d1e153e160f28a449e9f407479981ab20bd3d1e99087549e871a8c2834f1985ca3b141a84ec7a9762a640bd4ec585d61a1c1724ec3804e377c0574ec190662b4a74ecd1b138a088439d8a2296233b0474e8713235223aa0b1cc4518c2058c57a4431886210bc5884ec18c5e209475cce9d1332229275ac34f02ba523a759c5a9051d36462d28d909d6307ec9964e9d9d3a2ad4757c835159d20be4178eab906a20cc6a54ea98e9a2a2a74ece9d1d3e45e4752ccf91d470cbc62b482f99f220bc67e4e9f99fe20a467c4983930635ec8d48a8b0e12199a74ec8a5106620b441a862f042a352ca0b8d4c9d3703c44d087d30e8d3a5e31292869bfb172c6fe4e9592fe4a7a708c43b1c213a4635284c69d1b27145114ba786860cac19e8ba69d171cd44e249ad8c1226b2691c7e90589245e69189169d13110c2e58535101a38bc8b54e878d061b3a5f5c2bd17d53a1666c80bb161d393e7278ac695470754a054a5f8f7e1e442c5496d92da297c0ae8aa285830b0417549918fee0af44c84e839e2e09fc85b4d038c16340a740c741150539fe93185949cf71c248568b409307183422089830e9a2d046ea89c31aa939ae7358a051955386670c8b76800f14740034e77868639d61958c6e9cd72814735419d833a06540134e6d8e82463c54587d311b226cc3c0c6c90f0139ae1f38c769cd30f8c6624e65990633f43d18ce49cbf147428b8cd69c9f2b4c3d18aa49c9b0d541ed46478fbe1f5c3234e4b87824baa723c45b2a29044e23281129c6f0af471b4e43808218fa720c17b004e033c31f42ed85820bb271fc5350f3538ee06f822f05d138de220936c9bbf033c6ef4e2f8e321efa714c71322a138962d28d329c430d6c4ca4e1d9a4a344423d8d309c370af41724e198f462d4a709cac30a2a2b3a705c6a505f5381e00b800b02f5380e39e87869bf700740a591769bf329d469b4df78f661eb43818df592fe37c636087869b773e942a58f569b4733b46da8dbb1b4640cc5658337186d37b635287869bd71eb4333897f2852141c92a80630a0618fc26c89a49bcf16c4261495192a209944ce4dbb9b7634e26e2c9c3063536ee6768dc5105636ea6f2c3ef0fc937464158d409b8b37145654da39b4634da4c0c4d123b226026d1cdd1042a36d45658ced105a36ec30686771b45378e1ad83da9bbf037c0134ddb86b6009a628d17918a1375e0b081c28f2b1e540a8853a9bab1c6438482209ba7505c1094dd195962de46e88d959b2a20d44168d3c9ba3084c10a94171b69373e22f91ea9b8b3714628834318cd3716195832f19d536fe2f287990a75192e423864a9b7b119c8aa4db59b6a34fa13bc09904ed36ee8bc8d40992f0f9c64b4db98ff246b26dacdb519da45e46db483d907a22626dacdb519d936de4138d409b6b31a41958aca9b6720c44138d3c9b5b20c469c4da3986e0c846344c9382ba057c6494d9d8e8a27926ccc4550312280e0af9528883b11847fb8a03130a178420e93c09407261450184d927813656678882919d5364e958931c9b2306241474d8d831232f250ec8d914390ea6449889510e623241d44d89888626fa6c3d49923953616232917e9b031a2438993c30f5a25fc4d986c10efd28f615e8a3c9aff270c2c549b78c4a100c2049191264226da6bec6250a5e18143fa880922d61ec42018409136e4c7c8c84d718f861b7a6b4c6c70f11357e302856110111bae3a0918f15161bac54182fa9ab31c0c3c24d57a96e45526aac5351f8d) (ReplayFast.packedGroup 6 0x35940f681690e92198c472912c8e93042c04181408b5316a466c41f783ee1d248a0d1791d3d445639c8d5e9baf0f846eb46f78dee33ea3a4c749264a07da858c04905691d263a488a48e7f1cfca0e4e7f988220b4610474983ee18bc9ad8e7f0c4a119c74b93b9103a255c3a4874f0c6537c639f8df09cff39fc74f426784ce0c52813c2bd0a413f1e1f18b5e8b67095c2d9872e9e3318348d482831719376e08181091bb50d76002835c9ddb03644eb4ec39ad630ea74fc62f1d3e4adc41a8d4c9d6b2e244168b6a9d6745345894c339ad630949eb8c329d3b0444a03425184a23a461f492348b4b184c2d2401182220042744c0110276275a73fc1f71c53044499f4e279ad6143ca96484b909623ba709c97f0f0937de219879e8b4b169437e4d918a1e3aca6bfc0bd01762bc26bec0a9226639426a9d16b1bee203266bc6ab227114160a0806f0cb908f63db81730479066e0cd819512c9116ea85814083ef07dc22d85051c8d32e62208f18991323947614c638a5e3a22003c0071c25087e343821e807319f401c472b80be1caa0fbc4db03ed2ec619590b08f031c3c3c04a21885e3ad24e5c43b2229256633989ca90371fe44ac445788ae206a4abc82f12ad0f0e1e1918a8863109421849d7888638a21a9c06306a5274e15e872e9383117c4e942878cf20a1a129c67104a5234633888d08e571a7c395499b8b42389a4c1c9451381252e171894a903706345d847d98876206a3b5c6170ed50d2e3b6834a8c6711144cd46318fea074ca5284d90c46066c582811b18c516b606c863e8a0b07dc31785ad0a0a18f22d6c1f708b616a641a8d2083ef16a428a850f08b618bc416883303ee344c6888d0f0a0b266464441f78a0a116c2d486330c62145428b86230c5e16b40fb8d7d104907de2d4845b0a2e145431886330a0a16b473f882d0c5e32245c48c731b22188c69981f7166e111466b8d7b2352328c85692ef0e060f9c0b0899b0f2232e451041f7a7ae221489f81f701e635fa2d6c82d0c4620bc7578b811a9a233466183e30312354c5108893110e260c29785ad0c0a262491e93270fb21f4c3a38d509307055c69693d702c22ccc64e8d7b235218fc4c187ad0506273409d95188a0b116c2d485150a2e18bc28289b7105a14144cc89d718e6043c6bfc95d1afd14164168eaf0a0a353273fc44d089e2d3a282c9a10c46043c28285df09b2161c0c980890985397e68d843f171a199c2e5880b0e161c0c4e28fc69c8f20cc692445b99b216a422d850f199d116e22d862f104a188c22d8d7d105d37ae4d2813b03d932b622e8cac999b20bc31789b79332209249ac15d2a5122363118e7e88b724d431e85a90a1e333c2d48633199a24d444689b71bd646a4380860d1af607443858cd71efa176c31192ed18ae2dac22d8cad10f6391c4d485ad0ac248f439e87df1d22554c2834e478c1a19dc6108c8318ae46a43858d7b19ca1efc0b0878f0b2a060418e81c1179e01c4712c6cd098937ae49a8cfe99af46a4380870b0c1a19dc6bd86231bd53336446935a995b188c89f897303ee07d407981810a0e498c39493870b29223649a863d0b5224d428b89d7021e2c141028935136e189c0e9895d0a0e498c33b93210e7a2e3467f87f11c8e315c6558b0f190630847ae81c911192e3621f8667101926de74f8935936e32b42d4893519f126de4cc85a908d2397c4d0893519ae2acc2878ccd021e3fdc74d895d0b0e2c5426049358a2a33622d4c5a9136e20cc63889b7105a16a463989b7106a16a449a862f191231ba4dbcc570b5324d43178b8d136e20944db8833170e2334312844d106620bc6928cc50bd2062414785a91a2235f63a0918f226627143639344936f20d441689b7171220d4416863d1a9a35f46c8c6051aff19dc7764d7d8bd220b4309844d1a6638941478635030224a4495913f110e07dc9eb80f3166e32fe306844522a526de65f844d1afe14bc3028d7d11c6364468d870b136e3a7432c89a69b23184c46686251a42330c64e85e90312361c14787c30b2e162a6bfc62f197e233422690271912330c6c88d2c997f18bc6448b80971b32fc5c689350c5e2dac412882f08b223348a081d11956062414785a929ae333c297860709261d048c789a9210a136454585070fa60884a62810b27c2286265fc935229632fc67f84590c7a3a7c311935b0c1a11146bd91a90e02457c2cb85a929ae333c29785611afe37c28afc4450c1a17a4309828f0c6a0604494913f14ae03cc8a9515d8e7a15828a9c6230a0e498c4e18594a29b35ac6124cbf99b2452c22c85e922a607443068d7b23521a1465f85e9119a11643098cab190606246c38f7d051e1f0c2cb92f2997f233465f94d72299454e466861322a6535c6558b0f11c6472c6c98c82a2a717a44668459229b0a3c0c48caaa29724d45b55141926a4d6a815c7b30f5a25fc2834cad8c5e32263a08d1b0c4a288ca5e8a8b0806266c10849358c5e24d44128999105d28360878c48926b24d45068c89105a31ca644c935141a18bc656882d021e3224776c31f18813226416883519123532506c9351332283475cc83518dd28368a0810f0bbe06045828205133224d422688351d3626845998cc30f8617b46238a0d2786327249acc57126a45043178cad9d72278a49ac935021e0814582902b0c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2afe9e7942495430af412c830b28ea1972408c4430e321a044084a7da23212dc79a498988861c645f1492b857a117c7104415957e105481c492983a211044c848ff93a638dc4a248298ed6051c41086b7800e1ada3b5c0070b524d6c4cc81468e9305cc02546b79c8e3362337c18b0bd118d64d08b550fcd17a66c88db08b8b06340c58b588b5b346c5c685098c9a14222bcd4f7285e068228bc7d512621c0c89d45158a1a2bec0b08b1a8a1b05740af8c8c8a131cec4e344cfa562120a1a4c00703ee335218ec4cf1109051e31e80078c5e051c18e90c30692001ca0b8956800f0d240fb8147063a430c41a8d390b4220d42f4862f12ae2e048d48d7b0ed61a140039141128e31bc66183e30cca0c7c0ab85ad18750d260a3831d218620d42f4935b06921434284450f831a4522286c5a10c1e26843e188350c5e255c59988e31a5a14b49eb8885110e245449585790c6a06048bb80068a1316843078b33193a4c743778889000e21fc0879379051d0d260fb8147063a20d469c431d86921424410831d0a130d2428791a90dda183433b8509028e20b40fb862f1a8239fc2d085c50a1a145c28a450d8c1e20b42f48635125623fc18f84f118e6132c3158745023e14322e2c0bd0a2b08144f1450f8a120d240a3882d0bd207dc3178b371a82183c2d085150a1e344c2e28e7f018235ac444887f0cde328c4718d330b6a057c18d8df31b5e0114a88466f851e0c7c0c0855718e5171633b86891b0218143ce8ca313fa34ca28ac6350dde24ac651888711c64f5c6994509869214546bd879d088a18340a3882d0bd207dc6a08b890a12541c28788931a26243c3378d332936354c651451583ee0d240a385150a1e20b42f48b371a822e24689844f2a0e549c4498ca3110e238c6c08c328a2b07dc0a3882d0bd214266a0876b17110d26284899903ee051c4198509069214542e28833187e45e418f8c708b8b20cc69f8b870a2e143c22788331a223b048c787490f86285469845158bd234fc3b58b868a13289c0a34349828e289c18ec99926b50a3e1f386b6828f051c147831d18a2505c74f431d828e07dc62885c5063a20a428a8509161e14542f48c1b0c1e168431a89291256221c6058d6b0692238c60c45098bd2334497b952d1d650c762e28c51051e051c2f481f7161a33ac60f860f0b4235ac4428887122a24ac31a85171566043c74f80f1134245e428485df0f86427c62a81812292338c4c4927f0e420c74747868724562f322e2cc51051e051c0fb8deb0a2a2c3c2f48e9f13a218145508ced0c1e18d4494892b110e0d24672452ba3a20e6a267c91522910e06563832f18c10c6e2678884851f2dac0a38d9526b631448d48d7b0d0a1bb4222860d03a21fdc2f481f70c2637b439086e50dc61b84295851519da16840c58635051e24a4495844908b244fc48a88ff22c210840f987c301e615e42e284f1016218fc1c083c50636315a295c7f719d616840c5862923ea20642f284490f8614ac53e4ded9b2a4d6c62885e903ee37ac28a91a90e1235ec342844503a25054676818b051e112422c845518ae32ac15e89c70e9e40b26f5c14719f131460a3882e9837306c1918c509baf238c6184d95828e3a7a6c8c15d060d33462d08d9492f303c439d873513421c4c34491731abe1e3c9d887be828f051c4cc8978992708b49c04b5581e21cd466489a108d2074c3fb878f0f2e1a2421082c71ca239f24bcc62f0426051c9ad8979087a1d042838a83020a042c6f541ed934a07b24bcc1f7028e2d548b3860f190632ac4bc8b6a96ab2d9463f861322ce329c4bcd25b1b0d244e0c6818b16a918460c687cd2291133e0e484ce83874df46eb4147828e07dc86b81c312264bdc73f941523521bb46bd860d03a217a43178611040a278c28b80bd0c6a24ac19988ff180213c4265862b23b21c0c84e825b2845184673f8ced282a46a43768d7b0c1a07443fa85e90c5e184410289e30a2e02f431a89291256231447f84f1099618ac2f291d912f2238c4cdc53b003a005ca7b909892f3320c22b8cab22a6446a489ccff03ee435c0e18d7b0f3a111430685e91d6a33b40c5845d084636444498ccf121e19bc6a98c928cdf46a4380870b0cde35ea0e1ccff26b607dc0a390d70bd21fc43088ced0b423d74587862b110a222444381c9118a21fc49586350a1e145c6678ab5021e070c47184cf19c9070e641815d08ae32ac23082030302070c0e083dd1d2201c45e786cd028252b43c4466f8f5637d42b044df8f46526a0a3c1f719da435c33b860514ea1a243ce87132352051c5898ce90a5a057c337899b190a143c6c08cd0828f183c2f487f1161e33940e4815f095a266c94e84df028e244a482c89712f2506a1d6c3e307592086222860d0e82355c8b5918f0f1e37b4381478388c6241441087410f061f6c3ea8ffd136545f6a109524a2f70cec6104e7d9cfa177a649cc831647526c67240df801a002c06f909894d306340c58a6895fb324c57e8161164545de08785dea2e71a2468d89a101e21aa43334349839214b49ea834903bd457e06c83ef045a453c3ae82bf134a020412e90a695eb2bb44e08af48e93181c06c84410e91454e6108333293e2f3a800c8a302f510766b28607083a07e408d8115127a198c800434987fa0d228a6c3dd2929452ea708caa8e93) (q (ReplayFast.packedGroup 6 0x436202934c820f12bc25a8a7c82033cfc79940df8112020c01340a98152110c3fa819701be074c08082bd0a9204342328beb1d261ad4188811901aa1974355825900da37540898abf0b9253f2080c2610152037c102819708861fd498788e308d21c4c4bc86890cee4f3c2e585c90a56041c1fb826b02ee0d64101840f05d6032c0c981550cba040409f806e8407074c4ca8203057e064a1acc3591981080e0aa8101040505de1b291d105ce0ba42078520820f14ac9fa82bf02ee041a295c0d51c91041e15f84610b92172c4c28ffb020e080a0bbc46106ca0ba406a898502ed11a613085ac86b31f948c385b506ee43da0bbc355071a05dc7bf85d907a109860548197045a037c0e98443278609843898689255a4a9c52c87ad240617441104261832e02a406f93ed11c64f0c11682050886098423489d101e238844a38e9b100a1d1c0d283590a551746361813f2a9a1e1a290c13b0405037e054819701be0af410880d90c1a35ec8a789ec81bf084406f80a90c1a19dc2d6450f88521e7a130d3c3045a110c8b5880b132629642e485d10f5a480c8c8881d02cf1aa411040df8152065c2878211045a036431f80df235235ec0b385210e12216433388e50102098485345d9802e21ba2d6c5d9174a31ac1928bf68a1f143c2d682108bb3314c6798329179516b60cb80a927da1c4c06c863f22be268c6bd450f8a1e084218bc5d10bb236446e141ef801605d20cbc0a9032e07bc776821113ae19240238e89057a110c0e98549021a11945f5873906220c5c550898911c107be0cb93ed21f602a20cbccf51936065c05481ef25421a2433b879d0c0a295459841ef83de4f7c054821113a2043c4ae4377a15e37e20f7c20516fe02a40cb81ef27be46a46bd87090ac23aa4314874d06ee206430b87c31b0e330228bc7190f622d021bbcc65065a34d20f7d1a90152065c10280d90c7e381c8c48e7b0c1a0fcc1f3844327be35ec97782fb015208141bb8b5b0b6a27740f743778e32271431185950bb614d43a393a283df2d6c2da8df92095065e1bb81ef01521c4c2218b7f08c2043c71081970322197417482eb0282010c47241ef86ee07bc95080a886ef0ddc67a450f8152110c4d643779a8a0cb4636431b81ba1c6c30492e0815333541bb843f244a02a218ac15f0be6284a054c0a9187106fe30a8610815333d418a837719aa109c4718517015241dc695820516623454198815f110a222418f8bf9122a21fc636810d08ca0c6c9f781812a9206fc2cb933d00e2132218dccc11c6634dc30a850e8153145c18a8377087e33543fa820527ea347c5988d6b01820c6c582810d1ca202a4380878486372224488888506ee238c695815f0bee07243f8843f19aa34dc2da86150a5a167494e831b11aa1e74265880b0c5646540528f9c8a2f0ddc18a8cd50a2e352421f80f10b5a1cec31a451786ee335428b8d48862b33d41bb8c5b062a356466088e30e7d356618f8c6d22f2352218ac31f0c1a0ddc66a8c6d02220c5262dc211063e0ddc66a8d7b0f5a31b40888c5a99931c4468d92251abe100c39d91610d4a1dfa62fc60510121e143d887ab11a52b062028ac09887188c551871e964b4ac4a15473f96623454442913f26662dfa22bc6c31c050dde61c8c9b19ea310c1bb8d810e7e33520e1c457031a16740e1473f87e62c94660844b18be0434598833119921fc41ba8d1f17f21c4439f8e469993317c6648d4898bf0c7c6364b2587ce05e45928de91982112c1a78b31145634aa621c3770421230621688c1243e21ca1bbcc3906ee39f467a4377993633546c083f3040a310c1bb8d7b23521ec43d5870104421b0ca53437798be35ec3ce8d4919ea2dfc6958cc102c24ccca1d837698bf11146ac4c4398be320418f8c4298bf33546c083f318be35ec8d487b10f561c0411086c31b2a51641b5878698bf33541238d8120ee0fcc6bd91a925de4fec366877d267a16ec84390f5059e3e2c0f2813b201a3f5c0b082fd18bd360667a8c391b0239f2498cd1b0a1224c273ec33117f1397e22e913f12e6295ca1580f303024b3c95485b29c8f44543c24d819b023a7466a4e21821e3fda6c0cd8119e9387e26893309aab0a0c9ab4d15890635ac68a4d23802e002c99749ad8c1a37b22dfc87b0b7e52724aac43f138645ac4aa91aa858b0b1438387171a4627143d68d54858b1824a7e8e1f135a1ecc3a782c49be7189430487f509a237cc5518df582161c7c8c14df38c4a48ca6f6c80d22d61a144a34deb81b6460a182c421060a0f6a1bac1c9084e05741ba4daf8b3a5522256c161095936561f98247057136464e1881c8b67117c2d94247888a18348d882469b0331b418f8c3894ab330452a8d2a9ab335ec9778d1b0cda4a1c2e482fa98b753443a28d589263346c6af85610e1624c438145ad98b6397a28bcd1b0b5a48e43ed85169ab7042c01343758bee0304a878889118621441ef834f28aa0dd25d2c33f065a2e926a9c2bf2259248e26b892299ab533c9f6493192624b52668c3ef072932b6351907a8ad72f0c2b54c8d8cba0ba2482c9051c1131463878788986724c46ad4c1b8c3232b2605c7ad0e052ece1a78bb2862b10fc406916b0f661eb446987030f0e1a9c18a4b598bfe2e325aac7cd151d2c6e4bf878693b320348b5868513b21c8257dc5af0985) (ReplayFast.packedGroup 6 0x3a5c07a40db98fe03368bc80f4814b18bc066860322f2036c1898835161e029430785a119061dec37743138626033431ec00711da311a2cfc53326411666202950c862720bc066c0cd0e761664189871111d62f72189c5990e760c4c3b580db105a2cdc302863d118e1eac33b8e7f0c1e1ec42cf877f1a25231e33b8e7f105a23da3d8c6050cee39fc41688c71a2623dc3d5877f8efe1c0c18f8df118e51dfe3d887ab12fe18148b5877f080e1b047d8856091ef2034201840725320c7c63945998ed6036c189882d166e328c39d85651a66166448b476b8e760c4c06d860f0b422c3c495876b0c0a1c4440488f7199e44dc2b086c10f1124ae64180db161e1cec67285a1122f27f43ce8bdd0ed524561d4912a91ef181433b8e7f118e18f4388880911d71eac3d88e12918f17b47134821918e33fa39dc31321ad0ea60ae81611611063e704818f039610941ef834f07510d961b28c828bd719a43c243138626036c9ae431381b60bd4317876b0626084217ac9990bcd036e2f5862f0c060bd405285eb01b635ec222860d0aca18bca0b8ded0c5a001c0d18e6b07e616840c586432366412a2f5c0db0d1a051c41080da84c31cec3c340db905e18bc41282f51052036c10285ad014a03741308833085b0c7c61f42618bce11645128893121e062c2b28c8318420aec21685eb239e1754475846304c22072475cc830bce072c0d18cab1cd60fcc1a78e048bd7320c73285eb16450bd68bc82f489bf243c26f42f58c5e0bd441246b58d6a2cda470cc1b110923560658d5a85d70bac58748c78aca452a40bcc0921391a262ea88168213042434448c18be64f32189d2fb06250dde53a8376820f165c08345f181ba47c226fc5f109bd066e230819a8c073a7c9f644d58c0613523ccc44f0f31142e06a850a8217042c51f45098cae1422229c1d5125502961b180a481eb0d8c07a436182a60d82065c0cb1aa50ea622983a890df28b40bc481b8c46165240bc5cd122d203e0ea8dfa9017354440c47a98cf61ea210ec7f904392016a7380968a47148c1698ac48a47148c85547f399ca11ec66747bb8d0a1eea37bc6f90ded1f6e3a0873e8f33117422c8c588e9f447c2778f9e8dd7455420186ea8e7f1c443c2473981822a1a05cd1a301711c6e16890ea8dcb0cc457146b7863e0c9457046b58f9a2c0a26ac1d50a66043a1acc11106b10e3e30691a90e022e321acc7532601099e19e8266862f43642ba90f085df539436942c3871e0bba133c331152103360668363014a099c414800684cf18bc47688251b7a255a066c0cd1052033497d8363014a18bc6de88248207221ca7f40cd819a1adc0668363014a10fc0a3810306aa119c18b92af1e321daa081c0cd028e07dc1b180a50ed63c64898917c819b18bc4ab8363014a10fc40786090e0e2e3408180cd0586036c74f90990e9e042413342c386b24d6a081c62f06b2084a066c2c30206135406680ae8d13020412c806e8c9312a48844635866e2e62308c28d17311766a728fb68ba3010c47b408f80ce023a2c8c6c50d9608820fec1d303f916362c8858c8b53492412a450b857a10ec9b443918c0637d213cc7f31de9043e3fb86290a15029605280f50ba2043c1c8862f042209e441492fb0b4218bc2d481570cca20cc317882502ee39a21c8c3910bb220a21c8c27908b220a497d8ce5142a1f0c1c845a9887a312a1c8c62f231e209213cc6111051029641780a511da001a052c10f014a4d6c35b862f0232084a052ce9f021e18bc108843f01ea174408781d10c1a18b46bd91a90f661eb41c8846304f20294372863f138e0e344aa43918aca238c6bd88a5087e068c22c8391000f001c2d443918c86036c0ab83910aca18bc2da8a750c1e062c50f8f67206211d41678c208c5b2e0441a8b6a81eb03d4003862d01ea3472316c0f503ed18ae3a0918f1d521e143e988d881eb18ac07a862d10664bec69f462d99da18ae07a92fb0c5e209431289328c234bec2f3cb6b10662e1a2ecc62f0bb2084207ac5d1021e03d469c851d906a33b207ac0f503ee18bc4ab8df31d3d03d607a8b11187614741908eae8a3b2c4461d8321156503d6317895711c63a7c41a8b6b01ea37cc0fb40f599ca179c55a851d29ae03d2305c899045517462e88c448bb3193c10945d18ba23ae462b45d190524bec2d6cc57106631c21b0c79906c1043e1ac810f190511a615b8bd523b90eae1598bd5298d0d661d58469040a18bc3b5899906b2255a18ec31d27a911a61d589991ba511963e68aa887570eac86b434d88d24a7a087c465021e20cc1a680071921043e2d68465021e20d464e8313934218245ee8cc90e221e3c3df8b150f11043e2d68465062620d44198c9f0c5a043ca0945ad88ca20b465144698e7a134440d866927d5119623484648a930cb41928bfa88d311a421f91c3069914864188b3288d326647554465944e0eae74f843f244a0d321b2c83319410d6621f91c2869b1daca0b814686273334475941705eb3a7c346814685d720cc59a42bf839606241d481f105ee0bd446340dd81ba1c5427b426b8c321fc422c82bb085a35ac442913f12e60fd4a158a57069a06041ea87c305fa205a130c7db0faa19a427b420387560c4a0cbc34f0fe24ccc460889282ef118c8aa89568233182c6f54101820e0402089c0a91049))) (q (ReplayFast.packedGroup 6 0x28b65628ab115360c945164c919332147220ac43b05d2105417243a587de0e92640c75716f131b63bf820b161d2d8e669845916c631f42e38cde95df34fc2a88d3095cf2b9c4158aee98d7062c6764c65905630025c5c82b1715316e4188d2498b32f3c4188bfe98a70fac67c4c4b8c2e062ca944c43a0923c5c0d990e697c315045f04c398fee182260ec18b2766289260dc82b166d2d765ae8d0e97ef2fdc5e7472b8e56226259cc82b1671159e2b390e4982717fc4084b978d1e0f621e0c3c1172d2c2e0c58b0a981f16dc04a92c3226a498c7a3888c98134e7c97a4c0587d60f946554bf9a1d6139c7c74b738b8a06245b94bf787d60f8c5e04beb87ee0e4a5eed0f109ce3e4a5e5cb0f015233b222ccc4f08b22d8a5dec5a517052e965c08831170d2e5e72584b3093a3ca2176c4430e120bb21b2c3650441134e2699506970b048c593cacf16f22b3c3e4c20b16651206a838895109e21fc0c586170a5a16748a485770cca07043e4847b09020fac9034a2b993a058459343df87be0d3c515452f8a5e14dc0bd495188be254250dc5ff14352dfe32e8ffc930b2614a35802696f3001c4ab4b6da29620846784b67906234425aec82b1a252cf62ce8b3c833f05740cf914296b7186422e8b57a76607d259ec3e702c219924b5c79d12d52cc62fe9346965f418487481ad203d09e613c8ff5209e06dc77b427984f240440d58f1c84f306c40d68eea83772cbc13c81bd03763b82597ceef209606e47f74a5d831606345ae441ba71637ba062c0b5018a106c20480bf0dda2972595c419000a0e4a566c16d0b41135626a839117dd05de3bf8acd07ce174c0b685a1000e05dc0894b23967a494a590c4b30946430258fc40f22a92c4689284e71f592b8e8f2850695c310149d04a1189662842501c07b08662d5a054c6170316280a003c007015127fe00389fe9413001c50448cb800e232a508c00714212b7e0038b5a959b001c83b4ac5800e39e24e4c00713912a6e0038a9a957f001c6a34ab1800e2ac2294c0070a51149e00385269077001c41d4ab3800e32a2550c00719812a1e0038ce094ff001c69b4a7d800e2d9a537c00714dd29d60038c0e94ab001c6404a41800e304a51fc007187128d60038b30945b001c53f451f800e147a513c0071a8927b60038cf684e3141c03182708b1b163439e8ed493af2b7ca838b2e938f255c93e8608935b019426249a3990632844188c9c922f044410640a3814651ec49989a3122d14362868b21160e209c58f49a393a6110415e811f148208324c9c59d0f3d262680f84a1202d25e659a8955904e2cda189c179032a16da051c9d3014625540e8844112f224ac5f1831292f35204304495593a604ec4aa495da2f21822290c521166925564e9811f0419251e051813928d924ce3a2947a92571bb438780bf0625245e15e948722a123de3c4873d0da523ae05780de918f225c30c93fc916719fc94b48a596da208c5b4483599de208c67547fb8ff21fec1104833831636ba417d03d04fe3bba416c329064a2aca414c46704011f6e34192ba8f63100c4594649977a0b441698f6e8227001c08946038c0645ec67c4107800e2e5a080c101020e12e43248a7c8eff001c67a476b800e301239dc007183a4c6c5584707800e3432377cff3025e04dc76c46eb888223946ef82e48c87001c5fc463d9c322e1a317c00718d918b60038b7e8c2718342f3c0070bcd183e3a2811d0a0d1826304860f1062209c6a6460f99f2208c67f46099a96353c4158cfc8c070d0c19b8c3a8bdb18742f245e78cee2de22e9c007193505b6003816c8b5b209c69945a59062209c5c2446588ca2b522d0c0071599157e37a86f3182d14760038b78885b021415a44178176349a1b2c56125a90d7626892ca869311040e8834886270af422f8db911a60c4a1a4ca290e8a0c4e15e845f1b72456c132835d11b20b9a17ac16102ba2caa175c6231301051e3a984671d6d001e00381471d3d0b2e35383d6858b1d1468c4147800e051c31794611049081635a8b2c83ef540450b419f911221fc51a41198b92174c4f7855e81eb01940d04007823218bc4ab80f5282e001c10a4119933203d600388a481b71fc43f78d4e819b13fc2f240a5827a000a003c0a50c5e001c301882501b620b46a080cd01b620b400380a503ee350206dc0070c5e180c41280a519da0d94066c6090fea518c268810b1885001e052862f01b6255c06688351a72001c08c80f51939046606680db106a18bc4ab800711da30ec21380a51a722334661844b0c4a0d8c1a783df02322ccc0e485ed07e618f498e943d08ce214416882cb103a10041758e628233036c0668835014a34e44668cc307be0d3c3178957000e23b461d8427040a11146bd862d0c861e743099491239503d616280f4819b046405280cd1905046605280db033e233408c82f50c5a184c6558b0f1b26472a17ac62f01b6255c00380a5033e268470f82eb8e2e1c1c4e241198232001e06d8006833f147467540db81b61f6c41440db81b620cc0528d3f1d2e16b40cf80dd0859067e06d8833014a07dc69f40db814a067c18986eb01b5067e052819f0fb60d220cfc0a519da2334655841705d64c74442913f033e0bd220bc365014a33b44668cab0fee074410285e70b4a105c6724365814a0d22189c36519da) (q (ReplayFast.packedGroup 6 0x1dc3e58873117e027c36e864a8e3b091c3d18e65065631c419b833d187e24cc5ff46139a6227fc732844d904e34cc574832b18c10bf62d68d30848f32844ff824704163994552844d13a9091e57f89a302f2184c31e8ca1100232549ea8885227e057c4ff861d134639944ea824722f2459c3a08c4518ee0fcc735901303120bf40f8461393321eca226d17906563112123c451089a328c9438c44838732746a587a31a5905b63ef8abf000e05b45378215000e505c4f1416d957e001c3ef8a27042a184c0b68193866e28fa0b6c16d1af646a453e876b0e021cec0038107048e24740c9834f07c2505c4f68007038625dc54387290ac23b5c1f9825b0e39247652a833714e924560038214920f02b4210473b95660cdc5204107820e1cea38ec2b10566390c38e47e9a2c628823efc7df2349080e23387e9040523e615786d490d335347bd8cc2903f0ae485982b08daf1b5c5ff45c596e61714658481b8ca2207a407c7fb13391f7e0038abe8ec717fc00346d797da1e8c5db46279c7e51dc0d045ed8bfa13442f6450d8a1a189ca978be68c4f1bd43798b928a1b34845cc86f917f9064e0c98da2878b1fd461c4115822a141a1dac67d04510e065678381156904560ff8193040e08241e28115080e10144f281d30aca141c0fc8ed501e216bc1da850d0c4e1b5c21f899502f203b405c8f651f2a3d5c4ed807b1d9e06b47c4839d09423e7a313c62704a7094c16d4627880e101421f899502f203b43138f57075324541d48af68c4f35fc3b189668a1b2ad420384050dae10fc4ca817912da03b405c8f56876b141c0fc811503a6064c76a85af01e2047c10483c513ca15942868627157a0ed455a46d7876a0b6a313c407080a265455e825315220c7c54e450d8a0e07e408a81d303263b542d7811f078a101c20289e50a1a265431385130dad1d8e60b8c7b19a62c1c3b18a028daf094c19b8c2e8c4f31741958cce8a1b064c28381f91daa16bc07882db0a0e07e408a86270a06176c40d819313ca0f14103913301e23b542d7850d0fbe1f5c110872b0f0e19fc3c2450d8dae143421d87250f0a1822286c17907e639ac28682da8d1305740b08b28878b064c31385ab1a0e3f0a0cfcc9d02ba28aa08acd07022a064c4f2862703a638847fb820701e2140c76a85db1036067c35286890aa216bc2b282db04a60ed61da85ad104e11ec69343b595de11ec69242db999e09de68888271a25067e3c38a830c4e140c2ed881b03263b542d785510aae35f489980f102362794304916b05f60b6c356819f01320f0453c419f8586263c03883dd033e09da1c0c82b15a90b0e15a82b9077e257a0cfc19f04a639dc2398a610f3e2b1a0cfc5a7070234b208ad4f10229066e3619074822b04540e984210c4e141c28180f103f2176c40d879703360ed40cf419b83a610840c982c30a0e07e431385030bb6206c3cb80f10b5616bc2cb8207041204540cd93f5033f1f8c35287870c11066e3cb8507023e046c078819313ca15940bc819b296a257c73587e3001e51cc3528091148a0f0402e89db20123d4c6e0900e833705e43cb80f10c4e44cc0c989e50aca0e7c0cd87df078a0884304819f154a203c7bb8c78901f05e440782510d921e1a407c7270a1a43bc3d9cf771cc9067e39381790ec61ecc0cf807b0a1a3c5c80590ef0132010c1b986c92475067e0bc89db2012400c48e8b19033e3442286c5130a1a127480447b38e4e05e44b68e4f20291d8e1f38491999e094e1298cd88587141c0fc8ed484ef2af466783431a1d094e23d8ce4829f43642518f16822b074c210814f06ae3a4c9fa8193137e2794313856504121ecc16490330a0e140c8998115023607e449e85db17b23b54014881b14364f0c5ac85af27c6088c161837d0d1609dc12987bf12b61cac2488b2e8e57144c28d8d20892312842588989035a415a129c72b0922438484190d920121d8c25882528923128424888f311f2466c49f890321524c52395d0e9209a437485c9089093a1cac426427784e609da3d9c193040e279410480ed03a610841ab8e9327ea26fc2ff86270c76141c2819133143616bc0fc893d0bb61ecc161837d06fe206c02593e304460acc04c47bf956a0f8c554414f832617fc0e984210c4e053c281880d22d608744e64781901a45ac10e8e2e829f189c0c9814f0bfe4bbc406414f8b5628040a78fc28c631104a4641938326074c3c0890709b2283431884450fea181c8428cc112ae048c55886270a3a35ec33b89a70e7a141c08d811f1afa07fc33184210c7e53dc434478192ae26dc28e419392ae32440c941998bb6135c4e2881a8327255c28e882519921e040cc9325141a18343fa81d303f249ec28384d90326390c262905f23511e064ab851d19924c940918781098a1b345164781997e255c506851d104a4c9430684450fea048c55886271c8624f49f885371546206c26b84ff1af6517c3c7846103361efc3c0880e997f283465f882483332834306844512ae048c26184c11c861b34a0793f103324cb2664ca0d104a18344ab851d1562189c0e985bb1af646a497790ad0e1618cc9798f7c9983283468187f70fea2092654d4490f11327e3868e94941b4af44abc5a11936255c50688249937001c2d04ab195622c260038acc9563255c4cc811315992a6e66980bb1611) (ReplayFast.packedGroup 6 0x235408882090c3a082c819876308860b04367865f0a720d7c57d84c30b2e16c45c6880b02f205540c087b509020d5c41583a88903001c18d820b02462c745948b2d18da2b742408b368f6b110c3b1880d0f3a0c6c3da8b63105634ca3dac7b5127e27f41f38cec927f320c461c82b19451ed62f995490bd210a46414225844a0c1e09e88d500225474003861d0ec6110c3fa84ff078217947fe86a30a720b02112c007027a235430e820b20661d8c221863b101a165c11283070aa22bec0c7893f071a2eac1bccd2d02be2cca183c3dd0636001c8198d2104122e142fb83790bd232743da8d2d02be0c1c35f4379800e40cc1bc818b1a710de60039033170108962218763101a1e748b58709000e187431d8597063640cc690813d01e60044104897712be2e142fb8989193a05742f48db1085e2214444913f11860de411282e5081e36245c0818b14ae34f24d1cb69031633aa4c4c0070c3a1d8c31d85970f6a2e341e086a70d4a2f7440c886907ae060467c84732a9234b24bbc763088645ac38c8709000e40cc3b08c9d171a259c1168ddd0d8a207a4b3cc5317f506d60d681b503623ba24afcafb12b7053c0c7491d993a1d861f38cf88e8f1e64a6646bf9a422e1435d8cf889d313a47b9465d8ee6139469043c987b2303a1abc2f5160100463b18443002245aa084cad1242500460088709000e18741058763088618ec406813f027615644bb401185c61d1c16e8709088604fc09d81090022257c4d3421d8ef61ddc8744011800e08242218763101a187431d801108864bbc10e89890b6d08761ab81950a0e55345f54011800e08242218763101a187431d86ed017e1c248198dd5171a087400885af134500463c8879302aa1bb405f8007041640cc22187f50b6e068c4ad865500220f241dc9259056a3c3412882370ec23ecc80786bf201504263b18007027604fc221880d0e12032c819865d123a257c2b0870908861d8c4068967000e082438c903325de141c1e086d1021248a432a899f87e6068c4c7c77b148904264e981a30211259e3b18966927f063c18983f31cd6053a3a3c93f131e197409f871911aa1d8c221880d0e12276c5c687ad133e141c1e0874720bd247648e89a293b7001c8198c9d08861d8c406879d0c3a18ec2cb804d0636348438c812305922e142fb815d085e36c4444887f1186276c9778cf907822eac36883e704e6071c5c8837893b7283c4df498f927e263a4eac5330ac526fe5d5818e931f1d8c221880d027e04ec4c780072066268e1e0899d9e864d8a4c7c0070ec60824221880d15f626261e0895b8e321c24003903315c6498c28385910f2605540d186550022417a49fc709000e082c3b18443127e04fc09d895b141e25de0bc8967971a257e28386a30781256e30e863b101a15642db493f800e154418d90331a4234b423d813f15f6063a3b0d0b90ec242f2499cf33036a3bca48ec0df15f524564658cc317024ccc6a648cb9196349c4158cd8919711ec699882b19c921ce3b185ff159913868d484e090bb14745bc85a08d27279c94b46078c0e1a4a000c51f141224240008e308fbf05740af8c0c8f9740247d988cb201d1ece2ce8ce48f4b1c9c11b86d720291d4e2998a188cd31c343a986688f473c5482381ab2011170e3f285c316da1e8619e876b866e2e6a3a9c7fb29511cee39d8f7105a23e6a39dc2cf05a6425a38eceff059e3b32383cdb102ba372237ecf93026a43c236ecad315aa209c55a4677826e04c47c445c3a1e204dc791457d980a2fda0a7d2e9029d15ee7fc84c7825e04d47a4407d80fa063a080c4c70202063a262cbf909ca3e221e0c4c50782063a212c47b031d0d3e2be85c30af50afe1a7844f07ce109415f464b87e60aca0f6c43d03d913868b6817887fb40ac50d42dba8e651f213bc75313c9091e8d48d7b0d0a2aec23185ff0c3e1c841419131101620642bf9420844310a42a1418f831e344c13b8cce831f333c1108abd031e1c1c1238d110bfe27441fe4247848e20c468742479332063a110c2db031f333c2708d11031e30a438388310c95063e3838247163219dc6878ae918ba333c2708d110fde2dc4227874122ce45548c782ff0c561e1c6578e8f081a100c3828d0b26461a94369818f0442185ca948c8b0f1e324a123c7070416091c6674677999e2d9c270c7070bfe138461486771b12343c233832d18b9138638384e10c97343c574831f18b91386191917918b90b6e104870684ef09dc16d8c5c84ef1c1c4098b5d04ee40cc18f8c2885b71c1c4098b5d04ee40cc61482db16e2082419b8abc85b71c1c4098b5d04ee40cc614864b110a091c16d8d051ad6138216dc2db0d1a1c446458b1918be50fc684464ba27e186432591cb195d192e383881316ba186413b90331852397c1988bda848f091c55e45cb8b3a057c9f493d48a8706341f18dae85b74bec16d43e98b9654d21f2c3e907ca31d229fc9890962127480d44e184162c62226d1a9260a2452123c247089a45e4689444d90262d7438382db20660ff619b8c28848f0cac62e4147857a051a04fc5f7110e4f5429683fd09c222fa03bce6513fe01dc2268d3080ef399412383e7089e10940e589ff0f461e843d2816114960cac6388ae901b6353c30c871d198a0d3c99986fd03124ffc6c38893112a14fc2a1885d00e6)))) (q (q (ReplayFast.packedGroup 6 0x32741278f1126163cb2127c2ed1e120be412742ed8aa63c4c6b38efb1ac625842718571095909c66d191e50da24d3c6aa92ef103209c41c0807905da0bc619e83c885db0bb48a383f703463c5479185751ddd09c65e78c0110562fea133d1a90e261c04360877d0d9a0e3c37486331032099c5e7876b1501099e1fc825104e23c8c78f8267102a30841998ab684e301e4133828b211a2ada0a7c09705163c5a075c2df2352082c2ff8b15031e16dc0a780eb0daa02644388713184e0bc4138807b1e7a3ce440a839d06660cf4612439d97d211ec5f842f184e2144c1788b93066e2f12178c333067a305a138ca8104ce2ab423d8aae81d746a40a7820b04e203aa0a7c77d195903ae31b820b088a081c16f818f05e2053c2db85ff2266382c9d185070bb613642ca80690156281c73593f32312490c84c89cb01d50bc613982df1af616dc2b2818f2352081c222820b0c6e17fc3fa839d054a144493f853f0eae1c043618667033618cc1f985350f2647641cf85950772108405682c705e2150c25984a31642440c88385cb1415150e127849d1e7a3c2c79c86950a85093e7848f2d1e621a6412785cb902a22a44a686448a87093c03088e68a7f0a0c83d4511854a0aac139818f1af60b24819907b25de1a8c1f78941151611ac1c082f100f61cac7858f25012e2b4447842df9af646a4222820b0bfe2c5431b87f50ab215542d588e30b621eaca9586e31b46063c4e684850d4a1a8c28388190902066c3908d650c82207c1c083f300f61caca3d8f3d1e4a249416f4481831e09441fc8099029d0f467d981af1f710f261a0832718a90d5e0438081004d05d600e81748637003c00b809485db15f48a3825085832e146908c9d123a17dc6e49522852f06ec52881af03663b8a137c7ab1c4506f649981bd2a79032e7a780cb035e06e4779423985620b8c13c422f8d4e0f02112cf1f20a206ac80940078412001a065d01d1fe206cc77340118022035411280cb010e001c11782e904721c64176820b206609bc02583c102f21b14333426f903e4b5c025423980220354065822f010e001c30e87630886012c4068763000e156431d422588861d8c40640cb852e032c12880110016110c112936101960f7400380d5206608e41728ae10afa302413742978782032c1ee801121220942065c44300220c6c00380d5041640cc0658089008601040c782e5081e362414b83f911f2238c29f88cb06f10a5e003844300220354065804305ca103c6c48ae10ec604f40208089101a1e748b5822506360824005820b2066424416085510daa1a3c052821d11020a5c6908c9d170a0f445df85f70fd10b060c7850720be0b02065c3c912b60f240088763088645ac38c80070c3a18ec40682250412082c8198a0f0b5e1a3c2cb80d50016120410e936123ca1b449a792ef10320f5c11c83570096055c065882b085235046998543198d12065c28d391a5a2e042798cf88793004406a8763088620341fc838b071a012a1d1cb6b10562e2218acdd119d90b860cf83a9067e08da112c0d50a16454415e945303d10676288818e819733b45b587b30e8d0046003861d0ec618ec00882250282067404680cb01be001c104820b20661d8c22185af0b6245ac40692630a0e1c244e182e11baa2e343c981791c560fe40aa82e503460af432a93c904dd0b862218763000e0044112880d0f3a06740a0850724c616c425f85af0b2e023406580df01060c6c0388209041640cc97786ab0e9a278417083dd25ba46fc0aa8181038a21ec43e913f110e243c18a8b851a5a057c35f4315862a0e8c573880b02be2f3ca838b42862b0c541d1c77b211d0c56573880b179e23043328b4285c3110c3b18007002208940ce85b10282141c35589c3097e165c046831b00e2082c81982e102ae47441eb857d038e21f4443821d0d7d0b860039033041600441128141033a023425f85070b621d341e4812305c234b44b3815f0f96402a170c0cb002208940a0819d0106110c3b18007101a16c497789e12a3a45ac1c982e10892498c06f8155030240cc1058209011a16bc25f85070ea21d341e4879d00e20c544058bcf0852172c1968ba2862b08741f58ce519da0c545b5419d844a001c8198763088606744ce880c833b001c30e87630c76063c003820b20661d8c221916b101a1c240ce88e3134e15641d1874d0a7e0f240ae893f19390f261ab8b848747089428343079a422e1464e85f70ec217a20cec7630886001c112916b0e1220340c7861d01960c6c10590330b6e54642ed830725de0bec0bc82c10b2a06741f9430780221d8c11280070b6e54642ed8443101a45ac38c87090b2e063c18d814100e2082430e80cb041640cc5c687ad1d52141c3a589c307921654040822d030247440ce89e107260f740e2887b227e2452160c53f0a2a067c1d4851108ea0e8a112c13d07820894183813d000e0b0457d818f0ef61d9479c84a322050b062218763000e1ed4406848111c60b0435386570cb2089409e8111206616dc2c8895f179e15245d4495f8ef623560108ae51d05202e5e4882b17e9120624087b5800e18743b1863a8b8f2dbc6788c8519ba1e642e3448185821a941128307000e04f430e820b0ec6110c406881925de283c2ac89bf06ae057449f4357983631b2160c0111ffa08941838007027a) (q (ReplayFast.packedGroup 6 0x24e48b4919b091205844ac48c5897e04bc0918353007e4eac7e98fd9011e013434887790ce23f3c1408dcb0d2912f61e0813703760c9c25e83e4915f28b408f9374897b3c547508f070d3e01843bd849511ea23ec46f88af097a139478e8da126b23bf478f82751e010f9661682970afa0fdc1f248b3820e0af48979374911f32e407281ba87cb3c5c24e8f1487c30f945dc83e1175d22060ad933f10e721cc5fd833d19f121ce1a18341179d1af635e8bce847308e4779432787ee15f4377415b82b60cf41938c5690cb1c549a34835893a3cc2416d10709463cf240fcf2f093a3cea40bcc0b0a85202e61987350a812026610903319f11fbe091863515d229ca36bc6d7067a39923f4c61d24664d048fc47db8f2e1f823e5ce771d490bc60918ba705e11f260e183431cc918d631a833d06820ccc60f46358c6a0cec1a18b8e8c6b18d45e647c797821f3460047938f2612523e0c6a50f1e4cec8fb87e68f2b0fa421c4793a3da149a3b7c1e505b51dae27380008ec71a6c24a475183ca50c2025c04b004d15a6830876f20d9159e4ee850b21b615d487b450b8ad2159a15fc50b106a20ac15f450b9a8636cc67844ab86aa10eca8e82bd0a1612ac22f821f05c91cae03e80990e561d36273937e8e5701f404c872b09ca3b3a395c09900fa3b42390c6191b311c4e0d1868f24461f1a374c5af251d1b460cb807d0f3d1b162d78584886b10dc21a8af082cf1e3c0b346bf966633e464e8d3902ba199235ecc01104e2ffa35ccd390b462fca359c40f28a61ec22e5c5cb16891a666ea82e88b97168c5c042f18d320bc453b85cb152d0bc6178832f173d1a665e682f1159d126e8628275212901fe24d807e8d2b126c35c4529893614a2293c49b0a4d122624d8488890f126c24344978936125a24ac49b0929147e24d86bc897b126c28f418f897a063a25bc4b7031d168e359818e897312e40c744b5896a063a289c513031d146e28d818e896712cc0c744b18962063a23fc47f031d11f623e818e80eb01d40c7459b8b46063a25dc59b031d12a6254818e8947128c0c744a18942063a24fc49f031d127624e818e891f123c0c7448d891a063a253c4bb031d0b7636182dc8003129c000467788c22612333c8171529188e3118c9e8c8b12c44a141078246041a319c0311421181693b8be08b970c9c416426f8c0a09ba2d3c77d1165162635387da8aa721cc5c645458b121e52205c40b1655150e50d8b0888970824640426b839209aa182c45f06090dd622583748a7f186472f45118ff627da271c7fb135512be4f983c0895b349c4138d2488f70fac5f2445598e6209c638442b87d60f9c1f18bac884f40842778f56862b0c5469c42bf9b6634ea0f7c01703dd092e34787c083e312bc0c741bd837a310a0cbc5a7031d01ee23d8c47144e33e403d8d4b032e11ec637842716661fbc15f8c9d085612b44428887118a092c0f887c3040110ae637854919f1092e5138d4b0bf21fbc15f8c9d08560f8c0c488932a0e34e42a4822d095a29642a8888f0dda34b44b888030a8a1fb20f8cd4b0fde0afc64e83e30312115412583ad17f612b4442913f05ee07c2256c22d1a9617e4513861f0fee4f5ca7691431a5a02c40ab951d082a0e9c26885551b1d11ee8bc8196884f33e40cb81bf144e0cac1058ace857f0afc0dfd17918dd065e304807b99f2065c23d8d4d084e30ec0088acf26662254427843f11c634b40df8d3900f612b2213d3331126221c5138337084e2b3c4718d2d27aa1f2223dc197087e33e45138bd708f6138a0cbccf9032e35348bc8e7709c7311c0088ace832f327467c83e3144e11540e584e3159e00441058c3b166605740cb44e3993a33e41f18bb31a72289c30d85ff0c06110c03d863a895b1334513447b88f6289a03dc3e3144e06242cb85af031e01ec5ad8d4d08f72f5c73a43c9993a175c60f439da2d628e4404438f80d2165216fc683146d0b766b78608852f01ec0c7427184122de2133c5390e9506d60da8296847304bc76941bb8cee536a0dac1b50375042635185ff162a18dc2d886cf0efa20246af854f264103ee55a80eb87ce2a9201cc2df1af646a4103820b0bfe2c5431b85970fea03ac24d85af097e099c13886c500721c8407d865f0dc6266c2f240398416368c8d486ed1af6081c22285ff0e1237545c687910f2600e45eb82bd1c6e1e0422f83f31cd6068c1c0810903ca08e40aa82591c81042633b807384823bba01cc5ff23521c245c6820b1b46081c2228039159e01cc4cf8a8d070101ce10585ff23521c245c6820702ae3b1c28387550caa36247358449299a29c201cc5ff1af646a46ea91d909961c243198b8d04e6081c222820b02120e742ff8d7b235237548ec87090c662e341648207088a082c1c781e505ba1e0401c85070eaa19541f98e6b0ddd00e66d184ff124a485c40c806b08d60e7c01c80732616401c0d5904480e7445c88390c910ca426a01cc07300720f2434e9213114e466c09b884d012d0f2609b90c080734c2c34d85751fda1254814803911e504261648da31af646a42228109073b0b8c1c7d52b049f3b1c52741098f3a0424a8f824f1e2e11d4751891c849f04d412782ed8ef62472127c6ef29123b2a084c27305620fcc1cf8a8d20be093c04b8f3d1e163c9479c869500c20422127c77b1a42) (ReplayFast.packedGroup 6 0xdbc67c8c8318ae261c1918c20879311d416887710ec20f2216ac4ef05aa30ba3a8c8c51e7115762ae8f0a8e6300f4426871b0e620b4489346cba1b2128c78b464daa62151a2ddc4a31e4112de34791dc89333314655883119850cbe67282f39a6220c469642e78eca339a03ac07504e20abc365817382e612dc25190fc82e73c9424f8f3280eb1a0c13882af0f9e025c152867f0d921b2c33582730c9a245c1138899114224bc8cf80750a7a05cc513848b05e6168414b832f05cd05ce32680750a7a1a0c138809704e60abc3e786cb0cfe245c11388a1233e19ac0b9848a80eb1a0c138809704e60abc3e786cb0cfe245c113889923c216ec2db8565054a0abc13886cb00ea3c947858061093101d62b286cb0d9219fc13882af054a01d424c910102e61dc4690464d8cfe4d2433f86cb166216ea2aec4a321810b9e79288f11e150b6e3e58ab5153a0cb456741738d0609c404b82f30d9611fc26d82a5055e19fc3648273122e13bc3268173044e03b444c8ccb125e292414b8f251e162ec4478417384e61b2c13882af054a1a0c04b82c9109a22644978c1305e619fc26d891709de193453d86810d9205cc521844105ce0b6c57981710ea10b6e49388450f8e18743e483f30aba10741cf8da30b361f4479290fd0f1a13fc8ea803320ae06ac80b41738d9609c41578683182619fc48b84ef0c9a1a043e382f30d9205cc71d86eb019e26e43a987c882e71b2c13882af0d06025c33f82f309b6245c277864d0d021f1c364817305b6239c3b88c9c82e751cc579913d13e205cc47247c98f92393a493c9271e4a3c2c5648f38924f128c4628a0b21810bce36582710cfe0bcc1578771122d239e473837309463b9a48bd10109463cda3e8c4a323ae3c2a3c6cfdf049a4302326cecf09463e52218c6c910b90bce3648a270d961a0415784250cfe4c1469682710aba0824091847f09b60a943418273012e1f1ca9b859704162ccc0e485f70c9a0fbc64e8307086205741b48db113460b0442884a32182440473887d108de0bcc200464d8c9a19441f987e706c620b43c687a8922b1dcc48342718d92217433f8681260a1b2c1388d4b10ba2cc40ce8c5b19f909c636586c90cfe21745988271033a20c466c42718d921b2c33f885d0d022cc46908513159e4c14138860922f2144c567885d09ce1094696855d170a25f4442913f170231bca6a8d38920f12742598f2a8933126434f84a31e15126e24e849a91f72d940c48ca691f336b469d46f999fa308437c8cd891eb013c03f48f38da22c3a473d01706e6441225cc4b9096612c478d44b99e2e12e487448cb80f6233466148c5894612cc88142018316185c219831d09061f0c4428201227e2a4a459c07d038916962d28b8b177922964528b6e915f128c82b488f84162b72440d3d51112244441488c090e7375c60848298f3a150a3e3c7c7220a128c79d481f903621c23f7c9070bc91f7e32c864d05060e723e7c03d012d1f1e259881e8f4b0fbc1cc46f78f8e2fca274cd21098b2fe427484c48deb0f8c60a455f99fa157c60f86f50dee34823d0c7df15e11bf628986dc8daf139c31ac4ad19b117ae9d78955161d170ea1389530da6100c15391aa8b1b18bc285c31f147d142628491b50faa17aa263c46322aa217225ec59b052e07121f2d0e907a3128486c43af823e245a199c2bd08be451c80043278b5e363a186c40323710bc612e842c835f1a5c3b38792828f1e845e783331841046e0a3833d0666046c6104147979e0cdc5cd811b90e646140ad410782f21e92000c1230002041c3f7811b064e051c178874113320fdc2be9199298a06ec0d78f852421041e0918a2d028e041a08dc0010fde051c000812305e21d044cc8fc880030f9409183f70afa000456282f1098e046c9b9939d07a2368c3f2830d1fba04bc878411b8246131c0008ac507ca046c1d7850b097a081c01f87e88a1716bc758411b898e048c0008a73158a0f9408d83530f9e12f417485af0982417c08a44c780020bc4562857d07ee0f940918327035e249c1e88da30fca0c3487844bd8afa0fdc0918da30fca0c3437e43d18c3a16bc2c643af9fee1ba498b400180024c9489782bd0c690006459857d07ee0f94091820d235e0ebc31a933f023a283c00083d1281e111421e87270dae43ba1e8c57d07ee0f9457d85c2875f048c45991af041a15f41fb83e508820ebc09781af00024dcca0785b11352018c7eb8da30fca142c7dc43af8246083422082bd235e15f41fb83e511020474a0781bb1e2e223c1d7900b148a06e40d185af21cd00062be83f7000206ba186c7c7067a20820d7c327024622bc1f28a0f035e15f40dd41af87a20c340d784bc84cf25142f6826713c912f66c783d0835f0f4418685fd024606bc178886514e50c360918e5d020d06be19383e5024616bc6ce863501ca0af4476820d14a6271c304830d1c7220a49cb8f0c80030f4426d813507ca06bc25f88c51f1a3e1c3bc8000835f04bc25e8353035e3f5a25ec135035e3e2a1e8c57d07ca12f42cb81af064e06ec1d781b503f24dd457d81a2835f04bc09a812307a2131c9f880411ea606bc7b081f926e50f461a993ab00ca1d441e844bd825e04d41f284bd11963f5c1a98f8a919704d409184bf118a131c7c38f8d27e2018c3e78671005201047b78f53039a))) (q (ReplayFast.packedGroup 6 0x96471b84410c0209bca32880d0c1109be050820b07e639ac13781a30c36162c05085af23ba17241e0426f84de0282138c0a122f2007c12b83f31cd6096c12c8441057a081c206841906c20f0c13888a314521bea138c0a11c6e082c22082072a56377c1af87e304df038430d858f0b5e02442e484b881c3190c6d1401f8142038400f423186e22642072c52f0b1d0386050823104de038410582071cd60fcc0728f5103760ac42d5872704e20a5c78b8ee31e420da42a5861284e302842d58270856302847a8820b040e068c52282b122f21b72158c1310a2617120ddc0a107e639ac2d785b11b46068c1228241026304c477740e58142082c07083f31cd608c4137820701ca16bc2d88da3048a4b4c0dd42458e4e068c7278a6920a50396050820b01c20fcc735823104de110415e82070562265c07282e51d8a012412282b705ba3a1a158c4b925a602848a881bb0b4e49f436e423181421a6422086010462082c04c85b124e209bc2d78da3281e12fc070820726e60fc415e93d10c1e119c18186bc8463028434c826f01c2082c22082bd040e38dc18885af0b6212fc73583f31b46068c39382b3000a08c4307866d02f6228c23387e50a2e51dc35789b3056119b6050800504de1c9c10380e10416068c6d183f31cd6110415e860f02f6228c23387e50a2e51dc46982b08c1f028410583f31cd61104a9582e30f121c9c3e4905321de43e43b98a5c8623028471b820b057a1904048860f0621198682b84a120c1183e13784670c1e1822137c0a104de081c0708a3d0cc219b41f9867b0d33007c050467b8142390c105844103a216ac2d78091002e381ca958039129646a2336c0a1041602649b985af18c610e2330c0a104160fcc735844117ae40cc1038da303461f94321c51705631f940d182b120aa244c1a18a5c85632db41a1886884df28f413780a103a200e41e0426f8142082c07083f31cd611045eb82070c02193c0808643102238dc15886610cda2804352826f0fc519b6050861b08824874a9582e31682517c52f46618142186c36d81b51f8605ea327cda303461f942b34643814240cc30d8101272a318c2c5451788ca29a482a40e18c86038422988fe81c30284321845308be074415e89950882038428b952b1bbe01a452645178142082c321845303a20af422f84411b72081c3308d650a2e091415e92d30c9d198605084410c0207443c040e18142190c22f8441057a18040e880e10c6205bc3c0464f93061a62070c0a10c8640cc10583f907ae038415e845f088218041e093f11b89190e22f864312b916962d288a48b830da42e08ac28c871d148ad462fa2ca1222316d193014118ae15e8feb22a1174e6f380a08b931b5403a86ce8143028442e45b98cf63afa07fc661052a03fa2d0c06712c51636202859919ae0f4a284d08b206a0ef40ca43ad9aba376ca2e42618d923142108cda11d5a1e220cacf0504fe41fa050c0a10efd044e0bc819481430284398858d0c56044a101c6c304c1044e0508731231e1ce43168a7f2a0e2254464818b0c5e0c94321858d0e621d043e18a7f0e621ce43c2878712421b3455081a30b3616e41d682f920d5028639c82110e6219b408985a10e861e1c35287850cfe1f0c9dc8a7f24ee17246e187390c5a02843b082030c9e14242e98a8f15411d864f48e99204e336c03588b88407044c64d8a3f25ca0cc410187e704ae190a3a9ce611be24e0a39cc11312ad1cc60898c9b10491476a90850684273f34654416d893a3bc2089c123042614743ab811302da1ff44db471b8572048c37781bb1f7e0b8c97e921683cb05a40f28da7149d04c60388131026e3e147b2412b825604dc7da46fb9c6e096401346db8a6e10e22e0c19d06d22b3a291c5230b8230ba335c70326090b2e3698871059501de72780770c7918a636a807522b11896a1c87bb0f1118364158ace8bab17f425f80830c764b7c2ea91708bcf50c40bf45b5a06602e2285c73914b5131e68d82fa8857166c33242d385a63b2220ec18b16b508568e2834e82ef16bc9444113898e044c10a877f02ee10ac317841d0a1510ae08985a10856527c28e45778fea35ec8d487ab139a1552215c11308550dde50b883882ef21741bb81770b42001c55f4177824605da04fc59d0be6057c29686150392062c22e84232a4e28545098893112a1f14443887f109e077c0e08577013e19e401b84a3090e21243d3419388ba02a20bbc77f042a05dc2d088250c1a179c0c985a086ef1ff44128177814238b206cd26d073102868c791550cd61ff405087410c52189423194211d1e0bfc94f8724814318944cc84c715be16d41bb81a302ee412c1f983f7014228d406c8b1f229d02864cc80a08cd71d5c263816c8c4b18943bf92870c561632215c11b0b410f8621583e08cb7241c48b42718e4e393c13845bba2d2466c6ff848880b33f9402c90c68a37196c88f443184fe014c1668a0a87eb00bc145807e87930f24887849d223d0f2625884a122010da628d85131a4109c62dd90e280eb01d413886830cfe1a04364866b04e6025c218930516620f2487590ef1caa396438d87310ee21ffc44e8d21187a252426284eb0bae1bec67d8c9d0db611cc2378a1d06d20fd43b788851b622e121e4c6c90d0219fc341827100ea10c4982809708ea18248bc83c9224e) (q (ReplayFast.packedGroup 6 0x196c09981b703562094199876300fe09cc0b7819520c6413c70a81af07ee0fe41fa827f20e20d5428490430706031c9598285060a050416c8f6c832b04cc0d1868f032a11dc13f8a312175065613992db07f23f141dc90b50c9e09cc099827f032a433c6e3863504f6194a3b1c825035606dc42b88df0cb620d43b1882d20c520d6875882d8ef6149a3b1c65b02de214c8f0805525c61d8c04d4825837206ac0db8055005a196c879906902de3f1486a869f04fe01fc429892f23c2475c24b839f24a1016679580590372442a02ccf2b2202196c1af833300b23e6c27b816f0296096455c84e7212e14540d5877b0d06193c82d8d210c6a18e40d14059866600b40db81ab21be416c0b7813b1f8a068c7f290c700b20e7c17b827f172a01fa408c21702b2030405b8847114208aa37ec6fd0c69203e258849d2035203640684b10df52036889849d2249202e4168809896620d23f5ccff08462daa3f4c1a3189a0fca3f1c3f91c9a0fda3eec16f16d51f4667687679b6e34fa2d4cde510e114ce29985ec88a71d9c8f7425583d2417a10cca2f08a506168e885511b05060e7ce849d1f2d03de07b8183030a16a207bc219108e210c456886b04aa062407b47cd8a9605ca24fc49f1f291f2e630831f18611f260c48b6a8f7710dcaa48ce48f4f1fb44bc460f9a66209c30747a581de05023cdc30b02d11e5e35185c88f2b2e945b5478d831a062456d47818ffe33f23bfcd3b1706199467e42f9854213820edc2f903b51d7e48a87510ebe196a3b7c5330b6d1d8655587a5074a15545e189cc8e631cc4258849d22211b3e367901e8e87139c330423585f208d239ccf65093a3d8a14dc29b07e51cc689184a122091c6e3e794ab012d1bee88384a122491ba687f90cd1eea3f9a36dc30d1c351b3e25090168d8b04fc09e80af06ad19ae5418168896b12d433545ab813205bc5cb454b827a186a0b9c17303e205cc2d5849d1e4d12ee25d90190a9644322d5c4b302e5148e174852281cf039c07680a70c3d12d625a81f10d890c0618085aa8d8b127c87f44b5896a19aa357c5292652362a0cac195051609d4787458b8b1617242ed8fc08d5b2b3c4188ad28b170dc4314858a8cdb19b40f8849f21b119ee008843f280919b686d849d21cd19ae33590fd09424462335c49d09624422050c66b014117562ea80a08b6b16d405042018402028232acb310141193e8b780a082ef05dc05046438f2a028231dc809014118e640580a08c6f367405046318d8a0282315c7e90141188637480a084cf099c0504327864e0282266c4cd01410ff61fe80a084ef09dc05041098212028201cc0390141187e53680a0848f091c050461da07e028230dd28f01410fa61f480a08b0b16140504613a3f202822f6c5ed0141183e57780a088f311e40504601962e02822ffcafb014117f66c480a08bf72a3405045b193ca02822d7c94f0141009601280a08b5749f4050459395d602822a8c5510141163e50780a08acf2cec050452f8b26028225cd5370141119ea9580a088a7367c0504439a69602821f8cd8f01410f8683980a0878740cc05043b18caa02821b8c61b01410d862d580a086bf16c405043338b5e0282188c61d01410c2e2fd80a08613187c05043038c420282103c20701410b9631d80a085bb18e405042b18c020282150c5ff01410a0e2fe80a084e3223c050426f850600447d54265814215043708c3284c7508440c425b8afa0fdc10e42598c6e0282118cd8b23e60fd2105c0a10bfa460c09c894e8413353c3e68cc4837702842fe8717268d05be10480a08297082c05040e5a022033e2628514811f144c9df401f814218040e882bd0416110400f80e1011e503c072952b019e377c0a5845f1b7209941ad8453101e24a421085dd076209446b68e5b02de12a4729416f8c1224ac6b44169a5120282072c0a101c2082c1038441057a4b4c17280490c55023e050820b01ca381c070801f04c60f841f8806d011e110410381d102d216c424041699b46193c118856681cb028400f806704163d4403680e104c60fc422082072a5609bc0e88481078200e40dd408f8142038400f820b0882081c30080e52a5618c4047816904c601b41f8826f0b5e12020b4cbd1029708bc95f40e58142007c072800b00da381c29785ab087103960728ddf01c2110415e862b02de21ba072c0e1003e11040e8800f002e14dc0a5816902920394050861b0d5a1652072c2bd257e117c6dc8333101e0f14387884481c3028400f8441057a074412b80e115d203949f187f90f2e108418583090a0d0396050825b003e096412b8e37040e09c407280a1088254ac6ef853724790396050861b23120392138c0a104b60384819801f04b238dc22085ab05ba1c9ca3b8ddf02f654aa12dc0a104160384574801f04ae1104103827104b6386c150829d053e068c6d18e6b0e36145a12dc0a1003e0384138820704ae082c0d182590882377c158825b07e609ba12dc2570346096c14f8dd911b214e41af92d302a90ac6050903305620b7612d88d91bb20a845f187dc856314e41af879b02aa1564393427181422ba412b87e484df4b4c0da40e18142007c12d825904ae38dc1058441057a081c0e88e6b07e645e4138826f0bb617742108309191214dc0a885390fd60382137c0a1040e45e400f825704b6) (ReplayFast.packedGroup 6 0x312a069c35f009a096400483c100be19fc340865b0f8e1ffc67e847501a60fe41fb80f7250e42d4959815125b63ff409d8c4d0a0905465d083250662301a07bc6bd1c5202de192845480bf238c1fc825101a501361af804d00be238c07b405f82de0024026835f02960f0405b80f702a200540ce83f700be4b6c1dc8fc500d242d40a086bd01de01f40108d7504f5017e1fb815106be096402f8639216a19fc34086832566196c3e38097004201bc16887ff02761e0c5ce419d801201341af825902960f040a8801501ee05bc05b86cb0afa067402f82cb08c6261c54487a4833b0054034806d02823a0c07786bd130e18e20a8c35f01ee05bc12c836106160674365857d02a2068491189d5284e494c31c86a71d061af20cec16f016e0d8418583f702a24b6c7e281a1244642d44ea88d50d7905461af80f704b2313402f92870c724d8433f86810d062dfc32d87c7012e00840a840b786c20d7c34780f711c602dc02f415185a24dba07bc3f904a21b2a05bc36106be463c8b3815080bf0d841af881f0d7a1f44405807d1de615d4792404d86be0d84004813f027a16ac18d819d0296013404a80b5079a00a402180a5042e089c07b8785191a0a1c402867d021216846178af11b7a109c0ae881f045622641708811016e3f7c02f8fba85c33e5439c8fa70aea1f4205bc4ef016e2f4c83140f7833a0d7c1b085ab027a04fc02683cd012a00a402180a5044e03dc33f8840844f085c8308fe71f3e2cbc80f809d059e19f41fc8bd306c6182a07bc35f009a02541b0813f027a16ac0ce822711c60b547f390ff00b603da16ac35f0cfe21c43698bc32712424420787e2809b00241b0835f00ce0134143c13f027a1e243c286a30da61a0c7fe80a5100a09e613c82d51f2a3d2c7ba8f8084f344047f48f75219d01360ce835f06c216ac09e813f0012013403389f501ef048c8308fe71f3e43fc866869f013a0bdc01b80f6844f04fc09e944707f209440528f891faa436420f90b6833b0d7c0ce83f904a20f420cec6b10012067447193450d79070e85a86bc833b1ac41e086b1044e0d7c0ce83eb00fa00240a5816f04b20d842cb813f038609e45be8b7515ba09042fb870716a6238c5c3882717124a1c3c18a8484f306240c58cbd066230dc00887830fa1070e1af8660833b1ac40b7836106be2f3c03e8b6b19da33640c582271de604fc3a18f6480130d841af8597033a070c67c80090b462f3a004c35f06c205bc0ce8597038633e436a8123044e418413c813d027e3f9c7cf8037050e0ca4676818b030e26c400442879792062c59f42798daa0f02113c36106be16ac1e041c3837e259c36a816f044e43a41fc83f711c618243ca90b525b6070c830422792ce1ae42e5818b2a0e0c1c44a88e310fe22cc52941bf867e0ce45298011173506761af822704f206fc0ce8c5a837f089c13c86090a9206fa13cc35f19f2067466c422786be1b54471821387f209440d741c3831623e20d7c49d096243720cfc397073210ec18741519d1e21c2099c2a11629039632d864f16461e043e340d580b2195432d814b02f2127425984e50a2a3b92069c49d09663c52066c777223d026e2db805980b2026c04684bf019a0fe4128876d0ee643a2066c09b097e020c04692df09ee0fe4128878909d1026e02c83330b2e026c0b7814b0ee2247435f8b80805f00bc113889b07e9026e04d805906be048c0a5817928ce1e241fc8251019a402c86c802d0cea0154069848711de216c03f814f0be21452069c17920161314a25814f046d03363ab81230c65026e3ab805906be048c0a5817928ce0fe41288ee301363c5a063c18b0c79026e272867500764d4202cc35f00b2052c0bc405981ca0ccc0b7805901aa070a02cc0e5018e096416e816f0282016409983330136068c6d381510c121fdc066854081370394063814b02820d7c02c872704f2067c04d40c786be016439380e501a6070c0a5821304f20f74063819f835e067c0d5877b20c5084e069816f0386016419981a30426118c30442138666034c0b781a304b20b740a581c300b20394099835f042618242a0881d0faa15141e79321050e09441709010850f164415b421381a6070c02c83c70dbe18220e1c05901ca0d7c0a5946704260fe41288477020d034e072833301a605bc06ac68f04f2519c1fc40d381aa034c1af80590e4e0bb40d7d021204a1dec0e14059835e004415080e506660d7c2cb82f922d61134a3384070f3a01641f98305050d142656e815f16ed0a1e0a582ed050d0c1615583c085db0ea40cf83390f410a1e8108fff0ef632746968b8513fa30d467582cf063e3d6c633813b0e5d01660d79467089a0d7c17c816f00220394199812304f21a3c18c82b900b240441769020835f004415080e506be0fe4128814b05f23af48088477046d03961af8083011a4b7c0a584f707f209440bc80e481370f7404d8789018f196c1998f370ef60d7c6968b8502de165c0af879f1dd610dc17c877e81373cdc3bd813b1da2196c09184f709ce14a469086af12121b34782916907f20e247758f3702760fe4768838b09ce0a1c7a04059818e3cdc02c865b1e0a1dec04d8f1d08ee25d444e88df0a4d026e32d8f371e0a1dec357874d1da204ec76f805b0f261a6c34f809b1e1e065615292b2818f195402c8055005a))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc8b4919b125e121c8eb80bd109a025c14f94670756049c070844100ba3f42063c33304a20764a1a80f506be49c46d184bf041a18fc06392c72739031e39380010eae141425c80c721de3e4409486dc83b312fc1af83330eae048c02c9447029604f4052817903b208dc804900b201e27247d941d983b20a3435784e71f1904c604590b0820f2f0c97287e0800304c4000916707e500061c3874100010176763846680030c248c884030a8239bc098825100ba266401287870d8214342638da30002091202ec13105fe0c24012814b268a1b04366877d07f2094473791910c0a100c263805d0e2a47c42ea80ff020d017618480250262052c9a286c70d9a0fe436082ff0efa39bc8c88403098e05e44cc805d0b9a0b749d18403061218e40d18453036a04fc359405d86124d1436682ff0efa1814098825107f21b1c31c8025029605e409189990eae05dc17281a3097e089452287a300ba1a5c3c944c78542131a098c999026114ae587820116d514a66768b2d0fda34a2229c3090c724b945e192190fce39ba098c529066636f43a09155231e459c2068403034609041c3857d07ee49d4824813102464d141cb84bf0bb20b242294131a31e36f48b3838724ea0fdc2be87410a520ccc12081a31f920834098882f150114a61848e8105c9114e81e90511dde20bc2294241848236345be45158f963392286d1af02ed14167b09049208e050c7dc44fb8dea3082274c3e719b112e603b8fda893f0f9c57f442399fa17e421b880312d225bc89f8851288231fc2118b5089370434233448b88ba231c211447baa0e350a23ccca5196a209c65944778cfa18bc4c6443b8cbe15848d38405134d07c65b5832b169d060e0c181f1093d107e3f888d687cb0c441a643d9970e0f464138b88845308a48d08694879b206c8b38e8e8737293c36e4397a31e1d043e04391a676170a1b9c81f26760a9c560861c867f205c327431b8e620dcc0a242198caa18b423c813b04310c1e4ad816d036206b4522849d1dc90bb610582ec860b018c2d742ed942e18b2170ca5d197606245bd422b84560afa16ac1490092009a165d049093a411a149c47512b5084e109866084a7402c24e9008834b06940d1820723a108fe23a8cfc819b1dec066423d8ad21da483140cd8ee20332115c18b0b4905b60b688af1de505b6259816c842712c424e9058835f3b9c2519016833b0d7c25c411b8622140a01fc3c1023605bc01f415182a2423a01fc22b07b2010c08d9543063600245cb93a50b020b7409e88cd007e084c0ce815126ca06bc4a98475087e094a0cec3710d7a004421f83fd13b100fe5cb831b274a0f64aa18043027a052c0a2819d046e23341b88d9b007e141c990823d1c5212aca6885530e4614341e4423d8a0e08f492c8755244209bc1ce83c90a56143211ec3fd0d7908ae14183d9007e460a0ced08f26ca07620a8c4b10935051640786ce823746f41e040e78b6e0026004835f028a1b5407383f90236083471a81510d063684485415186be002404c80e707f2046c106843d02e20fdc1aa88e3028a1b5412c839b0f6e494c31c822f0d461b7435e929f0c6a144c9af855c8237039c1fc88e307ee0d7c0a286d504b2002404c8151250e18e433f86810cb61f1c3ff811b14ce33f20a8c00901ce0fe4471811b0db9039e0a2835f001202640a8822f12b6494c36982510afa1f1c5da867f047a509c1aa865b02e24e7c3ff80e719fa2ffc27b872b08f505461af81450daa0964004809906c2256c128857d06aa06740a8820c833b0d7c36a8e351f9605c421e925307261a8c11f415188c246ac40f8871250e4e7c539414586be002404c83c081ef0fac55a40d3831629c204ac1af07c9017e5c2833915e1015e1fb857d04560f92004c0090a4a002409d8259246501361c881d50a6500261af804d093a0d8402f80950086029410b804100520d7c09f813d0b56013429e8009101e12c433e8fe31f324164273809d00ae0514425848a80130d7c004805f027e0d8404a804302de01342d5819d01a6029429e80f702a20a4c27d836307f1034e164873b0cfe034a0a8c36102de01341af805f0b5604fc00480f705260fe40ce80951b36002c27284e702a236a416a867f0d4e1a84069429380be0254021835f06c204fc2d582cb1ffa19fc11e873b04a20a1e2628c2e81ef0fdc2be904701ee3e1a0cec36106be238c5da83f904a2411c7c382cb01ed02561af805f027a013404a88e307f209440d78bb5050d03de27385c4812b017c1af8009027e04f4026809501ee0674143cf430da5067611587830962127436b8f9881ef1c3c849409580be0d7c0048361009a034c0ce80f7012a19fc115c3f70afa06ba0cec6510f6e189204ac36100be0d7c004804d012a019c07b925f014a034c33f813f027a16ac0a5816f0b2e0a1c5f2819d059e08aa143c28d093508ae1af83610e7238a49a28293044f062c3e8419d80e20c2c57885f718464d14931881b0ac60f5c0ab83dd1d7503de09f87891b8e029407b815105a213946174151893a3e6a07bc2cf1d4d034e069921911ed034e3c3856b0f09017e0268009029605bc12c836106be0f0402f80d310e21b4c40486570d461a9c73787850c6a1f4407b86ed0e4a33f441094790a06176c0a884e70bd50546185879d0ac62dac58781570f32) (q (ReplayFast.packedGroup 6 0x3fe00080cf0f0a02bc3c440d597120f4406a8b8681ef1f340008b6b1712209c5c3814b15ba03560b787f1078603545a58b7711c62d4c3da800904a62dd41ba831f16be3a745a740d582de4f5c444891101aa2d4c97d854316ea1e744608b7d0c62109206ac3c3169611443f883df063e0cc45af8b4f1d3a2d12011cf5d19fe2c945b54015899a03fc20283e90d4e09cc3be812d0e8a1d04995913904da27ac30d9135002a0024011814b0072035412886ef0db903561aa843d07261cb40ba8a4f01ed008e00580152862083452284f901de03541aa8022899b03fc20283e904e61e144de851d0cd6141c08d8ea1075e131e33f834900725002261cd2d170a1fb467c409ba5f6159c388809a897310dc67d44a781ce1f3404c44939f5a3da42ba8f98891734c43cf8b348903244c47d446d8afa0fdc0d1813f027a096c1708504886b44fc3f54291886a0a4467e445b87720fda215c10502810d4e32a82730b624d642d7828323060d4c1e0440584e61012211c1d5016a1c7c06243e99e060fa477e8299211110162d7812d0b610fa6145828d1e350f662a884e919b2347459e8d1702962c740ae858f085505ce261817287331d5c3bb87651f3e1e5c7d143678666190a177c33b185d01de03b906e833318d41b3800103320bbc1cc87cd05fe1bb42d3867f017e288c1d6ce8d0afe1b8c16e849285df18d4184819906ce05bc1cc80010f9a033c00480af00ea46442a08e6f0f0a100c20781a30b8a5084392816d027e26ea0ccc3670c6a266431a8367073231240008dbd273252ec8aa874122ce463c9f9816d081a100c08d86a50b8a066403a83f705de12021cecdbd00020f04624899927310e661b393450c69067e3e680570b2a0f042ed819f0d890e461848639216a1a1c9164387919a490c8ee83c0870b1dec3bb906086cf348462d8cd886b71a140b34307998e20ac65542fb98ca2f3a17cc6290f2e39ba16bcb350f7a2bfa143c5f70e0d094e912871108121e1408487888497052c6d14245848a12cc2518fde848b3b7424e8eda847f14d429885b6846f2e1c1e88b6a833f14dc3b7415589ca09fc14a90ba825335d435e828b04fe0a5404b8e3d1cae40bc7e2841a819f16dc3e640af817a169c3cd835f001201d405780cf1c261d042d48aaa819f1e6c004807504b202bc1f98639055e033c1af816f017a05b43e8818b07b21f72057c0af019e1e6c0048259017a169c394812900ea021c1c282a7027e05540bac2e902e905560a5816f1cd60eb431c83d70fa206d43e187dd09160892057c0cf0f363134057879b019e02f42d38128815f1a8c00480750ff6096404082ad027e04f41ab80b502aa1d741cc80af0f5e1b9c0cd415586be1364615412986be196c4ad823f060e1ffc2ac87c6819f1e6c004807504b20d7c0a5816f017a169c34781a30c72033c094824b06ce360c91185590bae116a094c0bd0b4e1e6c1af800900ea09640b781a30c72033c35181291c22055432d82930df105561aa892d0722067a094c0bd0b4e1e6c1af800900ea09640b781a30c72033c0c0830b02aa020449682a7027e03d409482e906b627540b383d30f3a117c0a5816f0c6a13140da86f9044a108c58741b587ce3dda0aac14b0cb60a4c4ad823f0fa21f7437c8b0f0c2e028c3cc89351905033e0b781a302960fbc157824b0cb6033c37c8119137d033e3e886350296028c067811919fa1f7458785f50f3204dea938c8282333ddc0ae8978819f13940d740bd8d460a84008927f046e001c19f844d22d646a42028403080e102412280cf02aa317c2b081091a361b9c3e6860107d248bc366811904a216340d180bd026e05d20aac0cf002249fc15082370d460cfc04d8168817b06d40aa80bc819f0914008927f054208dc8b58403080a46a422686a3067e04cc0bb85850aa21b4c17c839d0f1e0a1c153813f07a639ac0678252850f03540d7829307510916008927f054208dc8b5840923521a8c19f83f90d9a0abc155865b0f9a042427080d5012e06bc16887a0846f004493f86a30b9213343278058844b171c58941d99d8634820e7c3a316d105d6324828682730c442f24137808a05d407741298d1e06846cb859e817b04fc09e88ea80ef419c82e80770ed63daa03bd06700ee3be482e8353027209cc05e903b148e073c82240bda0ba1a4433980bd1df200f43ba88d10d2a0b5c26d8939126e3dac8cd91e1109a032416492551f7902f63ba80778532129c28f893b11be129c09b852680a71a7402982cd24250176063808d041a0ccc042808b097e0d7c2cb80011cd603ec02e8077017a3e64a33812f1e9a04a412b829f1d8e2494a5d862d0c7e119c37581070b3104a6502827301c353047c140bd818e023402e813501f501de0468da3041a09cc03880010eae147c49d897b00ee0f9c2368f7716a6289431f818b112a055c9f340778fd63394641883b09be224a02ec0c7011a0ccc6d180fb140a39ac8d7820d04e612fc1af875700ee01747ca86710d221a5449c8937233624bc8eb8f8104ae0a7c04b8475007a446c4814077a1fe02f43938077224502f68d48d7b088a1c0431f92ef1b060bec830857522490176045808d04e61d5c02e8671006e147c49c91692336121c05e84ef109a440404b94c707861c9c03b910480bb1a4404682730eae19c401b86951272) (ReplayFast.packedGroup 6 0x141c11f80630c82285c0bf800f0ac6369c2b0878f072e1ebc1eb8e6b059615d40c68bdd08f1019e185806102d201140198067040e12dc10980b30126034e1e18d7b088a528c30340b39b7a4e64624409380c2023c01986dd00ce081c2ba818b101a1f94083834903e1019e0228033011e0c4496484a7041a074c4cc80d3028a4c9403380930c8222440218213035a025415180b281270c2c931850722ba158a033c033041a266406981d3028a0114253803300ce0aa4049809508d206b4109406780c2023c3c3873d061605a401986fd028a0c4402284a70166025c1518067231a025404881ad06da003c1098da7245a184c2f08761036a320a069c061006608344cc804502fe20dc0f78063042649e447185750fca1bf437d40b3811e1e1c39e830b02d20c4496480b30ac21c0c11f85628167018404787870e7a0c2c18892c9008a00cc37e80970166224427f82130aea1bec1e684e281670c44964830b24c6158c342872505921284374408f861601140478169094e1e2415682a700ea1b0c3c2897f0ff61cdc11f8d5f0f0a1d04022803300c21b641748311041a074c2f284ff00061bf4a738278814f12847cf408f808a00cc103808f1c6a46a405380b3096e084a059c061008a129c01982af055a05d417487850e821d149cc80030dfa06d4a738c20814f0114253803303161e2415682e90f0a1d14532408f80660114103830b00c2129c50b806324c6141c624873d011e48bc9698562811f081c9698a1700c6019403394a3091a09cc3c482af1c220f5c73582cb0aea062c18b90bf121a3f72030c045062248cc03182ec808b0f040228311253e1df432a4045878200cc0b980e700ea368c02285db047e25fc08d4045878200cc02281d10bc6031408d8a430efa2d1c0be8ac2808b0c441e0817301ce01d436187fb0b6e0c2c01985e509ae066c02285590ac21e3c3d7918f0dba0f04405857502da15b42b8918f09960a5c030808f048a141c09782070efa06646b98d770cb613ac45f887d112612f40da87ea811f0f040b9803309fe081c4928785098e068a030c3c102e6039c405857502da463c26b819b0f1600cc4df92e7078205cc073848d04e600cc3ab82450a0e293c097877d0c56011c0cc8119012e196c23e8547042e226444e883f12f61bc441d404582e616dc18583110782039c03a86c30ff6179426c80330ac6011400b800b00c2023c5218a4f127a0832047c297062205cc2db83c101ce1b0c13980330aee1cb40cc808f0a261df4767875103ca293c23f80b302da01ac0c381db0ab90186005801709ae066c030817101f6256c1f992d507760f1c4b280d302d901860f788e3026d01160b985b70616158c0ab83110782039c03a86c30ff6179426c84cb0066198c02280e9004e05ac0a4816d0ae615bc05380fb12b623740308ac306160c443fd85e509961bb43be8507041a0ebc09b8999078629845488667039217dc060849d083d029e0b9859700660a5c05385131d9e35cc6bb84ed117e21f40e384751d09029e06b8198808b05cc2db830b0ac61f1c18883c101ce01d436187fb0bca135c247800f0052012402280a7035e0a5c138808f033109c614b817301ce01d41398725149e0b240cc8da70a2605b404b8ecf0e36061c10b80b3107906be0198137841a03be4cc86dc814f05cc2db830b0ac6011401983c301ae2b0c5488a610182128c05340d7852e16d4053c49d1d9d018616882e9152100ce09b83c10946127409b80cf0f9a00241858033014e1e1403080af04e2025c06e8dfd226e21dc06b83190f5e066a053c1370f9a033c004849d0066052c0b781af1aea01d436187fb06161df43a880a701de158c2ed811a81df033c3e682590aaa27343d787ab0f1e39bc4058e2906e9029e3be87cd04b24a7a030c67d019e1f3400482730a7a196c3c2864d09b602ba02dc253043100ce09b849d0f9a033c2ac87c70cf2096400480750d861fec6ba803304e614f40918757029601840a08245008a029c02d82e70aba1a7c42f82f7114e22a4436916911760a4c1a388dd05921f3c1a280ee85cf05bc06787cd00120a948a2829302da08d66358b6a80c304dc06787cd04b215643e3800900ea1b0c3fd849d1aea00cc139853d027609c47678785006e1b8c0cd878b00c201ac45c82a5012e0dbc4ad40618ea2048c11a855d012e018417388dd05250dbe1b787a886eb046440a822485a741040d59004846b1d5c79c8f3b1e1608d476742d18cb6201425482d105a504de067820b214602bc3e6800904e604f409f81370552273c04a8375091a12742508fe71f3e22c48664137893a033c10590a3015e02943e68009027a184c26c8357027e1cf43a08e29010204dc15184a107271ba41678f9e826f033c3e68009015e05bc1c9814b012a0acc23a8375079e203409b8b0e879f02541e7922f189a1cc41b78c82826f1f3404a8475029605bc06780090aea084c5b5802319b2488c3cc8fa90bee04da1c9c7e927f50dd623a8cec84e31df427b80ae840709c407fc0d50002033c26a80d5085203dc3a080ff0dda02fc00080e704060b7406783090b2e1e1c7378541232201d4a1087e709c61034201840f134e08fc972878f099606642b185f702ae07844458889120221fc1ba914f1b5602c41ee84f10966071a1bac15707e639ac0e3807112b5))) (q (ReplayFast.packedGroup 6 0x320c021842f11262254443887f03ba07040588071009a0502061c0070616030c00481688187001c0b78551018601143e6859701de036c09987d102ca090441082150fd504ce1ee80db1cd603bc003855102664d148c784d505fe0e5ca1082231b56114a099ce8f231d036e8b380ef000e030c3e685970aa201140a5816f0fa211d406d839f04e633f467f8b6b161e1fac2fc86150396062c22e8437112a225ca949527109e055c0ac8c8307da0d3c1d288cf0f861f14610821b1382100415d80a682172dac0c5802281df0f7400380c30f9a1d5c0a5816f0aa214f41e188e301de39ac129810b02ba18742268133080e10241d581091b9d057606187cd04a6238c1e1825906161eac2a79459033602f4380892282670f7430e840302b9042e1ee80c30f9a094c2a880ef11c60f0c3ab814b02de14f412f825702161e1c3c281330e020d941e5815d82ba0f9c439831f1889057667f863b16d633645878c5704d6320a085c551015e00a2061c35f02fd001e085815d019e05ac061935507ba033c0618787000e0f0c2be825106aa052c19f843f0d521aac691871307ad05ae0ae810b019e00043e8816b0d7a0fac0d6cce519fa000467f816f02962dac0c98b0e82d70234712415d82160574304832f029605ac0c3816f02e21e520c3cced1b5a34fa0b8c4d30316185c67e8bcb086e11246b8831c82d71484587415d82161ff4008815d02e210fc2a1879d029605bc0b585fb09f6061c67281ad19d9061e7e383e3197a2c0c1008cb682d70f7409180e9062a061c0b5847102362c9c6a6809f1a59046e4158c1b023634ca0b8c10b0ffa24740b88ce519da06b467f844b01d2027c63641ad802230840a5816f0a5505c648e8011192e0f9c4158c951822328c0a5816f093e08045a9415d802215f41288967087e17ec17d83eb066a3082085c15d021605c41508177035a259c17d83eb06a612420d6c3dd029605740858171002205bc074818708ea05ae67f8b0f19ca30840b5843327aa03cca22418789f605f41f1818919fe2c3c67284cf285505f61838cc282d733fc5878ce519f230842418885227e50ac0c0945d02d505c6085815d0c11042e0be83330216518423a8490821705c40c3828306e21954316810b0c4604ec21189811369061e0cc817d066611d43f9417d82de05743e6858501ee05f41f586bd02ff0234264417d8b0a052c67f8b0f19ca33f44708d6082e305bc735857d02e2115c19f417182ba052c0b28cff161e32ac6728b6b0e4233f20b2ce6907c627e20aec8cd0afa05743e6808d0bfd0576466837102ba206436f86ff134210448c78165002213ec23a8c4702d70c8c62b416586660be446683dd0afa1fdc24c87951b9a062406683850d2616042f6415d866623341ee857d06e21f4c2c3815d02ca066c39a913282cb36f44668bdf0f12279c4e2415d82de0be410984750f9232aa093c9a11d1603c208dcaf9118103be000852f0b6e238c4988e6a81871b34360833f04a1029e22a8c56813b1e5c2d8408f8dc20d6a021c82b190605745874029896a16dc1e08035008600a425b8213011e368c106818b01a6024e5b58b87073a0f42047c3c1006a00a425b82130086023c6d1818b0f2a03a4184854108c617f4898820c811f00d401483c1146609041094029806a12d42db830b0782074c181808f1466019c47180290c12268407885df1d1e5084354806189fe138a014c043096a16dc047806711c6066401a8da3078228cc109818d040e1b64022802900c235fc285408f806a12d42db830b0782010c10386d9011e011403080b9005300d401483c0811f0f0410386d90b82017c0478d21159e02ec599408f811e02e41c089d10d5a2ad2047c0b91d0a20ac04783b1082e306a047cc5b0176148202fc0a700c1010e01a8093078100d61e0820b096a0f0409f814b02de04f409180e704e6010c23a809505460aa4052805f042603bc08d8b850f1a01140478061013a0b3c01a80c310c2219c49788a1049a4dec862411b878212d409e813f01ce010c23a809505460aa405280ef00be084c0b7859700e209041f7811b008a03fc0308c4903160b3c3b38011186d046e6908287193903be3bb877b072503a61d18b8080bf12d40218475012a052c0b780e70b2e0f0403881811b06068c97181c5028a0fbc85a887b023244fc008805f02ba2d4c059c1c510f644fca838b5b1931017e02f89d72856080a021c16f0166010c39840b3896a16dc0a5816f0ab20514074821301662c3a074c4b501ce06b4020809502ba035c1f7848081af2d440c58c7e816712d42db816f00861cc42ac814502ba039c0d18c83096a153c2ac83c1010204fc05a82590616238c1d283ef0f6e102c2f2940107921e242af4043896a16dc18583c10f3a08d41098d8313aa03d2020cb0b15b100a63c38303096a16dc0228093040e1b6403081d30a7a368c253827305920f0c0cc80b300520104021814501de144c05d81271ce6025c7ef884d09fe07e444f8555042621e418d818702c902ce10386d900c21904733808f024e1b72049c62d060a285a047cfe309623f7a033ce6b07e60252030cf9509623e62022c0331b46018402284a70066166c03385b7096a0ab430d8063142e05a4541877d0a45019e1888061008a129c019830b011e4b240b48067055e0a9c361877d0336) (q (ReplayFast.packedGroup 6 0x1c4798514806b04f404089f5004500660118081006e0c2401f867f0efa00d48c88e6f0806103c43882ad00ae00642294057804600fc33f854b01021df473786ed017e0eb201fc2ff010100d6040813d17dd008e0408789006e008c34280350aa2092401b854b004600d42a8825905ba04f40a5816f000e025404087890f0e023c37680bf00ae201c44683fd007e044c033403f807e16049d2835707720ecc3f74057806e152c011803505ba04f404087890dda02fc175800700e2152c2cb8023006e00d412c80810f121e1c04785510d0a1ee411f8595030200fc0cc926d1cda030c5ad84251a65008e01180370e61008e0408789006e152c02b8181007e021c04182a302de052c09e92e3030a028404680110e22150c30e8023061a00d40a285510f420c7c0b140a18a9600dc01f8083055202043c4839105361b7a046c00700e2152c2cb8181038a21f4443887b227e052c0618b5b19fe2cdc6a7950727ae36dc2a885ac810700dc003809480af00dc0038083094e015c04a88cd136a04f41fc85430d7a02043c48037000e025425387871c52498c134897f0d0e0542041c0810f0e00dc00380830a8618740338035012a26d415180a10d520432041c081268a00dc040808d0a9616dc1b8814b041606643c4813d027e001c04a82a90546084c2b280870f0e165c038808301860fbc0c480d50b2a067c0a68c0281ab1ca43e1915725ca1b6c1d3879902ae071c43d887d12e6221c5818aa722861aec68040a5844e030a04dcb0f12aa122a041ce6505ae3ddc81b860e810300dc0408273094e052c2a586d50012001c038809b0c12020c466825a81370204139803700220f1436a800700ae02541fc864f0a8610fc4d781eb0d0a05441a993f70509020601b80810f2e428a040c08d0102152c2cb800700e2052c0418011013634b2041c597166634b4041879e8137026ca6e879f1665026e5868df7183d020e21484b8810300dc0418081000e087415482a30eee1dec04b813f027a0e4a046c0370aa200a2040c081010e001c2c187970ef61d948764083806e129c36a8bfb04b6233417d4037827e152c1af8333011a00dc000808301360d4c35e408382de152c25f80370f0e1d5c041819901c21cf419f40378a9605bc01b835f0666165c00380710eee076a044c0d515b9020e0b7808301f200dc3bb80a5016a152c1af83330b2e001c03881db011203646768071000e152c2cb833306be00dc3bb814b03b6000406c8143027a02345e7828d000646fc0f5837b0a8611240618cfd015206d20a1cb7719be107467440d980e2001c2a5859706660d7c01b877703b611bc23980d90f3e03fc60e8d2881b300040a5808d12f2004419f86b715e237c4372408981f2050c1aa80a509b6152c19984bf011202342cb800700021e1c06c86a9011e3ebc40d833f20fa1fe497287d10186055c3ec874681b3152c25f87870112050c0b7808301f2052c05284db06be02340bf89630d5622d4255833f030a497c06c417f80020d54044816f0296152c1af8333011a165c00383d307ae117c0c081850a5219ec0d680b70d79050e01b854b066612fc046800707ee05bc23680010ea61f945ee81a30eee048c37b8241050241043228f5e81f300dc3bb84db0a9605bc070c35f011a165c03883f9018e32746968161058103363398228818705bc11b40a5806e152c1af84bf011a165c066878900b2193c0a58007098a136c03881bf014a030c27780e1100a0ba4308809681c30e241bc9020814b048c0528fa1069603e404b91bf1f4902961b1865d1f3602947bc838906f23d6a052c671039a0a3443a40378a9612fc09f817f006e13dc3c48d210e9e139428d4037810604fc05a81430a960ccc25f8089011a04f41fc83f7073e0d540e984db006e1fd40088543087e497c34287ad014a4bfc1de83ff12a21e1c1379532814b029404681e517360b3c0708f98806f074c2a58143011a0fe41fb8355029605bc0bf8083027e02d41af8333097e02242cb807103ba00043c387d10d7a00dc25591cd03ca087c1dd83b91622124c27384fd21fd0796052908f04ea079201bc08d0d7a1f4426d83f906c60fdc09e814b0112001c038925f020e0a440528275006e0ef41c981e589ce3e0a01bc493006e0b3c578899308ed074e0e9820b0331077600384c3037e268a0e9c143011a152c1fc816f02fe0d7c19984bf0b2e001c03881d303b7130c6968b850a1e268a0e9c5430f5a1a1458d41bf88e614843cf8d2c82ff1d5c2a584bf019a05fc26d826f0ef61d9489086e1027e173c04180b502860ccc046816f08da0fe40df855318b21c8c194914718ad05fe04680890a9612fc066877b027e3e7c0bf80370286074c24388e9027a45d49b581da82ff0b24167817e83b71dec7f34143827e152c25f800721ba43a410e8f8d028604f47ec41d38cfa19e404b91bf2245072e00086bc8393167417e87b2836b25e458741af8d3e1a6c869416b82d6484a0bfd25f012d05ae0c6849682cb37346614133826617920aec3b5012d05662d885ed0f2e04ce11f897e81df226c03f40db80c60f02061c779026a1912026d4c303e5001e003830b0aa2030c026830905ca0d7c17c8028809b030c003816f0aa203a430487f511c6004448e83150b1e01341f388c2809b166c0c5814b02de33fc58787eb0216) (ReplayFast.packedGroup 6 0x4b8c0d78494805f008c091807f10aa466c820802f04622134218906309b60b2493f9064809f001401680351f8a38340388023045e0a94015805502464acc1fc83f7216a0edc0278097051600bc17d86bd17f6205c831404f895e09ec108404780460ccc02a807102820b7402980471f8a0a9411792b3009e383c70683f9067e42d403a86bd070653ba023c05500460ccc02980710282011c00086cd0d821b1c1fc833f06aa1af4094802107160164971868f00d20ee431385111b8d016613f9040808f0154011833300a60d7c2cb83dd008e130a029c0230246068c1fb8f6504e60aac018809700fe226c280404f854a08bc6d2806b025a09b458a89c6808f096402790410ee200c413f9063008e19fc132404f80e20b74011833325c61a3c85a860900222c5402782fb008e0aaca8d404f84e6090c0104047873e01c402a802302460bec03f83ef10a60164497825523ae1d94868403580e20f02016c00500e200ac1e08173005a001c824402d80460d7c199816f02961a3c0d191d1073e001c01a80550046048c72b900b005a01fc42a885322d224bc8eb90b700da22dc04b80470cfa0584244403580e23a0c14a806d1cae22dc0a74005806a008c0c08071000a06f41af8a450362052c0bc836328620ccc72b802b00aa0f0402382df1172004474180a50002294a023c03100e2008c0918097029e0fd433e8ebe806b008c0c08071000a06f41af8a450362052c0bc836300560154091827307821b34018807f10aa214c8cd8053216e16240ae4033859a475a002c18100e2013c139828b04fe025c0028033001601242e88047016a0f041fb83f9070600d403ac1a92a4100ce011807506be013c145809704fe0a6413981810356052c1fb805100e2106c01a901f116e22f46e3806b00660edc13d4075809e0a2c04b818100e201d2027c031009d01d608088dd019501461c48178809f008c0158055024601fc42991e1010601c40d98053009e447408081952195013e011802b00aa048c03f885300a606ac8f0808310aa466c038835f00a205040a58075009e05e203ad00500ea408a041c5750d36125a03ac06b00460ccc95984a5077e0a9416183010fc9014e8f0892f0d3e05aa028c1ab00560154011812300fe214c497805102763ed448f900500a6025c14e85d115ca0fdc1fc92b30a86070a029c02300560154091807f10aa466c03883c1054a19f42ad83f880a3008c1af8055024601fc42a919b248e013e1b1838902b900ae011812300323c94015813b1fbe013c028901700a6415c0d881b321b243f41af924706c60e341c49105012e546c14585b907e9014e0289017003200ac01185d325190146015813b1fbe05bc00c8f250046048c0dc81b7035600b487e90d920ae0ccc97181a3077a441c860869d04fe217c8fd88f4805705bc00c8f250046048c7ca802b00ea0ccc00390d90782014480b81ab20ae3f1497181a32182441c1cf827f00a5014600c83c100ea001c86c802306be0ccc7928f950056052c0b7812328622374911809720ae0a2c33e88ab00a203ba03ec17903ce0e341f7861d0396294a03ac01902e5016e5f6815f02962bb2020c0bf0cd100fe1c585428047008c02587970a0e04f4011804b0f2e141c08885c9007e09bc02080110ebe311a020c02300960be4304403f80460274025403380320502011c04b00821f3401983610aca016c3be807d000e052c03a85970046037438281991d1a00fc0c087f30f4e183a01fc7cd00b601f4361801900661df401188d9047e01d43828e8d008200fc0b685950fae37840c480c2808300cc02d877d0022008a019c05b0efa01f400c800712b60aac0a586c300ea1f34067816f0616020c008871111c61c04381820f0a0e0fcc2b083651c52355c11f80f325c6158c0b68157006602240c58c37063e31a2019c0cf0066035c0208225010e2d845a480c10e3a12cc7ca408787b2062c52b85f7186e040c44940838f9a016c3be8019000e256c01f814b0b2e020c1f9854101861f440da808719fa17e43378c828107033c0b7805b0efa01f400c800712b60aac1f787e9041e033c0a084f9020a1d24013405b8f9a1e1404180cf00b602ba043c59702321992041c7850106195405e408385fe1f341b080190cb601f4003803f029601d40418cfd0ffe1f1c3dc8a3b047e16540c08b0f0b2e1eea041c7cd06c215943078219010310940cc407d8f9a039c00c80810276001c4ad83f707f22334041864f0cb613dc35e819900fa13949df40838f9a0064073800712b60fdc466814b00961b54004877d0cfe1b4c3538023002251e459186bd0f8e029c1928cfd19ca2c3c40086d081031f3400c814b00961b5407385650012165c003895b07ee0fe446685070d461df419f80e50d7a183c239807d0da2026a02bc0110d79012e00c83c0807f09643e6403585a63c2a011c7850dda02fc33f80070aa21f3400c820f04b2052c283895b085607a42d894f109f244cc9d18d7d0e4a176c01186c305560cfc1f981790626012a011c87107ee0fe42ca83550772428200cc037004600641508b15006a1b4c35190a2806b008c00c8011061e020400382af027e04f44fa803e8033008c0038035027e006415782ad007f13dc0ba40198a9604fc0a58023010200d43c286a3003200dc00486bd0da63ff43a280b70522)))) (q (q (ReplayFast.packedGroup 6 0x368c03884bf0a0e184c26c873d0b4200cca3681a7008611042cb8037006b00146d187990c2e00d40028da30c2e07d444a887f038207140ab82510afa429491783d6806b0f745ab4033800a4e7404c802b0046368c01685070b4212fc2cb8001002200cc0ab803507ba1d1c01b4035800a00b49ce802b0132141c2d080110066000401181571b4612fc2cb8071006a010e0c58037800a024a01ac0051b461d5c0e085050d7a21ec1f584348067001404c859300660fdc063403388ce164c1fc8ac080630014948402d800a4e7430d402b800a50d404c862101e9008e199932c803300144c54011800a0832003c08b010a009a002c035005600b42278023003200040a58031000a2ca459a80110c622bc45968a15167a0cc418f87c30d6a2bd457f4005805a00c401580230032000400380051a62027c0198766800b00ac0038619005a008c0088631000a221489f9507239630dc65e8331063e2fcc29f8c68800b00b400293d7186235ac68b4007805a10a4018800700460064000802b1a9e34cc31888331a8100c6015802d089e008c00c800102961ff44aa85ad015200cc3e8402d806600b467e8ced0022008c00c8001000a052c0b7810a805b001c6368023003200043fe84370fa202946d7858f19c9006600c814b161e00640a5802d183600b400c814b006e00c429040378032052c01183330a5e1482016cb85003300b40198ced062200dc003802d005605bc0c58047003236bc22e845922f233a200cc047000a00ac0c58043062200dc00c802d1c02224c44393d519a617dc6b5952703c2078c60c8c7d02ae02c4008841503d208b46278329178d011e0168437086633f40088c20808700cc1888037000e00b4015816f19c6057c4d18ceb0c2e36bc2ce83fb143d00ce00c85ff004500b60168831004600cc199802d008614bc0bb832d06b231c2019c033008700b4415860900220ce46204033805a00ac0a58309006200dc02782f280630c24002816f00460a84008852f06be1f7c01881a30066193c2a986e104c500ce00c814b02f20fcc4c7403180320c240028541017a0f02016c02b089e001469085f7006200b464e95271a7100c601588cb004605dc1508608805b001c0188429005600b469e818b1b5e34bc4718608805b05bc1848037006614bc21f85970bf600b201bc025004500c6409802b000a008c30482a1002205dc18a83a103b100ae01887dd005605bc01180f7066603fa018c03102de1e52018c03102de2e043ee802b02de008c31880fe806305bc0188757039e1e540088b49064645e45a640318eae05bc5d2801106722d2a015c14b02de2b72002c03702de2dac0288043006e001467e802b006a00c44098823057e064c6714031805601440218037000a33f421b816f000e011c0188051000a010c01b814b02e233b2023c03719c900ae01b8023000233fc011800100a2010c01b800519fa10dc2fc802b0dda052c0b7845d19da2f2c3f58ce5112625ac025400580460c9c01a87fd008600dc0b7800519ca33b45b5809f19fd0016023877b0009014619380228087052c5878037806e008c0a5802b0e2200040218978809706740114037808600dc5c24043806e010c0158711006a008c193816f170234b49eb8885227e541c69c404780561c4401a871702de008c184852f0b2e0ccc132802c8087010c141802302ee001c21480c30fa20294a838daf1126221c17e835f17760092021c283004605dc01b8309000210e41af8032806f0a0c0a5816f00461d5c01b8043008e012c3ca8177009f05c40c3404b80861d5c0a58520808f010c0a58047008600dc0118757050605bc9eb8885227e20c441585a502ee11ea023c8311671010e14180110086008c0bb8339186d010e0088037000e0ce42ce814b02de2bc42798b4a806f00dc0088035067230c201bc037008604fc292404380460d7c10c8100806f1d5c17940358b1e008a019c42902de2e0469693d5110a44fca8388f8806333c41158dae80570c440159232805f117c6f1402d82ca0b84261402b850604ec9704005803205cc002802b00323bcc003802d1e2e008c1af83330b2e05bc0a5802f07de00c4773805100fa0e34010854325660edc36f80a4806305bc0a580311a52057c596403183161422017c1791dce2bf41d4818b08e62ddc0b0879f15ad00b67798023066605bc120402b804600140158037000e3c5a015c02306660014016802b009612fc7e2803108b600bc010803302823b3c0b7806903464b8c34783f9216a236c6e3821f007e03f43a68634805f008c01884bf06be00bc46e805b1dcd00ce029944a805f008c25f8031012e00cc3e78fc51e160d7c199816f02764a340d18edd1dce0e7c126802f114d00ce01183331d9e05bc16781a325c642d402b8b9a8063008c25f8fc51e160ccc13982ab012e00c4767816f2a821402018c0230d9a12fc1ee818106be0ccc2cb816f02964a340d192e303b642d477383ef00860e8c1d482f5016500be33e85ba805b008c0eb81d501be35d2002c07102e605bc01a802d000a00ac023804f005e0fdc1cf805520820164018803280ab0fdc1cf807125c60ee485a806b006209fc019c0550046048c019406b87f2008c71e805300420bec35e8bfb0d820cfa029c27b1d5900be0118055024609cc15580972a3601fc42991e1005e) (q (ReplayFast.packedGroup 6 0x10202ac00500aa01143c480390e1a1c3c1e086d9033235fc289805e80ab001401c8136808b01ac00c806f00da1fec0ac805500b202042a880450072066404382970a263c92043c005026d0156002805901021544022806b007200641e18109013603b43c28097010e060402a405981320204035801900b204242834059800a02042a880450072006402c83e5026e06d437e86d9033202ec7ca409980da01bc3fd806b0032056404c409b82121cfa04cc311000a00e410681f900da01bc3fd806b05ba00640438785012b13fc0994087800a02042a88045007208343be80f1010e06d436e81990dfa02ec14b8f950db23c92043c005007208343be80f101021544022806d00120f0c38180ed010e0254157809715222b0c53080c11f2a12cc7664097852e3c9409a8ecc812b001404085510fca00e41e180ed00da0cfc022837312b603ec05c82971d990206036806f00d60b7401c85b701320014011806f0072083403585b7024e15940209461000a01b4011806f0072083403585b7024e1594020833f160a0fcc73585070efa0f0c00480ed12b60ab40ba406b86220014172830b0872180401c8023001205cc04486d9055e060c336813708ea2a6a02ac311000a18042cb803900462b1c55a8a6106c2238c07580451b462a942f4828f0b7a16fa01cc055000a0c4401c8207262216dc2b2802300b2010202ac03900d501063078ce48047008c04d806d012a0b7402a84d10622187c376804080ab025416e8023013601b40378055012e020404cc00500320262040c0050046026c0368055041a2c14040833f07e639ac4ad4097800a016404a809b00aa002415782ad0db20274283877d000a008c04d806d00aa08340ba8b051cd60cfc04b409d800a0b74011809b00da01bc02a8063018a0266106811509fe026204ac0050136015400483f102e60ab436c81970c3601641d7866b20be0252011c311000a026c03780550a7a00242db80450c020fc40b98db50bce0abc15686d90976060c011805a81370014014853d078201542f3814502c2057c0028059041a045439e873715fe154c0da409986221feca54897e80ab14f402a806b86220014300868d00560f0c22282b10782390c1bb8641294618fc1fe8e0680ab016402a8a9f012d015602a8c210a7a01ac1908c57012e0c4415882e5058a16da04bc4250c6901560358337012e0154620409780d60cac22a82bd292e1094256409589ee148a049c2670b5d023e02892c6811b0a0c1ae4089898212d2043c6590875020e141810e80ff519c004407da102002203cc2a113a101d60048bfa80e70a843ac406f8d920022036c6c3001101663a0918f000a0c444cc93110002016401c85b70a0e44cc00487d3033636f406d80aa80d7001436e9403000a00e45618425158d00e6002806d0d320d84022824b0b2e01ac103806f231e459c3e1803903324d143588241069e246448d88fd1106063c0e285130f7d00e6002806d0d32074401c406f800a01b434c81d100de00e6069803880df0014036869906c20114125806b040e01bc25b86fd1e4901be00286fd0e6608da036c31103a20d32035c55106220ac4172807103a201ac346803980720f02035c005052e2b2c03882070dba459c0d18a6902d9016e00280b880b3001426e4057984201564138c3e80a726b491140518d9a0022027c1d70fdd012e2cb815f0a9a1e742a181791b75010e17782970b2e0cec57885f70e0e1094439403789d2323a019c965004e24f42079264805b14d419985b107821a8c268861f0782188c2e44015805a34c2009c2b103a2206c2714009802a18dc00a87450a0e001400a8037230a045c08e8043041a005415e83c3006600243a282b10692007c1fb8987134a4f2c0098785275a008a021d2c7002900de00a87450f0e00543a28507000a00cc00a811f006e36f40a386dc806f0014015820c806b0ac40f64033802a1d143354015802a2664002815b00660f0c36e402d8b5a3392011ca6b0e4d00860028ab514c21fb45634015806600541418864802b00d43a0802d0d7a00140298031006a1d0401b802d0046008489c95210096005434186d30666010a025c0052a42498c13480439b6a1b7400280790472062c5314021800a00d43a0805320be00c40048033005a008c021801505d2296401083f925a61b7437e8af3066628ec3f189250511010e0028033006a1d04029905f108a08342208019006246bc2cb8037005a008c34189b30da60ccc6da804f00aa4b4ca2582d91d26015c1ee92270772014403780f3008600140254057800a0c448528e8323b2066436e84e509fe0554377827d1e1d015600286830882119c3d8835113de4ed4492839a80a7008c1e0405194b21ec49fc823b1fc2377a01ac005062200d4988404f800a0fdc2be87e5034601cc03c8516806b00d43c3404b809a298a021c0790db900d600280430a0e00440198441062202ac034851d005a0ccc6da8597000200dc02386bd00f2298c0c58034808f001436e4043806600dc3c386d30e1e1e1201bc0230e7a010c01b87868087008ca144037800a0c4435285030a0e02ac2ed838f01ce05ca019c00514e500b600283c314e500ae00c8038804700141888099273a00b491985070e7a008c1e1833f034e0fe40634023800a0264000939d062200b4919802b0046) (ReplayFast.packedGroup 6 0x48b40d09477001209844bf400b800a15e2003c00700160014058802300021b740da80bb0c5a18d2005c0050622001c0058db5000608340fc818100460094000800d251a1b740da81c900d6057c0ef888910fe04ac0e0400d8622002c0018023004a0144004800d034a05248e88c8702f201241f782b8801b001c0028003041a07e40118001036a00340af800e801b0c440118001004a0052005c005000608340fc86210045001e188800528c2000c0118631124a0f0c0768025000e016c00591d1001a003c00283c301da004c011805108ea3e32009c03b0046002413987570a3e19c449c91690912057c0b083fd15fd003e0118051001209cc3ab8f451eb23d5c28f893723c203247aa400d800a44a455a400b800a008c0018631000e2494a3083c301da0c4400280230012022c005800d000600940288a4f05720b54119896d01f63d4a003c311000a0f7400180230c6251843008597124a0f0c0768181004a0024003808b149e0082003c311000a08340038003004618c44929461078603b40128051135a009c93287f50542101c05681fd0c39001e00181fb00320f0c3fa801d001e005c0c883f30c9e10fc38082c713bd000e1888005000e000c00b800f003a0104011807f0dda02fc0288bdf0f0e00e416e8029004a023c39e8013005e00cc01a820d0622008c000867724f2206c03040358046014400489e71c8a4fea019c311005e00a4011802500fe000c00380510f0e1cf4009800100120fbc01f402f86220014011802500fe000c00380510f0e1cf4009808f002e003c00e86ed017e2f7c0148001001205e4393802f1f5e25fc46c8687058e00cc2ee8153006a4fec33b820c806b001410684471c2e0fca019c311004601fc02887870006009400381790e7a004c393802f12fe023c004933707e6279a017c12528ed004e19f870302f214e48ce4007862200140208023004a000c00b801d00a200e42cb80290002081c1258007078635ec22294f70f3a119c01a8157011e0f04038801307ba1d1c0e38b7710fa14b4487854d0bde2b0c617833716c1004e0028157040e165c011800100b21d1c5324007800a081c0018017003a00e40118001000e023c0098121006a011c00dc2070046293c02e857a800f001c009c0050012010400194f704c2081c969802300a21e1c047897f007a14e499b4007804601441e08311000a000c00b801d006a0fcc1ee80290496081c020802300fe00e42cb80250002002403882a30026041c003802f2975004e103802300020024051844108ce055c3a381c716ee18f45ba887d0bde4e42003c0290496081c020802300fe00e42cb80010012041c2d9810d0099000e01180510012000c26c80070781000e3098311000a00cc103801b000601b4020802300fe1bb405f805117be1e1c01c82dd00520094000800909fe46dc54c80570e7a0f04009804507aa0f5c2cc8413053e119c2f28ec70a761e441ca404580120fbc151817b093500ce00280230082006c0768009008a021404580330419011601180510781006e18880050006008c03f86ed017e01443c3803905ba00a40128009008a083493c846109fe015c027801b0bca49141ea83db05460f02027c041004601444a383c0808b000c011807f00a200240228ddf05c60bc2022c311088200241308003004601445ef878700fe00a4012800108ce011402a804f02ce1aa43ed822d19a10116002844108ce055c1038029078636d4004800300da00e42cb80230002097402f83dd0089017e18880050882119c10383c300da00e401180250002017c76380590af6011a02fc02300a200246ee9091045a1baa02cc0050046017412780fa80ab1104011805100120f5c1f7804f08ce12142168dde809f008c0288009026205ea026c05508cd000e188806d004600a4012800100060f0c01e8207007f00fc02c8204807f00140148db5004600043f2803f031a378201ec029004600043f2803d048200fe00280230002017c7de9067025e1b7201ec005004600040148db508ca2db419580a6800700140368041004601fc0288bdf0f0e00e42cb80290012000c6da8bc329d24fec1ee803d056a01c4045800709b2184c079893d009a008c0008236807b008c028803c800701b401180510f0e000c01ec36b0781000e002804100460144036800100521f9400482730eae013c6d1846b040e07fc076806f07e60d8c19f803f0d160f04001803d019a016c249406f800a01040278023000201b4235820701da014400482b717aa0214019404f8622008c03f806d00a21e1c01c82dd005200940378ff7000a0c443fa86ed017e008c0288009041a35ec222807707560acc15b87ad06fe001c29d804e80ef11146bd87f507e60df442c84211eda18fa037c31100460094028878700da01fc38587f50dda02fc5ef803905ba00a40048e5109fe0f0402b808b084241e421f864a808301b4011807f0e2201f4020406d811e008a035c0230002005202fc02300a21d5c03b4059800a368c011800104122db42d6822113f5015e18884191b7d01560ab80458e8e08da020c0050046000436e80a70642015c620403980460144260402986ce008e188801900d60b7402287870f12008c3fa870b012a001402280290072008c1068b0507fa019a011c005008a008c01c820d00aa00a42b28551024e))) (q (ReplayFast.packedGroup 5 0x13431684d10666546400180db0782038c0164003866618b400180550781000e31684d1050600f406880db2a3100060018023066600741038027005211146bd8685006201dc01981810312000415883c1008201840318647111900ce22282b106660f04109806500c100c61998027119a014475487090aa6019a014c0230666003c0cc842500b5009e02f802b0089007601183330022007408a806b0781007600380230092004403c833300b201740198399007e010c41580271a4d001e0238005a2f20022001c0230666003c00281d1040e46a4014807d119a01ec001805700de01640c4823d00a50016011801d0666003c2d7804f00620174002803300d20664039864f006e001a034c03300b2003c2138689084a2ca464a80270c9e3e843798e1c8067003c019403180b2003c32d80310067002c212801a80631d6c3b48f3900d63cd200ec009003a45e42ab8030805346a4023401d80460ccc2c08069006601b40148059009e01d403482dd03f204e426c801c80eb22446bc406d823e45e4018c04723520042014c04d0119008e01186430c4207e4018402380da0222007c551007600248bc804711c6012422180730c3a1c643d5874b1b0a01dc0078017004600540148b5500fe01d2007c049001a1d940078cff120a2f3c03fd47b0001010e60d8012806b06ec3fa85ed24c614ec0498034800f010c0034001800205f203ec0010f2901ee00082f880ef00040744005800a179a037c005070d01b6000858a80d700043cb4061800a0dda02fc0010b91017600286d880b70004197405980020da400340578002126202ac00503ed014e000807a80a30004123404f852e001a026c0010789012600380010c05011e0008608808b00047d5404186224b2201fce85000d00f61888aa2807700146d1403990c6001a01ac005297500ce00280c4805f0c448ec402d800a0242014c33d000d009e05d8006804b1464003402380023532010c00501d900760028120803700046964017800233e200ac0011939004e0008b32801f0d04003400d8686001a005c0011a410026000800505b5001e0028ab5000200140038ad522f20b6a003c001000a1832001c0050b6e1344041951904ee4e64016400180da00140018023000e0ac40bb89250b5e0c440028007004600040058207046e1e6415881771b46289444a887f0dba0b9400189250302003c00485930b2e006c8a68a4e80130c4400780070016008c10382b102ee000c0d1802500a20034004400f800e008c10382b102ee000c02880528017008c1588177040e000c02883c30d1a1114005805308cd003600583a500fe1e1c3938485135a) (q (ReplayFast.packedGroup 3 0x5a42cb803b0032000c1038d7b001600ac004800500ee062ca83889510fe0f0403884750389002e15084d109ea00bc01a4009800200ec0038003040e2dac0c5801700321fd466c802500120124103803b22f2007c8a387e5034620848334003800200ec00382a102d2003c0018b0f19ca005c29685f3001600fc66c81df004a222448888c100961e741f080208017002c0034003800e000c005c8ed0091000e001800d0015000e001800d0025000e00382a102d20044000803b0b2e003c01c8429111221fc00491790aae060414780031056046c4148ca28007003c00d88810029000601183330002000c03585b08007) (ReplayFast.packedGroup 0 0x3c00080070542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40427 : (runProg 6 (evenMask 217) (s40427,get4 s40427 0) p40427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h34 h60 h64 h76 h80 h88 h96 h98 h99 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3171 64),Z7213,(R u1 Z3 1)⟩,⟨Z767,(R Z4516 u96 96),Z767,Z767⟩,⟨(R u29 Z1483 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6242,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z173,Z3437,Z7499,Z173⟩,⟨(R u24 Z996 24),(R (R Z4796 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u34 Z1730 34),(R Z5603 u96 96),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u113 Z2550 113),(R Z6586 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z3675,(R (R Z7771 u99 99) u104 104),Z328⟩,⟨Z1174,Z5126,Z1174,Z1174⟩,⟨(R u103 Z2023 103),(R Z5752 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2762,(R Z6798 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,⟨Z1343,(R (R Z5307 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6963 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3263,(R Z7267 u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1499 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),Z6358,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z218,Z3495,(R Z7541 u104 104),Z218⟩,⟨Z1019,Z4825,Z1019,Z1019⟩,⟨(R u34 Z1821 34),(R (R Z5650 u60 60) u124 124),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2600,Z6630,Z2600,Z2600⟩⟩,⟨⟨Z347,Z3737,(R Z7804 u104 104),Z347⟩,⟨(R u24 Z1204 24),Z5164,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2052 u39 39),(R (R Z5811 u60 60) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2783,Z6836,Z2783,Z2783⟩⟩,⟨⟨(R Z560 u76 76),Z4128,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1368,Z5330,Z1368,Z1368⟩,⟨(R u12 Z2249 12),Z6050,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2956,(R Z7011 u104 104),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R Z7324 u104 104),(R u65 Z63 65)⟩,⟨Z931,(R (R Z4710 u60 60) u124 124),Z931,Z931⟩,⟨(R u93 Z1534 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3564,(R (R Z7597 u99 99) u104 104),Z267⟩,⟨(R u93 Z1077 93),Z4872,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u104 104),(R (R Z5699 u60 60) u124 124),(R (R (R Z1865 u98 98) u99 99) u104 104),(R (R (R Z1865 u98 98) u99 99) u104 104)⟩,⟨Z2660,Z6684,Z2660,Z2660⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3800,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1220 24),Z5198,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u34 Z2144 34),(R (R Z5861 u60 60) u124 124),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u103 Z2821 103),Z6875,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4276,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1396,(R (R Z5360 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z6106,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u124 124),Z7084,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R Z7371 u104 104),(R u1 Z104 1)⟩,⟨Z972,(R (R Z4765 u60 60) u124 124),Z972,Z972⟩,⟨(R u93 Z1591 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6514,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z291,Z3613,(R Z7701 u99 99),Z291⟩,⟨Z1139,Z5073,Z1139,Z1139⟩,⟨(R u34 Z1931 34),(R Z5733 u96 96),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2708 113),Z6748,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3856,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1304,(R Z5259 u96 96),Z1304,Z1304⟩,⟨Z2185,Z5974,Z2185,Z2185⟩,⟨(R u24 Z2847 24),Z6921,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z694 u16 16),Z4384,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1416 12),Z5383,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6156,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3046 u124 124),(R Z7138 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z3205 u128 128),(R Z7239 u99 99),(R (R u1 Z18 1) u33 33)⟩,⟨(R u80 Z812 80),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1487 93),Z5430,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R Z6258 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z180,Z3454,Z7516,Z180⟩,⟨(R u24 Z1000 24),(R Z4802 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5610,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2557 113),(R Z6594 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3690,(R Z7776 u99 99),Z332⟩,⟨Z1191,(R Z5141 u96 96),Z1191,Z1191⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5771 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2769,(R Z6809 u99 99),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z518 12),(R Z4006 u96 96),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1347,(R (R Z5311 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2231,Z6016,Z2231,Z2231⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6984 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3272 64),Z7307,Z35⟩,⟨Z907,(R (R Z4612 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1503 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6372 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,Z7546,(R u65 Z232 65)⟩,⟨Z1029,(R (R Z4846 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1825,(R Z5658 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3758,(R Z7810 u104 104),Z357⟩,⟨(R u24 Z1208 24),(R (R Z5175 u60 60) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2056,(R (R Z5840 u60 60) u124 124),Z2056,Z2056⟩,⟨Z2787,(R Z6850 u99 99),Z2787,Z2787⟩⟩,⟨⟨Z564,Z4162,Z564,Z564⟩,⟨Z1381,(R (R Z5337 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u12 Z2260 12),(R Z6068 u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2970 u60 60),Z7017,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,(R Z7345 u104 104),(R u65 Z69 65)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R u49 Z2499 49),Z6434,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z275,Z3575,(R Z7603 u99 99),Z275⟩,⟨Z1095,Z4890,Z1095,Z1095⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5708 u96 96),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2667,Z6717,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1226 24),(R Z5211 u96 96),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u34 Z2153 34),(R (R Z5867 u60 60) u124 124),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2828,Z6890,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4292,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1403,(R Z5367 u96 96),Z1403,Z1403⟩,⟨(R u109 Z2313 109),Z6116,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,Z7089,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,Z7378,(R u65 Z125 65)⟩,⟨Z983,Z4772,Z983,Z983⟩,⟨(R u93 Z1595 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),Z6520,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z295,Z3635,(R Z7706 u104 104),Z295⟩,⟨(R Z1144 u88 88),Z5079,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,(R Z5737 u96 96),Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6757,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z3873,Z492,Z492⟩,⟨Z1316,(R Z5264 u96 96),Z1316,Z1316⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨(R u64 Z2851 64),Z6926,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4410 u60 60) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u12 Z1427 12),Z5389,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2331 45),Z6191,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3050 u124 124),(R Z7147 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3209,Z7243,(R u65 Z22 65)⟩,⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4553,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1491 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6270,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3460,(R (R Z7531 u99 99) u104 104),(R Z189 u76 76)⟩,⟨Z1004,(R (R Z4810 u60 60) u124 124),Z1004,Z1004⟩,⟨(R (R Z1786 u33 33) u39 39),Z5623,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2578 49),(R Z6608 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3710,(R Z7784 u99 99),(R u103 Z336 103)⟩,⟨(R Z1195 u88 88),(R Z5146 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2042,(R (R Z5786 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2774,Z6814,Z2774,Z2774⟩⟩,⟨⟨Z550,Z4016,Z550,Z550⟩,⟨Z1353,Z5317,Z1353,Z1353⟩,⟨(R Z2239 u99 99),Z6024,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2927 113),Z6989,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u64 Z3279 64),Z7313,(R u34 (R u1 Z39 1) 34)⟩,⟨Z922,(R (R Z4682 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1507 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2443 64),Z6382,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z247,Z3527,Z7555,Z247⟩,⟨(R Z1036 u88 88),(R Z4854 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u34 Z1830 34),Z5674,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2628,Z6666,Z2628,Z2628⟩⟩,⟨⟨(R u24 Z365 24),Z3767,Z7846,(R u24 Z365 24)⟩,⟨(R u24 Z1212 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2115 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2811 u39 39),(R Z6854 u99 99),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4209 u96 96),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1388,Z5342,Z1388,Z1388⟩,⟨Z2279,Z6078,Z2279,Z2279⟩,⟨Z2989,Z7039,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,Z7349,(R u1 Z90 1)⟩,⟨Z959,(R (R Z4726 u60 60) u124 124),Z959,Z959⟩,⟨(R u29 Z1557 29),(R Z5536 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z6498 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z3585,(R Z7608 u104 104),Z282⟩,⟨(R u24 Z1108 24),Z4899,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5716 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2676 u124 124),Z6726,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1267 29),(R Z5236 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2166,Z5902,Z2166,Z2166⟩,⟨(R u103 Z2832 103),Z6903,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1407,Z5373,Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R Z6134 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3025,(R Z7099 u104 104),Z3025,Z3025⟩⟩⟩,⟨⟨⟨Z141,Z3390,Z7388,Z141⟩,⟨Z988,(R (R Z4781 u60 60) u124 124),Z988,Z988⟩,⟨(R u64 Z1619 64),(R (R Z5584 u60 60) u124 124),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R (R Z6571 u99 99) u104 104),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z299,Z3642,(R Z7710 u104 104),Z299⟩,⟨Z1148,(R (R Z5099 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1948,(R Z5742 u96 96),Z1948,Z1948⟩,⟨Z2742,(R Z6770 u99 99),Z2742,Z2742⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨Z1323,(R (R Z5274 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2206,(R Z5996 u99 99),Z2206,Z2206⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z6950 u99 99),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4442,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5402,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2335 45),(R Z6204 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7180 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3258 u128 128),(R Z7258 u99 99),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5457 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),Z6280,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3488,(R Z7536 u99 99),(R Z193 u76 76)⟩,⟨(R u24 Z1008 24),Z4816,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5642,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2588 49),(R Z6618 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3721,(R Z7797 u104 104),Z343⟩,⟨(R Z1199 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2046,Z5800,Z2046,Z2046⟩,⟨Z2778,Z6832,Z2778,Z2778⟩⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,⟨Z1357,Z5323,Z1357,Z1357⟩,⟨Z2243,Z6036,Z2243,Z2243⟩,⟨(R u113 Z2939 113),(R Z7003 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R Z3289 u60 60) 64),Z7317,(R u1 Z43 1)⟩,⟨Z926,(R (R Z4698 u60 60) u124 124),Z926,Z926⟩,⟨Z1526,(R (R Z5500 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u80 Z2474 80),(R Z6414 u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z261,Z3546,Z7582,Z261⟩,⟨(R Z1041 u88 88),Z4859,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u34 Z1834 34),Z5693,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2651,Z6680,Z2651,Z2651⟩⟩,⟨⟨Z380,Z3794,Z380,Z380⟩,⟨(R u24 Z1216 24),Z5192,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2128 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,(R Z6859 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4244 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1392,(R Z5352 u96 96),Z1392,Z1392⟩,⟨(R (R Z2293 u76 76) u124 124),Z6086,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),Z7057,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,(R Z7364 u99 99),(R u1 Z100 1)⟩,⟨Z968,Z4755,Z968,Z968⟩,⟨(R u29 Z1567 29),(R Z5541 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z6503 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z287,Z3594,(R (R Z7697 u99 99) u104 104),Z287⟩,⟨Z1127,(R Z5062 u96 96),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z6737,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3848,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1287 93),Z5249,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,Z5960,Z2178,Z2178⟩,⟨Z2841,Z6911,Z2841,Z2841⟩⟩,⟨⟨Z671,Z4354,Z671,Z671⟩,⟨Z1411,Z5378,Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6146,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,Z7122,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3417,(R Z7493 u104 104),(R u12 Z158 12)⟩,⟨Z992,Z4789,Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5598 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6578 u99 99),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3649,Z7724,(R Z322 u39 39)⟩,⟨(R u24 Z1155 24),Z5117,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1974 u104 104),(R (R (R Z5747 u60 60) u96 96) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2754,Z6777,Z2754,Z2754⟩⟩,⟨⟨(R Z508 u76 76),Z3885,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1333,Z5298,Z1333,Z1333⟩,⟨Z2212,(R Z6000 u104 104),Z2212,Z2212⟩,⟨(R u24 Z2859 24),Z6954,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z755 80),Z4476,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z5409 u60 60) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2339 45),Z6214,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7206 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3183,Z7216,(R u1 Z4 1)⟩,⟨Z776,(R Z4538 u96 96),Z776,Z776⟩,⟨(R u93 Z1484 93),(R Z5420 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6244,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z174,Z3439,(R Z7513 u99 99),Z174⟩,⟨Z997,Z4797,Z997,Z997⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2552 113),(R Z6588 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z3677,(R (R Z7772 u99 99) u104 104),Z329⟩,⟨Z1186,(R (R Z5135 u60 60) u124 124),Z1186,Z1186⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5757,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2763,Z6800,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z513 12),Z3990,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1344,Z5308,Z1344,Z1344⟩,⟨Z2221,Z6010,Z2221,Z2221⟩,⟨(R (R Z2889 u88 88) u104 104),Z6965,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3266 64),(R Z7270 u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4588,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5462 u96 96),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6366 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R Z7542 u104 104),(R u65 Z221 65)⟩,⟨Z1023,Z4831,Z1023,Z1023⟩,⟨(R u34 Z1822 34),(R (R Z5651 u60 60) u124 124),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2602 113),Z6636,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3738,(R Z7805 u104 104),Z353⟩,⟨(R u24 Z1205 24),Z5172,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2053 u39 39),Z5812,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2784,Z6837,Z2784,Z2784⟩⟩,⟨⟨(R Z561 u76 76),Z4138,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1369,Z5333,Z1369,Z1369⟩,⟨(R u12 Z2251 12),Z6052,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2965,(R Z7012 u104 104),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z7327,(R u65 Z64 65)⟩,⟨Z932,(R (R Z4712 u60 60) u124 124),Z932,Z932⟩,⟨(R u93 Z1535 93),Z5516,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z6428,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z268,Z3566,(R Z7598 u99 99),Z268⟩,⟨(R u93 Z1082 93),(R (R Z4873 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u104 104),(R (R Z5702 u60 60) u124 124),(R (R (R Z1866 u98 98) u99 99) u104 104),(R (R (R Z1866 u98 98) u99 99) u104 104)⟩,⟨Z2661,Z6696,Z2661,Z2661⟩⟩,⟨⟨Z406,Z3808,Z406,Z406⟩,⟨(R u24 Z1221 24),Z5201,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2148,Z5862,Z2148,Z2148⟩,⟨Z2822,Z6876,Z2822,Z2822⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4277,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1400,(R Z5363 u96 96),Z1400,Z1400⟩,⟨(R u45 Z2302 45),Z6113,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R Z7086 u99 99),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R Z7372 u104 104),(R u65 Z115 65)⟩,⟨Z979,Z4768,Z979,Z979⟩,⟨(R u93 Z1592 93),Z5571,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6515,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,Z3620,(R Z7702 u99 99),Z292⟩,⟨Z1140,Z5074,Z1140,Z1140⟩,⟨(R u34 Z1935 34),(R Z5734 u96 96),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2713 113),Z6753,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1307,(R Z5261 u96 96),Z1307,Z1307⟩,⟨(R Z2187 u98 98),Z5977,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2848 64),(R Z6923 u99 99),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4388,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u12 Z1419 12),Z5386,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z6160,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u124 124),(R Z7139 u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3206 u128 128),(R Z7240 u104 104),(R u65 Z19 65)⟩,⟨(R u80 Z818 80),(R Z4548 u96 96),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1488 93),(R Z5432 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R Z6260 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z183,Z3455,Z7517,Z183⟩,⟨(R u24 Z1001 24),Z4803,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5614 u60 60) u124 124),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2575,(R Z6596 u99 99),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z333 103),Z3691,(R Z7777 u99 99),(R u103 Z333 103)⟩,⟨Z1192,(R Z5142 u96 96),Z1192,Z1192⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5776 u60 60) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2771,(R Z6810 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z519 12),Z4010,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1348,Z5312,Z1348,Z1348⟩,⟨(R Z2236 u99 99),Z6018,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2893,Z6985,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3273 64),Z7309,(R u1 Z36 1)⟩,⟨Z908,(R (R Z4662 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1504 29),Z5474,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6377,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,Z7547,(R u65 Z233 65)⟩,⟨Z1030,(R Z4849 u96 96),Z1030,Z1030⟩,⟨Z1826,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z6660,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3759,Z7825,(R u24 Z359 24)⟩,⟨(R u24 Z1209 24),Z5177,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2083,(R (R Z5844 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2796,(R Z6851 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4178 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1383,Z5338,Z1383,Z1383⟩,⟨Z2269,(R Z6070 u104 104),Z2269,Z2269⟩,⟨Z2978,Z7022,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3327,Z7346,(R Z87 u98 98)⟩,⟨Z941,(R (R Z4721 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1554 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6436,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z276,Z3578,(R Z7605 u104 104),Z276⟩,⟨(R u24 Z1096 24),(R (R Z4891 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1871,(R Z5711 u96 96),Z1871,Z1871⟩,⟨Z2670,Z6720,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1227 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u34 Z2156 34),(R (R Z5869 u60 60) u124 124),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u103 Z2829 103),(R Z6893 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4302 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1404,(R Z5368 u96 96),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z6118,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3017,Z7092,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3384,Z7379,(R u65 Z126 65)⟩,⟨Z984,(R Z4773 u96 96),Z984,Z984⟩,⟨(R Z1604 u96 96),Z5577,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2522,Z6524,Z2522,Z2522⟩⟩,⟨⟨Z296,Z3637,(R Z7707 u104 104),Z296⟩,⟨(R Z1145 u88 88),Z5081,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u34 Z1941 34),(R Z5739 u96 96),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2731,Z6759,Z2731,Z2731⟩⟩,⟨⟨Z495,Z3874,Z495,Z495⟩,⟨Z1319,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1319,Z1319⟩,⟨Z2199,Z5986,Z2199,Z2199⟩,⟨Z2852,Z6930,Z2852,Z2852⟩⟩,⟨⟨Z715,(R (R Z4412 u60 60) u124 124),Z715,Z715⟩,⟨(R u12 Z1430 12),Z5399,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2332 45),(R Z6198 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,Z7165,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,Z7244,(R u65 Z23 65)⟩,⟨(R (R u80 (R Z828 u76 76) 80) u96 96),Z4556,(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6272,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z190,Z3462,(R Z7532 u99 99),Z190⟩,⟨Z1005,Z4811,Z1005,Z1005⟩,⟨(R (R Z1787 u33 33) u39 39),Z5632,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2579 49),(R Z6610 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3715,(R Z7785 u99 99),Z340⟩,⟨(R Z1196 u88 88),(R Z5147 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2043,(R (R Z5787 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2775,Z6816,Z2775,Z2775⟩⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,⟨Z1354,Z5318,Z1354,Z1354⟩,⟨(R Z2240 u99 99),Z6030,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2928 113),Z6990,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3280 64),Z7314,(R u1 Z40 1)⟩,⟨Z923,(R (R Z4684 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1508 29),Z5493,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u64 Z2452 64),Z6386,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z251,Z3531,Z7559,Z251⟩,⟨(R Z1037 u88 88),(R Z4855 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u34 Z1831 34),Z5678,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2647,Z6668,Z2647,Z2647⟩⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨(R u24 Z1213 24),(R (R Z5187 u60 60) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2116 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2812 u39 39),(R Z6856 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u12 Z574 12),Z4216,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1389,Z5343,Z1389,Z1389⟩,⟨(R Z2290 u76 76),Z6080,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2990,Z7042,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z7350,(R u1 Z91 1)⟩,⟨Z960,(R (R Z4728 u60 60) u124 124),Z960,Z960⟩,⟨(R u29 Z1564 29),(R Z5537 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z6500 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z284,Z3589,(R Z7610 u104 104),Z284⟩,⟨(R u24 Z1111 24),(R (R Z4901 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1905 109),(R Z5718 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2678 u124 124),Z6732,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1278,(R (R Z5244 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2172,Z5954,Z2172,Z2172⟩,⟨(R u103 Z2833 103),Z6906,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4326 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1408,Z5375,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R Z6136 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,(R Z7119 u99 99),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3401,Z7390,(R u12 Z146 12)⟩,⟨Z989,Z4784,Z989,Z989⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z5585 u60 60) u124 124),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u49 Z2526 49),(R (R Z6572 u99 99) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3644,Z7713,Z300⟩,⟨(R u24 Z1149 24),Z5100,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5743 u96 96),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2748,(R Z6771 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z505,Z3880,Z505,Z505⟩,⟨Z1327,Z5279,Z1327,Z1327⟩,⟨Z2207,(R Z5997 u104 104),Z2207,Z2207⟩,⟨(R u24 Z2856 24),(R Z6951 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4458 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5405 u60 60) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2336 45),Z6207,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7181,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3259 u128 128),(R Z7259 u99 99),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4576,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5458 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6284,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z194,Z3489,(R Z7537 u99 99),Z194⟩,⟨Z1009,Z4821,Z1009,Z1009⟩,⟨Z1818,(R (R Z5644 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z6620 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3724,(R Z7798 u104 104),(R u103 Z344 103)⟩,⟨Z1200,Z5158,Z1200,Z1200⟩,⟨Z2049,Z5801,Z2049,Z2049⟩,⟨Z2780,Z6833,Z2780,Z2780⟩⟩,⟨⟨Z557,(R (R Z4038 u60 60) u124 124),Z557,Z557⟩,⟨Z1358,(R (R Z5324 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2244,Z6038,Z2244,Z2244⟩,⟨Z2942,(R Z7004 u99 99),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u64 (R Z3290 u60 60) 64),Z7318,(R u34 (R u1 Z44 1) 34)⟩,⟨Z927,(R (R Z4700 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1531 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6416 u99 99),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z262,Z3547,Z7583,Z262⟩,⟨(R u29 Z1044 29),Z4862,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5694,Z1837,Z1837⟩,⟨(R Z2652 u60 60),Z6681,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u80 Z381 80),Z3795,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u24 Z1217 24),Z5193,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2133,Z5858,Z2133,Z2133⟩,⟨Z2818,(R Z6860 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z581 12),Z4254,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1393,Z5353,Z1393,Z1393⟩,⟨(R (R Z2294 u76 76) u124 124),Z6088,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),(R Z7060 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,(R Z7365 u99 99),(R u1 Z101 1)⟩,⟨Z969,Z4756,Z969,Z969⟩,⟨(R u29 Z1568 29),Z5544,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R Z6504 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z288,Z3595,(R Z7698 u99 99),Z288⟩,⟨Z1128,Z5067,Z1128,Z1128⟩,⟨Z1924,(R Z5723 u96 96),Z1924,Z1924⟩,⟨(R u49 Z2688 49),(R Z6739 u99 99),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z466,Z3849,Z466,Z466⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2181,Z5962,Z2181,Z2181⟩,⟨(R u64 Z2842 64),Z6912,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z688,(R (R Z4358 u60 60) u124 124),Z688,Z688⟩,⟨Z1412,(R (R Z5379 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6148,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z7125,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3432,Z7494,(R u12 Z159 12)⟩,⟨Z993,Z4790,Z993,Z993⟩,⟨(R u34 Z1723 34),(R Z5599 u96 96),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2531 49),(R Z6580 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3651,Z7725,(R Z323 u39 39)⟩,⟨(R u24 Z1156 24),Z5118,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1975 u98 98),(R Z5748 u96 96),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2756,Z6793,Z2756,Z2756⟩⟩,⟨⟨(R Z509 u76 76),Z3889,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1335,Z5299,Z1335,Z1335⟩,⟨Z2213,Z6002,Z2213,Z2213⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6955,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4500,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1468 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z6216,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7207 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3201,(R Z7219 u104 104),(R u1 Z8 1)⟩,⟨(R u80 Z805 80),(R Z4540 u96 96),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1485 93),Z5426,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6251,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z177,Z3451,(R Z7514 u104 104),Z177⟩,⟨Z998,Z4799,Z998,Z998⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5607 u96 96),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2553 113),(R Z6590 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3679,(R (R Z7773 u99 99) u104 104),(R u103 Z330 103)⟩,⟨Z1187,(R Z5138 u96 96),Z1187,Z1187⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5758 u60 60) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2764,Z6801,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z515 12),Z3994,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1345,Z5309,Z1345,Z1345⟩,⟨Z2222,Z6012,Z2222,Z2222⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6966,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3267 64),Z7284,(R u65 Z32 65)⟩,⟨Z883,Z4608,Z883,Z883⟩,⟨(R u29 Z1501 29),(R Z5463 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R Z6368 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R Z7543 u104 104),(R u65 Z226 65)⟩,⟨Z1024,(R (R Z4835 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1823,(R Z5654 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2603 113),Z6644,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3741,(R Z7806 u104 104),Z354⟩,⟨(R u24 Z1206 24),Z5173,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2054 u39 39),(R (R Z5814 u60 60) u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2785,(R (R Z6848 u99 99) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z562 u76 76),Z4149,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1370,Z5335,Z1370,Z1370⟩,⟨(R u12 Z2255 12),Z6058,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2966,(R Z7013 u104 104),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,Z7330,(R u65 Z66 65)⟩,⟨Z933,Z4716,Z933,Z933⟩,⟨(R u93 Z1536 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),Z6430,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z269,Z3572,(R Z7599 u99 99),Z269⟩,⟨(R u93 Z1083 93),Z4874,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R Z5705 u60 60) u124 124),(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,⟨Z2664,Z6704,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z408 1),Z3809,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1222 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u34 Z2150 34),(R (R Z5863 u60 60) u124 124),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u103 Z2823 103),Z6884,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4280,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1401,(R Z5364 u96 96),Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3011,(R Z7087 u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R Z7373 u104 104),(R u65 Z116 65)⟩,⟨Z980,Z4769,Z980,Z980⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,Z3632,(R Z7703 u99 99),Z293⟩,⟨(R Z1142 u88 88),Z5075,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u34 Z1936 34),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2714 113),(R Z6755 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,⟨Z1309,(R Z5262 u96 96),Z1309,Z1309⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u64 (R u24 Z2849 24) 64),(R Z6924 u104 104),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4396,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1421 12),(R (R Z5387 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2328 109),Z6164,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3048 u124 124),(R Z7140 u99 99),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3207 u128 128),Z7241,(R u65 Z20 65)⟩,⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R Z4550 u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u93 Z1489 93),Z5436,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),(R Z6262 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z186,Z3456,Z7518,Z186⟩,⟨(R u24 Z1002 24),Z4804,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1773,Z5618,Z1773,Z1773⟩,⟨(R u49 Z2576 49),(R Z6604 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z334,Z3696,(R Z7779 u99 99),Z334⟩,⟨Z1193,(R Z5144 u96 96),Z1193,Z1193⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5780 u60 60) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2772,Z6812,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z522 12),Z4012,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1349,Z5313,Z1349,Z1349⟩,⟨(R Z2237 u99 99),Z6020,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u49 Z2895 49),Z6986,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3274 64),(R Z7311 u99 99),(R u1 Z37 1)⟩,⟨Z920,Z4668,Z920,Z920⟩,⟨(R u29 Z1505 29),Z5475,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6378,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3505,Z7548,(R u65 Z239 65)⟩,⟨Z1031,(R Z4850 u96 96),Z1031,Z1031⟩,⟨Z1828,(R Z5662 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6662,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z3763,Z7835,Z360⟩,⟨(R u24 Z1210 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2084 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2809,(R Z6852 u99 99),Z2809,Z2809⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4180 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1384,Z5340,Z1384,Z1384⟩,⟨Z2270,(R Z6072 u104 104),Z2270,Z2270⟩,⟨Z2979,Z7025,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z7347,Z88⟩,⟨Z957,(R (R Z4722 u60 60) u124 124),Z957,Z957⟩,⟨(R u29 Z1555 29),(R Z5532 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3581,(R Z7606 u104 104),Z277⟩,⟨(R u24 Z1106 24),(R (R Z4895 u60 60) u124 124),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z1879 45),(R Z5713 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2673,(R Z6722 u99 99),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,(R Z5224 u96 96),Z1254,Z1254⟩,⟨Z2159,(R (R Z5870 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2830 103),Z6895,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4304 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1405,(R Z5369 u96 96),Z1405,Z1405⟩,⟨(R u109 Z2315 109),Z6120,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,Z7093,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3385,Z7383,(R u65 Z128 65)⟩,⟨Z985,Z4774,Z985,Z985⟩,⟨(R u64 Z1613 64),(R (R Z5578 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2523 49),Z6528,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z297,Z3639,(R Z7708 u104 104),Z297⟩,⟨Z1146,(R (R Z5085 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u34 Z1942 34),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2734,Z6766,Z2734,Z2734⟩⟩,⟨⟨Z502,Z3875,Z502,Z502⟩,⟨Z1321,(R Z5266 u96 96),Z1321,Z1321⟩,⟨Z2203,Z5988,Z2203,Z2203⟩,⟨(R u24 Z2853 24),Z6946,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z722,Z4422,Z722,Z722⟩,⟨(R Z1435 u60 60),(R (R Z5400 u60 60) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2333 45),(R Z6200 u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3105,Z7175,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3216 64),Z7245,(R u65 Z24 65)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z4564,(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u93 Z1493 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6276,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3463,(R Z7533 u99 99),(R Z191 u76 76)⟩,⟨(R u24 Z1006 24),Z4812,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5635 u60 60) u124 124),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),(R Z6612 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3716,(R Z7789 u99 99),(R u103 Z341 103)⟩,⟨(R Z1197 u88 88),Z5148,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨Z2776,(R Z6830 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z554,Z4030,Z554,Z554⟩,⟨Z1355,Z5320,Z1355,Z1355⟩,⟨(R Z2241 u99 99),Z6032,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u113 Z2933 113),(R (R Z7001 u99 99) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3284 64),Z7315,(R u1 Z41 1)⟩,⟨Z924,Z4694,Z924,Z924⟩,⟨(R u29 Z1509 29),Z5495,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),Z6394,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z255,Z3540,Z7562,Z255⟩,⟨(R Z1038 u88 88),(R (R (R Z4856 u60 60) u96 96) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u34 Z1832 34),Z5679,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2649 u60 60),Z6676,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u24 Z369 24),Z3792,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1214 24),(R (R Z5190 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2121 109),Z5853,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,(R Z6857 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z575 12),Z4238,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1390,Z5345,Z1390,Z1390⟩,⟨(R (R Z2291 u76 76) u124 124),Z6082,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2991,(R Z7045 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z7351,(R u1 Z92 1)⟩,⟨Z962,Z4732,Z962,Z962⟩,⟨(R u29 Z1565 29),(R Z5538 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6501 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3591,Z7613,Z285⟩,⟨Z1114,(R (R Z4902 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z5719 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2679 u124 124),Z6734,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z455,Z3843,Z455,Z455⟩,⟨(R u93 Z1281 93),(R Z5247 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,Z5956,Z2174,Z2174⟩,⟨Z2835,(R Z6908 u99 99),Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,Z5376,Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z6138 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,(R Z7120 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3403,Z7490,(R u12 Z150 12)⟩,⟨(R u24 Z990 24),Z4785,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z5587 u96 96),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6574 u99 99),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z308,Z3645,Z7714,Z308⟩,⟨(R u24 Z1151 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5744 u60 60) u96 96) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2749,Z6772,Z2749,Z2749⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1328,(R (R Z5282 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2209,(R Z5998 u104 104),Z2209,Z2209⟩,⟨(R u64 Z2857 64),Z6952,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4470 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5407,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z6210,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7183,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3260 u128 128),(R Z7265 u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4578 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5459 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6288,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R Z7539 u104 104),(R u1 Z195 1)⟩,⟨Z1017,(R (R Z4823 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u34 Z1819 34),(R (R Z5647 u60 60) u124 124),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2590 49),(R Z6622 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3733,(R Z7801 u104 104),(R u103 Z345 103)⟩,⟨(R u24 Z1202 24),(R (R Z5162 u60 60) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2050,(R (R Z5804 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2781,Z6834,Z2781,Z2781⟩⟩,⟨⟨Z558,(R (R Z4040 u60 60) u124 124),Z558,Z558⟩,⟨Z1359,Z5325,Z1359,Z1359⟩,⟨(R u12 Z2246 12),Z6040,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2946,(R Z7009 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3317,Z7321,(R u34 (R u1 Z45 1) 34)⟩,⟨Z929,Z4704,Z929,Z929⟩,⟨(R u93 Z1532 93),Z5504,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R Z6418 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3550,Z7584,Z263⟩,⟨(R u93 Z1070 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1843,(R (R Z5695 u60 60) u124 124),Z1843,Z1843⟩,⟨(R Z2653 u60 60),Z6682,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u80 Z384 80),Z3797,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u24 Z1218 24),Z5194,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2136,Z5859,Z2136,Z2136⟩,⟨(R u103 Z2819 103),(R Z6861 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z585 12),Z4256,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1394,Z5354,Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),Z7066,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3361,(R Z7368 u99 99),(R u1 Z102 1)⟩,⟨Z970,Z4758,Z970,Z970⟩,⟨(R u29 Z1569 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z289,Z3596,(R Z7699 u99 99),Z289⟩,⟨Z1131,(R (R Z5070 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u34 Z1925 34),(R Z5724 u96 96),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2700 49),(R Z6740 u104 104),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3854,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1293 93),Z5254,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u98 98),Z5966,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2843,Z6918,Z2843,Z2843⟩⟩,⟨⟨(R Z692 u16 16),Z4364,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1413,Z5380,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6150,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z7126,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3433,Z7495,(R u12 Z161 12)⟩,⟨(R u24 Z994 24),Z4793,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u34 Z1724 34),(R Z5601 u96 96),(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z6582 u99 99),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3656,(R (R Z7769 u99 99) u104 104),(R Z324 u39 39)⟩,⟨(R u24 Z1158 24),Z5121,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z5750 u60 60) u96 96) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2757,Z6795,Z2757,Z2757⟩⟩,⟨⟨Z510,Z3892,Z510,Z510⟩,⟨Z1337,(R (R Z5300 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2214,Z6004,Z2214,Z2214⟩,⟨Z2867,Z6956,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4502 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1472 29),Z5413,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),Z6218,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z7209,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3202,Z7225,(R u1 Z10 1)⟩,⟨(R u80 Z807 80),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1486 93),Z5429,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6252,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z179,Z3452,Z7515,Z179⟩,⟨Z999,Z4801,Z999,Z999⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5608,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2555 113),(R Z6592 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3689,(R (R Z7774 u99 99) u104 104),Z331⟩,⟨Z1190,(R Z5139 u96 96),Z1190,Z1190⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5760,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2768,Z6807,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z516 12),Z3996,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1346,(R (R Z5310 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2225,Z6014,Z2225,Z2225⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6983 u99 99),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3268 64),Z7285,(R u65 Z34 65)⟩,⟨Z906,(R (R Z4610 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z6370 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R Z7544 u104 104),(R u65 Z227 65)⟩,⟨Z1025,Z4839,Z1025,Z1025⟩,⟨Z1824,(R Z5657 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6654,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3756,(R Z7809 u104 104),(R u24 Z356 24)⟩,⟨(R u24 Z1207 24),Z5174,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2055 u39 39),(R (R Z5815 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2786,(R Z6849 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R Z563 u76 76),Z4152,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1380,Z5336,Z1380,Z1380⟩,⟨(R u12 Z2257 12),(R Z6066 u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2968 u60 60),(R Z7014 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,(R Z7344 u99 99),(R u65 Z67 65)⟩,⟨Z934,Z4718,Z934,Z934⟩,⟨(R Z1552 u96 96),(R Z5521 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2498 49),Z6432,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z270,Z3574,(R Z7600 u99 99),Z270⟩,⟨Z1091,(R (R Z4886 u60 60) u124 124),Z1091,Z1091⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5706 u60 60) u124 124),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2666,Z6713,Z2666,Z2666⟩⟩,⟨⟨Z429,Z3811,Z429,Z429⟩,⟨(R u24 Z1224 24),Z5208,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u34 Z2151 34),(R (R Z5866 u60 60) u124 124),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u103 Z2827 103),Z6887,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4288,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1402,(R Z5366 u96 96),Z1402,Z1402⟩,⟨(R u45 Z2312 45),Z6115,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3012,Z7088,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R Z7375 u104 104),(R u65 Z117 65)⟩,⟨Z981,Z4770,Z981,Z981⟩,⟨(R u93 Z1594 93),Z5573,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z6518,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z294,Z3633,(R Z7705 u104 104),Z294⟩,⟨(R Z1143 u88 88),(R Z5077 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u34 Z1937 34),(R Z5736 u96 96),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2719 113),(R Z6756 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨Z1310,(R Z5263 u96 96),Z1310,Z1310⟩,⟨Z2197,Z5979,Z2197,Z2197⟩,⟨(R u24 Z2850 24),Z6925,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 Z709 80),Z4406,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u12 Z1425 12),Z5388,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2330 45),Z6184,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3049 u124 124),(R Z7146 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3208 u128 128),Z7242,(R u65 Z21 65)⟩,⟨(R u80 (R Z825 u76 76) 80),(R Z4552 u96 96),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1490 93),Z5438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z6264 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3458,Z7520,(R Z188 u76 76)⟩,⟨Z1003,Z4809,Z1003,Z1003⟩,⟨Z1774,(R (R Z5622 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2577 49),(R Z6606 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3708,(R Z7782 u99 99),(R u103 Z335 103)⟩,⟨Z1194,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1194,Z1194⟩,⟨Z2041,(R (R Z5783 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨Z531,Z4013,Z531,Z531⟩,⟨Z1352,(R Z5316 u96 96),Z1352,Z1352⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R u113 Z2921 113),Z6987,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3278 64),(R Z7312 u104 104),(R u1 Z38 1)⟩,⟨Z921,Z4678,Z921,Z921⟩,⟨(R u29 Z1506 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6379,Z2435,Z2435⟩⟩,⟨⟨Z244,Z3506,Z7550,Z244⟩,⟨Z1035,(R Z4852 u96 96),Z1035,Z1035⟩,⟨(R u34 Z1829 34),(R (R Z5669 u60 60) u124 124),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R Z2626 u99 99),Z6664,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u24 Z363 24),Z3765,Z7844,(R u24 Z363 24)⟩,⟨(R u24 Z1211 24),Z5182,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2110 109),Z5849,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u39 39),(R Z6853 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z569 12),Z4192,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1385,(R Z5341 u96 96),Z1385,Z1385⟩,⟨Z2273,Z6075,Z2273,Z2273⟩,⟨Z2982,Z7029,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,Z7348,(R u1 Z89 1)⟩,⟨Z958,(R (R Z4724 u60 60) u124 124),Z958,Z958⟩,⟨(R u29 Z1556 29),(R Z5535 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z3582,(R Z7607 u104 104),Z281⟩,⟨(R u24 Z1107 24),(R (R Z4898 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1880 45),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2675 u124 124),(R Z6723 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,(R (R Z5872 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2831,Z6901,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4308,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1406,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6128,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z7096,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3386,Z7386,(R Z139 u99 99)⟩,⟨Z986,Z4779,Z986,Z986⟩,⟨(R u64 (R u24 Z1615 24) 64),(R (R Z5581 u60 60) u124 124),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u49 Z2524 49),(R (R Z6570 u99 99) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3641,(R Z7709 u104 104),Z298⟩,⟨(R Z1147 u88 88),Z5087,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u34 Z1943 34),(R Z5741 u96 96),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2736,Z6768,Z2736,Z2736⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨Z1322,(R Z5267 u96 96),Z1322,Z1322⟩,⟨Z2204,(R Z5994 u99 99),Z2204,Z2204⟩,⟨(R u64 Z2854 64),Z6948,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z724,(R Z4426 u96 96),Z724,Z724⟩,⟨Z1441,Z5401,Z1441,Z1441⟩,⟨(R u45 Z2334 45),(R Z6202 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7177,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R (R Z7257 u99 99) u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4565,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5455 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6278,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3465,(R Z7534 u99 99),(R Z192 u76 76)⟩,⟨(R u24 Z1007 24),(R Z4815 u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1789 u33 33),(R (R Z5640 u60 60) u124 124),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2587 49),(R Z6616 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3719,(R Z7792 u99 99),(R u103 Z342 103)⟩,⟨(R Z1198 u88 88),Z5150,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2045,(R (R Z5799 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2777,(R Z6831 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,⟨Z1356,Z5322,Z1356,Z1356⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R Z7002 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u64 (R Z3286 u60 60) 64),Z7316,(R u34 (R u1 Z42 1) 34)⟩,⟨Z925,Z4696,Z925,Z925⟩,⟨(R u29 Z1510 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2468 80),Z6408,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z256,Z3545,(R Z7580 u104 104),Z256⟩,⟨(R Z1040 u88 88),(R Z4858 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u34 Z1833 34),(R (R Z5690 u60 60) u124 124),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2650 u60 60),Z6678,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u24 Z372 24),Z3793,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1215 24),(R (R Z5191 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2122 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2816 103),(R Z6858 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4242 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1391,(R (R Z5349 u60 60) u124 124),Z1391,Z1391⟩,⟨(R (R Z2292 u76 76) u124 124),Z6084,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2992,Z7054,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3353,(R (R Z7362 u99 99) u104 104),(R u1 Z99 1)⟩,⟨Z967,Z4752,Z967,Z967⟩,⟨(R u29 Z1566 29),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z6502 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3593,Z7625,Z286⟩,⟨Z1120,Z5060,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5721 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2680 u124 124),Z6735,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z5958,Z2175,Z2175⟩,⟨Z2840,(R Z6909 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,Z5377,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z6140 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,Z7121,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3405,(R Z7492 u99 99),(R u12 Z152 12)⟩,⟨Z991,(R Z4788 u96 96),Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5595 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6576 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z321,Z3647,Z7716,Z321⟩,⟨(R u24 Z1154 24),(R Z5116 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5746 u96 96),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2750,Z6774,Z2750,Z2750⟩⟩,⟨⟨(R Z507 u76 76),Z3883,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1330,(R (R Z5295 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2211,(R Z5999 u104 104),Z2211,Z2211⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6953,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4472 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5408,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2338 45),Z6212,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7202,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3261 u128 128),(R Z7266 u104 104),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4580 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5460 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z6350,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3493,(R Z7540 u104 104),(R u1 Z213 1)⟩,⟨Z1018,Z4824,Z1018,Z1018⟩,⟨(R u34 Z1820 34),Z5648,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2591 49),(R Z6624 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3735,(R Z7803 u104 104),(R u103 Z346 103)⟩,⟨(R u24 Z1203 24),Z5163,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2051 u39 39),(R (R Z5808 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2782,Z6835,Z2782,Z2782⟩⟩,⟨⟨(R Z559 u76 76),Z4044,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1360,(R Z5329 u96 96),Z1360,Z1360⟩,⟨Z2247,Z6046,Z2247,Z2247⟩,⟨Z2952,(R Z7010 u104 104),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R Z7323 u99 99),(R u65 Z62 65)⟩,⟨Z930,Z4708,Z930,Z930⟩,⟨(R u93 Z1533 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R Z6420 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z266,Z3555,Z7586,Z266⟩,⟨(R u93 Z1076 93),Z4870,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,Z5697,Z1864,Z1864⟩,⟨(R Z2654 u60 60),Z6683,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u80 Z390 80),Z3799,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u24 Z1219 24),(R Z5197 u96 96),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2139,(R (R Z5860 u60 60) u124 124),Z2139,Z2139⟩,⟨Z2820,Z6863,Z2820,Z2820⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4273,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1395,Z5359,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6096,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u124 124),Z7082,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3368,(R Z7370 u104 104),(R u1 Z103 1)⟩,⟨Z971,Z4761,Z971,Z971⟩,⟨(R u93 Z1590 93),Z5567,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3602,(R Z7700 u99 99),Z290⟩,⟨Z1138,Z5072,Z1138,Z1138⟩,⟨Z1928,(R Z5732 u96 96),Z1928,Z1928⟩,⟨Z2705,Z6743,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z472 12),Z3855,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1299 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2184 u98 98),Z5968,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u24 Z2844 24),Z6919,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z693 u16 16),Z4368,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1414,Z5381,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6154,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,(R (R Z7137 u99 99) u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z164,Z3434,Z7496,Z164⟩,⟨(R u24 Z995 24),Z4794,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u34 Z1725 34),(R Z5602 u96 96),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2549 113),(R Z6584 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3672,(R (R Z7770 u99 99) u104 104),(R Z325 u39 39)⟩,⟨Z1167,(R (R Z5124 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2019 103),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2760,(R Z6797 u99 99),Z2760,Z2760⟩⟩,⟨⟨(R Z511 u76 76),Z3958,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1342,(R (R Z5304 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2218,Z6006,Z2218,Z2218⟩,⟨(R (R Z2887 u104 104) u128 128),Z6957,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4504 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1473 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6238,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3169 64),Z7210,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40427 ok40427)
