import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s19119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855355985369596788782) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 6789140486433576091660) (lf 3691421747) (lf 3691421747)) (lf 7449927751) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 1135039055815114836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11584834534455200006170) (lf 8707610890496253411364) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 132507192058031) (lf 112163272884252)) (node (node (lf 1826967) (lf 1130534358420930582) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 9076870070726705397868) (lf 42336231399437) (lf 42336231399437)) (lf 13798700558169410289718) (lf 1135039060579942512)) (node (node (lf 8633859947400709554314) (lf 1130534362313244752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 2056395) (lf 3424553) (lf 1080958476085461020))) (node (node (node (lf 1335435) (lf 918833285667848244) (lf 1335435) (lf 1335435)) (node (lf 93089501971846011145191444) (lf 9002839847275296391180) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16175145191) (lf 3309933)) (node (node (lf 44531361898505) (lf 891787497707888648) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548461) (lf 7674728330355460833316) (lf 1548461) (lf 1548461)) (lf 7584194665) (lf 107213927219244)) (node (node (lf 125906229436549) (lf 1130504672680280102) (lf 125906229436549) (lf 125906229436549)) (lf 61028331806795) (lf 2072701) (lf 94563771711504)) (node (node (lf 130304007577771) (lf 5460875831733246869512) (lf 130304007577771) (lf 130304007577771)) (lf 6510338127) (lf 3424565) (lf 112155958018076))) (node (node (node (lf 11074117765) (lf 9298239976024551850036) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 6789194530728616263694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 68726792429613) (lf 3416479)) (node (node (lf 945853788350218387) (lf 1130511268005314572) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1614019) (lf 6789194543922755797030) (lf 1614019) (lf 1614019)) (lf 132507057856689) (lf 1080971125033140276)) (node (node (lf 8486322024707295297670) (lf 1130534360165761072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 62128917192721) (lf 925793) (lf 1135006070465789968)) (node (node (lf 61026184060943) (lf 8707601867903835865096) (lf 61026184060943) (lf 61026184060943)) (lf 1892581) (lf 3260741) (lf 7527055302971760164908))) (node (node (node (lf 13355835527) (lf 1135019264605585484) (lf 13355835527) (lf 13355835527)) (node (lf 1107986675685277862) (lf 8560117993903508357140) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 139104396091565) (lf 112155286855696)) (node (node (lf 3825393685) (lf 1130531059349127182) (lf 3825393685) (lf 3825393685)) (node (lf 1630345) (lf 8560226095687728234544) (lf 1630345) (lf 1630345)) (lf 68727329169461) (lf 131948912164899)) (node (node (lf 7046733833) (lf 1130531062973005892) (lf 7046733833) (lf 7046733833)) (lf 65426780905495) (lf 3457297) (lf 5772050448)) (node (node (lf 1071952929991475342) (lf 8781478916191355863048) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7047258181) (lf 3178833) (lf 94564443127852)))) (node (node (node (node (lf 548875) (lf 1080959575597367342) (lf 548875) (lf 548875)) (node (lf 12282405043) (lf 8560027917512914272268) (lf 12282405043) (lf 12282405043)) (lf 16040927463) (lf 3473761)) (node (node (lf 112161729912970) (lf 1135039055815114848) (lf 112161729912970) (lf 112161729912970)) (node (lf 1466539) (lf 7674638258362913259556) (lf 1466539) (lf 1466539)) (lf 131957436235950) (lf 13087014940)) (node (node (lf 352291) (lf 792723697592205339) (lf 352291) (lf 352291)) (lf 59929625468997) (lf 2023669) (lf 100059182235664)) (node (node (lf 59926403964965) (lf 1130534363923857512) (lf 59926403964965) (lf 59926403964965)) (lf 6510321741) (lf 3440941) (lf 1135002771930857500))) (node (node (node (lf 7158066364012550996100) (lf 9298077846437966217268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025196665124454420) (lf 9076861010750892507148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16175145189) (lf 3457393)) (node (node (lf 44533509398541) (lf 1130533257969762312) (lf 44533509398541) (lf 44533509398541)) (node (lf 16980091053) (lf 8560181053094384680996) (lf 16980091053) (lf 16980091053)) (lf 62129722499121) (lf 1135014320024813612)) (node (node (lf 1026919682161262724) (lf 1130531060959739942) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 61028331806735) (lf 14020088509751603462204) (lf 918829986595848208)) (node (node (lf 130304007577765) (lf 9002650693891923230728) (lf 130304007577765) (lf 130304007577765)) (lf 1585320401457348688) (lf 3359031) (lf 6443089948))) (node (node (node (lf 13221798021) (lf 100062001217590) (lf 13221798021) (lf 13221798021)) (node (lf 65424633258023) (lf 6493992585651732906004) (lf 65424633258023) (lf 65424633258023)) (lf 110016382146554406048989228) (lf 3383707)) (node (node (lf 5704687637) (lf 1130531059214909452) (lf 5704687637) (lf 5704687637)) (node (lf 11953940565911115702338) (lf 7674674288259443916838) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1085498367919587504) (lf 1135014320695902262)) (node (node (lf 7046750245) (lf 1130512370469748792) (lf 7046750245) (lf 7046750245)) (lf 12396716473473078755344) (lf 3219847) (lf 100062001020944)) (node (node (lf 91277957943850287122169894) (lf 8560036922513145774088) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1925351) (lf 3227975) (lf 7527082324569524437036))) (node (node (node (lf 139273) (lf 1080976068271931468) (lf 139273) (lf 139273)) (node (lf 3825655861) (lf 7231862349700968775702) (lf 3825655861) (lf 3825655861)) (lf 139104127393965) (lf 10939531280)) (node (node (lf 153933104447496) (lf 1130485979774369812) (lf 153933104447496) (lf 153933104447496)) (node (lf 15637979273) (lf 8560226100085774745656) (lf 15637979273) (lf 15637979273)) (lf 16980549875) (lf 13087014996)) (node (node (lf 7046897673) (lf 1130537660042870852) (lf 7046897673) (lf 7046897673)) (lf 778333) (lf 3408153) (lf 6443155472)) (node (node (lf 62125695688749) (lf 8560226073697495678984) (lf 62125695688749) (lf 62125695688749)) (lf 15906709733) (lf 3391829) (lf 1135001672419557420)))) (node (node (node (node (lf 1204357) (lf 1135002771931185198) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 6789149493632830849036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16577847527) (lf 3162467)) (node (node (lf 43433863553039) (lf 1130484879457419272) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548349) (lf 7231952429390097743908) (lf 1548349) (lf 1548349)) (lf 7584211053) (lf 138551552344092)) (node (node (lf 1400995) (lf 1130511269615927332) (lf 1400995) (lf 1400995)) (lf 130306155323589) (lf 2007273) (lf 6442680336)) (node (node (lf 59926403915789) (lf 1130537662727225452) (lf 59926403915789) (lf 59926403915789)) (lf 8389369941) (lf 3408175) (lf 98962489376796))) (node (node (node (lf 1409392645) (lf 98961818550324) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447589) (lf 6789140487533087719438) (lf 103916265447589) (lf 103916265447589)) (lf 16040960235) (lf 3309941)) (node (node (lf 10035389090457605750792) (lf 1130481581190922252) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1548473) (lf 8707800041680603316260) (lf 1548473) (lf 1548473)) (lf 7583965233) (lf 1135002774548742190)) (node (node (lf 30239724199943) (lf 1130538757541249062) (lf 30239724199943) (lf 30239724199943)) (lf 53331750412365) (lf 1139548161054572732) (lf 1135002771930857488)) (node (node (lf 6936768500368374268044) (lf 6789068426640514777096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 827427) (lf 3391803) (lf 131948912214044))) (node (node (node (lf 4764852231) (lf 1135007169977778230) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855638) (lf 8560027921910960783380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 132507057873101) (lf 3506559)) (node (node (lf 12080816274) (lf 1130538755796418572) (lf 12080816274) (lf 12080816274)) (node (lf 1630279) (lf 9002839861568947552294) (lf 1630279) (lf 1630279)) (lf 1085497268139327664) (lf 112163273048140)) (node (node (lf 3825524745) (lf 1130534360702631992) (lf 3825524745) (lf 3825524745)) (lf 5839167571) (lf 3482023) (lf 112155958018064)) (node (node (lf 97318524477583) (lf 7674638242969750470664) (lf 97318524477583) (lf 97318524477583)) (lf 1990891) (lf 3391821) (lf 9297969755648862617644))) (node (node (node (lf 80396297311661228071944203) (lf 6443155534) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12416639157) (lf 6789149499130388987926) (lf 12416639157) (lf 12416639157)) (lf 9298226494919463764140) (lf 131954482479120)) (node (node (lf 237595) (lf 1130517865612050452) (lf 237595) (lf 237595)) (node (lf 1908873) (lf 8560181070686570725444) (lf 1908873) (lf 1908873)) (lf 16980549813) (lf 138551552344148)) (node (node (lf 1400875) (lf 1130531063107223622) (lf 1400875) (lf 1400875)) (lf 778315) (lf 3375389) (lf 138546787385360)) (node (node (lf 3288702993) (lf 6051198665889813790732) (lf 3288702993) (lf 3288702993)) (lf 15906676901) (lf 3408215) (lf 7527082325669036064814)))) (node (node (node (node (lf 1204359) (lf 7527091336166825705524) (lf 1204359) (lf 1204359)) (node (lf 64324987412517) (lf 8707655913298387664908) (lf 64324987412517) (lf 64324987412517)) (lf 16577781927) (lf 3211625)) (node (node (lf 95667109314694) (lf 1130500272620437512) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094009373) (lf 8707691955289546227748) (lf 4094009373) (lf 4094009373)) (lf 62129856913489) (lf 918841537910636588)) (node (node (lf 6778429477) (lf 1130534359360454692) (lf 6778429477) (lf 6778429477)) (lf 8707800064226900869260) (lf 135256306679992) (lf 810742494416699408)) (node (node (lf 90673421238059478307651596) (lf 5460866824533992112136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8389369885) (lf 3522863) (lf 100061195714588))) (node (node (node (lf 10000343173) (lf 98962489655348) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 8560027918612425900046) (lf 134702322458773) (lf 134702322458773)) (lf 1941613) (lf 3449251)) (node (node (lf 10134659219) (lf 1130494775330652172) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 8707908128071660404772) (lf 565315) (lf 565315)) (lf 132507192107185) (lf 98966986031156)) (node (node (lf 819750800901554310) (lf 1130512369932877872) (lf 819750800901554310) (lf 819750800901554310)) (lf 53331750412305) (lf 7986864191) (lf 98961684070416)) (node (node (lf 8707709976289488437388) (lf 6493992579054663139336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 942187) (lf 3547567) (lf 138546787303452))) (node (node (node (lf 10134560903) (lf 1135019264605536332) (lf 10134560903) (lf 10134560903)) (node (lf 100617327796375) (lf 8560036929110215540756) (lf 100617327796375) (lf 100617327796375)) (lf 139104396091621) (lf 94562496643088)) (node (node (lf 12282159251) (lf 1130504671069667342) (lf 12282159251) (lf 12282159251)) (node (lf 1630405) (lf 8560118009296671146032) (lf 1630405) (lf 1630405)) (lf 16577880275) (lf 1135019267223158860)) (node (node (lf 3288637449) (lf 891820483057057819) (lf 3288637449) (lf 3288637449)) (lf 12544308438262509879364) (lf 3195149) (lf 5772001296)) (node (node (lf 131403384938639) (lf 9002803816279254106120) (lf 131403384938639) (lf 131403384938639)) (lf 1990819) (lf 3539277) (lf 918828888426643500))) (node (node (node (lf 42333143965709) (lf 1135039055815114830) (lf 42333143965709) (lf 42333143965709)) (node (lf 499755) (lf 7231871364596804927524) (lf 499755) (lf 499755)) (lf 61030076637231) (lf 107213926793244)) (node (node (lf 10478164998020038606868) (lf 1130538756333289492) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1053954476615417994) (lf 8781695128555888640080) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986896983) (lf 131954482479200)) (node (node (lf 11611234443) (lf 1130537660177088582) (lf 11611234443) (lf 11611234443)) (lf 1810635) (lf 3490077) (lf 918828887084204060)) (node (node (lf 16174686383) (lf 8559955859918876213260) (lf 16174686383) (lf 16174686383)) (lf 7449944167) (lf 3359067) (lf 819750796135940142))))) (node (node (node (node (node (lf 286725) (lf 9298077843139431333934) (lf 286725) (lf 286725)) (node (lf 3691405331) (lf 7231862344203410636812) (lf 3691405331) (lf 3691405331)) (lf 7449927719) (lf 3375457)) (node (node (lf 94567463469188) (lf 131948912312406) (lf 94567463469188) (lf 94567463469188)) (node (lf 1548467) (lf 6789194542823244169252) (lf 1548467) (lf 1548467)) (lf 131957436268774) (lf 5637693468)) (node (node (lf 1826959) (lf 1130537656955863062) (lf 1826959) (lf 1826959)) (lf 59928820162629) (lf 16577880247) (lf 94560953008144)) (node (node (lf 1417261) (lf 1130537660848177232) (lf 1417261) (lf 1417261)) (lf 1126021967398977738) (lf 3457321) (lf 1135001672419213340))) (node (node (node (lf 1597579) (lf 918833285802065972) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593337380) (lf 9076626823570268815372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16175145191) (lf 3244399)) (node (node (lf 44533509398543) (lf 1130512367248523272) (lf 44533509398543) (lf 44533509398543)) (node (lf 2072765) (lf 8560172045895129923620) (lf 2072765) (lf 2072765)) (lf 62129722695761) (lf 1080958479508570156)) (node (node (lf 810742502000967812) (lf 1130511269750145062) (lf 810742502000967812) (lf 810742502000967812)) (lf 44535523139599) (lf 8389566573) (lf 94564442800144)) (node (node (lf 130303739125925) (lf 6051171642093026263048) (lf 130303739125925) (lf 130303739125925)) (lf 794719) (lf 3473717) (lf 112156629106716))) (node (node (node (lf 13221601413) (lf 918834385179476022) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424645268) (lf 8781478919489890746382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 68726792233005) (lf 3473789)) (node (node (lf 1220629) (lf 891789696731144204) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 7674638259462424887334) (lf 1630403) (lf 1630403)) (lf 132507057660081) (lf 1135006073083625524)) (node (node (lf 3288653861) (lf 1130537658700693552) (lf 3288653861) (lf 3288653861)) (lf 12396716473473078771788) (lf 8389533793) (lf 918834384642424848)) (node (node (lf 61026049810447) (lf 6494001586253917896712) (lf 61026049810447) (lf 61026049810447)) (lf 1925349) (lf 3293509) (lf 783720898799976492))) (node (node (node (lf 11208417415) (lf 112156629188684) (lf 11208417415) (lf 11208417415)) (node (lf 1107986675685277846) (lf 8707691946493453205524) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 132507057627309) (lf 112163272884240)) (node (node (lf 3825393673) (lf 1130533258372415502) (lf 3825393673) (lf 3825393673)) (node (lf 1712325) (lf 8781695110963702595632) (lf 1712325) (lf 1712325)) (lf 13724936101522781798484) (lf 131954482479182)) (node (node (lf 3825606665) (lf 1062957271447273499) (lf 3825606665) (lf 3825606665)) (lf 12618104422856248672326) (lf 3490065) (lf 6443139088)) (node (node (lf 1450033) (lf 9076626821371245559816) (lf 1450033) (lf 1450033)) (lf 7852630117) (lf 3211601) (lf 1080958476085788716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135002771931119662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 8707601870102859120652) (lf 12148170899) (lf 12148170899)) (lf 16577798375) (lf 3490145)) (node (node (lf 918828891447050372) (lf 138002668584987) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056371) (lf 8560081973902582349860) (lf 2056371) (lf 2056371)) (lf 131407344877742) (lf 131952334995484)) (node (node (lf 417827) (lf 1130500274499485732) (lf 417827) (lf 417827)) (lf 59928551661581) (lf 2023657) (lf 112155286536208)) (node (node (lf 26941055082509) (lf 1130537662458789992) (lf 26941055082509) (lf 26941055082509)) (lf 8389402717) (lf 3457325) (lf 819754091852234780))) (node (node (node (lf 872488965) (lf 98962489589812) (lf 872488965) (lf 872488965)) (node (lf 93091568025198314593222676) (lf 6051207674188580175886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1974505) (lf 3482023)) (node (node (lf 10035244958226898321416) (lf 1130534357481406472) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228309039) (lf 8781541981979301953572) (lf 4228309039) (lf 4228309039)) (lf 7584161873) (lf 107214061338670)) (node (node (lf 8412526040113556504708) (lf 1130533259983028262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 61028197523471) (lf 139104664527037) (lf 95662746484752)) (node (node (lf 130304007577741) (lf 6051198663690790535176) (lf 130304007577741) (lf 130304007577741)) (lf 843877) (lf 3408183) (lf 138546787237916))) (node (node (node (lf 1105927) (lf 100062001266742) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 6789140490831622602772) (lf 65424633159703) (lf 65424633159703)) (lf 110016824881924623630434348) (lf 3408255)) (node (node (lf 46732801187861) (lf 1130533258238197772) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940561512599404548) (lf 8560118003799113007142) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8892402629997261095088) (lf 112163272900684)) (node (node (lf 3825606695) (lf 1130517868027969592) (lf 3825606695) (lf 3825606695)) (lf 16174948557) (lf 3293443) (lf 1080963973643681808)) (node (node (lf 91277957943850287122169870) (lf 8707610875103090622472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1990887) (lf 3293511) (lf 810742496564248620))) (node (node (node (lf 9195012228) (lf 1135019264605683788) (lf 9195012228) (lf 9195012228)) (node (lf 3825655861) (lf 7305649325995941199894) (lf 3825655861) (lf 3825655861)) (lf 9298240007368016167116) (lf 6442999824)) (node (node (lf 153935386165268) (lf 1130494775867523092) (lf 153935386165268) (lf 153935386165268)) (node (lf 1908945) (lf 8707908139066776682552) (lf 1908945) (lf 1908945)) (lf 16443662517) (lf 131948912214083)) (node (node (lf 10920724719606016802824) (lf 1130538759554515012) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 761931) (lf 3424537) (lf 131948912230416)) (node (node (lf 3288719377) (lf 8707908112678497615880) (lf 3288719377) (lf 3288719377)) (lf 15638241445) (lf 3424597) (lf 1080958476085887020)))) (node (node (node (node (lf 1335429) (lf 1080959575597514798) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 6789194529629104635916) (lf 1482805) (lf 1482805)) (lf 16040911047) (lf 3195235)) (node (node (lf 9961593089371192508422) (lf 1130485978969063432) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4094074925) (lf 7305739405685070168100) (lf 4094074925) (lf 4094074925)) (lf 62129856946257) (lf 810742501865848876)) (node (node (lf 1466531) (lf 1130517866685792292) (lf 1466531) (lf 1466531)) (lf 130305886822541) (lf 16443580601) (lf 131948911755280)) (node (node (lf 90671650296583557193433100) (lf 1130538762238869612) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 6241820701) (lf 3440943) (lf 1080962874132037660))) (node (node (node (lf 4630618117) (lf 98962489638964) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447573) (lf 7231862345302922264590) (lf 103916265447573) (lf 103916265447573)) (lf 15906726091) (lf 3162487)) (node (node (lf 10035389090457605734408) (lf 666609712476880908) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1548465) (lf 8781587017975575740452) (lf 1548465) (lf 1548465)) (lf 111225344864161882050265136) (lf 1135014320159031342)) (node (node (lf 88859811120685952352403462) (lf 828759092217905179) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 62127843434573) (lf 1139548160517701820) (lf 819754091852234768)) (node (node (lf 8707709976289488486564) (lf 6493929528659879837704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 876647) (lf 3440955) (lf 138546787287068))) (node (node (node (lf 4764917767) (lf 9298239977124063477814) (lf 4764917767) (lf 4764917767)) (node (lf 101717107957927) (lf 9076536755975767752724) (lf 101717107957927) (lf 101717107957927)) (lf 132507057873069) (lf 4496523280)) (node (node (lf 12080816260) (lf 1130485979371716622) (lf 12080816260) (lf 12080816260)) (node (lf 12027736546106338197510) (lf 8560226090190170095654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7986913395) (lf 1080976071694614604)) (node (node (lf 7046897703) (lf 1098979471933243419) (lf 7046897703) (lf 7046897703)) (lf 133055068520594) (lf 3514795) (lf 112156629106704)) (node (node (lf 131403519221927) (lf 8560081958509419560968) (lf 131403519221927) (lf 131403519221927)) (lf 1925315) (lf 3440973) (lf 819749696624312364))) (node (node (node (lf 9597722763) (lf 138546787303502) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 9076861016248450646038) (lf 12416639157) (lf 12416639157)) (lf 1957999) (lf 138549404860432)) (node (node (lf 221195) (lf 1130531059751780372) (lf 221195) (lf 221195)) (node (lf 1044949476048404616) (lf 9076861041537218084932) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16443547829) (lf 138546787303459)) (node (node (lf 3154485291) (lf 1062958370958917659) (lf 3154485291) (lf 3154485291)) (lf 680011) (lf 3391773) (lf 1135039055815114768)) (node (node (lf 7583703057) (lf 6493920523659648335884) (lf 7583703057) (lf 7583703057)) (lf 16443547813) (lf 3424599) (lf 810743596881182766)))) (node (node (node (node (lf 1335431) (lf 819754093865517108) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 9002803818478277361676) (lf 31339638464533) (lf 31339638464533)) (lf 15503777959) (lf 3309929)) (node (node (lf 9346855575561) (lf 1130504670667014152) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 8781478931584518651940) (lf 8389107757) (lf 8389107757)) (lf 62129856913457) (lf 94563637682220)) (node (node (lf 99517413499013) (lf 1130538757407031332) (lf 99517413499013) (lf 99517413499013)) (lf 8707854109071898132620) (lf 2072827) (lf 819749693805658128)) (node (node (lf 90673421238057828838834188) (lf 6493884492663606050824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 16980353229) (lf 3277107) (lf 100062001020956))) (node (node (node (lf 11074084997) (lf 1135006070466068532) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 8781388847497343172622) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 68726792478797) (lf 3187075)) (node (node (lf 12013707411) (lf 1130500272888872972) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 8781695104366632828964) (lf 581699) (lf 581699)) (lf 132507192074417) (lf 98962489499700)) (node (node (lf 1035927981531652258) (lf 1130517867491098672) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 62127843434513) (lf 1720439936224313406) (lf 98961818288144)) (node (node (lf 1433647) (lf 6789140484234552836104) (lf 1433647) (lf 1433647)) (lf 876611) (lf 3178821) (lf 131948912312348))) (node (node (node (lf 11208302727) (lf 112155958083660) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 6789194534027151147028) (lf 135801968418983) (lf 135801968418983)) (lf 132507057823949) (lf 107213926793232)) (node (node (lf 12282159239) (lf 1130511268139532302) (lf 12282159239) (lf 12282159239)) (node (lf 1712327) (lf 8707691961886615994416) (lf 1712327) (lf 1712327)) (lf 16309182643) (lf 1135019269370642508)) (node (node (lf 7046832165) (lf 1130512371275055172) (lf 7046832165) (lf 7046832165)) (lf 12544200348022960848916) (lf 3244301) (lf 6443089936)) (node (node (lf 792729753094504590) (lf 9076590792574226530312) (lf 792729753094504590) (lf 792729753094504590)) (lf 8929278100447367282850) (lf 3359055) (lf 9298077842039919706156))) (node (node (node (lf 42334217707533) (lf 131948912230484) (lf 42334217707533) (lf 42334217707533)) (node (lf 516147) (lf 7305658340891777351716) (lf 516147) (lf 516147)) (lf 7449731119) (lf 98960543219740)) (node (node (lf 10478164998020038606860) (lf 1130511268676403222) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1679437) (lf 8781713142954398154832) (lf 1679437) (lf 1679437)) (lf 7986896951) (lf 138549404860512)) (node (node (lf 15772000427) (lf 1130538759688732742) (lf 15772000427) (lf 15772000427)) (lf 2056413) (lf 3522845) (lf 94563637493788)) (node (node (lf 16174686381) (lf 6051207673089068548108) (lf 16174686381) (lf 16174686381)) (lf 7986815079) (lf 3391835) (lf 918829986730311726))))) (node (node (node (node (node (lf 548869) (lf 95663149400110) (lf 548869) (lf 548869)) (node (lf 7717969971) (lf 7305649320498383061004) (lf 7717969971) (lf 7717969971)) (lf 7986798663) (lf 3408225)) (node (node (lf 112159649513604) (lf 138546787385430) (lf 112159649513604) (lf 112159649513604)) (node (lf 1548459) (lf 7231916400593078714404) (lf 1548459) (lf 1548459)) (lf 1080995317913796782) (lf 5771911196)) (node (node (lf 14899396750) (lf 1130538756467507222) (lf 14899396750) (lf 14899396750)) (lf 44535388872717) (lf 16577781943) (lf 95660598853648)) (node (node (lf 26941055131685) (lf 1130538760359821392) (lf 26941055131685) (lf 26941055131685)) (lf 1810525) (lf 3375405) (lf 918829986595848220))) (node (node (node (lf 1335443) (lf 918833286473154612) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337364) (lf 8560226075896518934540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1908967) (lf 3285391)) (node (node (lf 26939175837705) (lf 1130517864806744072) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058221) (lf 8781532974780047196196) (lf 12685058221) (lf 12685058221)) (lf 62129722695729) (lf 1080971124496269356)) (node (node (lf 1026919682631049378) (lf 1130512369261789222) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 61028331806791) (lf 8389501021) (lf 1080958476085461008)) (node (node (lf 103915728511141) (lf 6789041405042750504968) (lf 103915728511141) (lf 103915728511141)) (lf 778327) (lf 3506485) (lf 1080976068271767580))) (node (node (node (lf 11074183301) (lf 918834385984782390) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 9002839848374808018958) (lf 1499191) (lf 1499191)) (lf 110016824881924623630630988) (lf 3539325)) (node (node (lf 3557007381) (lf 1130512367516958732) (lf 3557007381) (lf 3557007381)) (node (lf 1663171) (lf 8560081975002093977638) (lf 1663171) (lf 1663171)) (lf 132506789224625) (lf 1135014320561684532)) (node (node (lf 3825524773) (lf 1130538758212337712) (lf 3825524773) (lf 3825524773)) (lf 12396716465226540220432) (lf 3187075) (lf 100060793061392)) (node (node (lf 61026049777679) (lf 6789149491433807593480) (lf 61026049777679) (lf 61026049777679)) (lf 1876163) (lf 3162439) (lf 783720899605282860))) (node (node (node (lf 13356032135) (lf 1080976068271849548) (lf 13356032135) (lf 13356032135)) (node (lf 1107986675685179542) (lf 8781478922788425629716) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 139104127590605) (lf 13086867472)) (node (node (lf 3825377289) (lf 1130534357884059662) (lf 3825377289) (lf 3825377289)) (node (lf 1908933) (lf 9076861030542101807152) (lf 1908933) (lf 1908933)) (lf 13724936101522781798452) (lf 138551552344142)) (node (node (lf 7046897713) (lf 1130533261996294212) (lf 7046897713) (lf 7046897713)) (lf 12617996332616565440534) (lf 3522833) (lf 131948912214032)) (node (node (lf 3288719405) (lf 8560172030501967134728) (lf 3288719405) (lf 3288719405)) (lf 7315693637) (lf 3244369) (lf 1135001672419541036)))) (node (node (node (node (lf 1106053) (lf 95663954755630) (lf 1106053) (lf 1106053)) (node (lf 16308936883) (lf 8781388846397831544844) (lf 16308936883) (lf 16308936883)) (lf 15638257863) (lf 3514795)) (node (node (lf 112161729912964) (lf 1130480481410842632) (lf 112161729912964) (lf 112161729912964)) (node (lf 2056363) (lf 8707655926492527198244) (lf 2056363) (lf 2056363)) (lf 1974385) (lf 131954482479132)) (node (node (lf 1351843) (lf 1130504672546062372) (lf 1351843) (lf 1351843)) (lf 100344827939109294114947140) (lf 16577798329) (lf 5637373968)) (node (node (lf 59926672416805) (lf 1130538761970434152) (lf 59926672416805) (lf 59926672416805)) (lf 6510321693) (lf 3506477) (lf 918833285130780700))) (node (node (node (lf 2483101701) (lf 1080962874132250676) (lf 2483101701) (lf 2483101701)) (node (lf 101716973740197) (lf 6125057700878335901710) (lf 101716973740197) (lf 101716973740197)) (lf 7449976939) (lf 3195253)) (node (node (lf 10035389073414974177288) (lf 1130537656016338952) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516151) (lf 9076689887159191650340) (lf 516151) (lf 516151)) (lf 7584161841) (lf 95668451147822)) (node (node (lf 1368103) (lf 1130534359494672422) (lf 1368103) (lf 1368103)) (lf 100949364644900102929465358) (lf 1139548161054703836) (lf 95663954444304)) (node (node (lf 130304812884133) (lf 6124985639985762959368) (lf 130304812884133) (lf 130304812884133)) (lf 876645) (lf 3424567) (lf 5772050460))) (node (node (node (lf 1006706695) (lf 1135007169977696310) (lf 1006706695) (lf 1006706695)) (node (lf 93694038668630720082395158) (lf 7231862348601457147924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 110016824881924623227781164) (lf 3441023)) (node (node (lf 98966046916740) (lf 1130534357749841932) (lf 98966046916740) (lf 98966046916740)) (node (lf 11953940565910645915652) (lf 8707691956389057855526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1085498367919390896) (lf 112155823800387)) (node (node (lf 3288653833) (lf 1130531062167699512) (lf 3288653833) (lf 3288653833)) (lf 16107839692) (lf 3318163) (lf 1135007169977434128)) (node (node (lf 91277957943850287122137102) (lf 6789194527430081380360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1892547) (lf 3260747) (lf 810742497369554988))) (node (node (node (lf 1006739467) (lf 9298239989218691383372) (lf 1006739467) (lf 1006739467)) (node (lf 466999) (lf 7674584207470803320854) (lf 466999) (lf 466999)) (lf 9298240007368016167084) (lf 13087014928)) (node (node (lf 153935386165256) (lf 1130500273425743892) (lf 153935386165256) (lf 153935386165256)) (node (lf 1712265) (lf 9076861034940148318264) (lf 1712265) (lf 1712265)) (lf 139104664576181) (lf 131954482479188)) (node (node (lf 10920940896786848202760) (lf 1130517868967493702) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 761883) (lf 3473689) (lf 138546787303440)) (node (node (lf 7583703087) (lf 9076861008551869251592) (lf 7583703087) (lf 7583703087)) (lf 16443613413) (lf 3539285) (lf 1135001672419639340)))) (node (node (node (node (lf 1597573) (lf 1135002771931267118) (lf 1597573) (lf 1597573)) (node (lf 31339638579237) (lf 7305703363693911605260) (lf 31339638579237) (lf 31339638579237)) (lf 16040911015) (lf 3309923)) (node (node (lf 81605370723237347941498886) (lf 1130493675550572552) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094074909) (lf 7674674287159932289060) (lf 4094074909) (lf 4094074909)) (lf 62129856946225) (lf 918828892922937388)) (node (node (lf 1351717) (lf 1130531060825522212) (lf 1351717) (lf 1351717)) (lf 8707854109071898132676) (lf 2007225) (lf 138546786828304)) (node (node (lf 90673421238059478307651620) (lf 1130537662861443182) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8389369933) (lf 3457327) (lf 1135006070465789980))) (node (node (node (lf 4630683653) (lf 1080962874132299828) (lf 4630683653) (lf 4630683653)) (node (lf 101716973625493) (lf 7305649321597894688782) (lf 101716973625493) (lf 101716973625493)) (lf 15906726059) (lf 3252619)) (node (node (lf 1543675923) (lf 1130484879725854732) (lf 1543675923) (lf 1543675923)) (node (lf 1515697) (lf 9002947946860493013028) (lf 1515697) (lf 1515697)) (lf 132507192107241) (lf 98961684193332)) (node (node (lf 100617059360903) (lf 1130504673351368752) (lf 100617059360903) (lf 100617059360903)) (lf 44535523155985) (lf 974959) (lf 918833285130780688)) (node (node (lf 8707655931444491223180) (lf 9076473698983914684424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 942183) (lf 3473723) (lf 6443155484))) (node (node (node (lf 4765048839) (lf 112156629123148) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 6494001592850987663380) (lf 101717107859607) (lf 101717107859607)) (lf 139104127639757) (lf 13086457872)) (node (node (lf 1237015) (lf 1130494775464869902) (lf 1237015) (lf 1237015)) (node (lf 12027736550504384708614) (lf 8707908129171172032550) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7852679219) (lf 1080976068271767619)) (node (node (lf 7046750217) (lf 1130537659237564472) (lf 7046750217) (lf 7046750217)) (lf 64327135158341) (lf 3547567) (lf 1080976068271767568)) (node (node (lf 131403519221903) (lf 8707655911099364409352) (lf 131403519221903) (lf 131403519221903)) (lf 1925283) (lf 3457357) (lf 918828887621337132))) (node (node (node (lf 1155085) (lf 131948912312398) (lf 1155085) (lf 1155085)) (node (lf 1515703) (lf 6494001601647080685604) (lf 1515703) (lf 1515703)) (lf 7584211023) (lf 138551552344080)) (node (node (lf 10478020865789331144716) (lf 1130533258775068692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5302231115) (lf 9076861042636729712710) (lf 5302231115) (lf 5302231115)) (lf 139104664461493) (lf 138551552344150)) (node (node (lf 7181033515) (lf 1130533262130511942) (lf 7181033515) (lf 7181033515)) (lf 12765570287955020955674) (lf 3440925) (lf 783720896249823260)) (node (node (lf 11879702701) (lf 6789068428839538032652) (lf 11879702701) (lf 11879702701)) (lf 15369543845) (lf 3490135) (lf 8855247898978539700270)))) (node (node (node (node (lf 1597575) (lf 819754094670823476) (lf 1597575) (lf 1597575)) (node (lf 64325255864357) (lf 7674674273965792755724) (lf 64325255864357) (lf 64325255864357)) (lf 1908841) (lf 3195245)) (node (node (lf 26939175854093) (lf 882780298318929928) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107741) (lf 9076626836764408348708) (lf 8389107741) (lf 8389107741)) (lf 7584211025) (lf 107213927120940)) (node (node (lf 125906229502117) (lf 1130500274633703462) (lf 125906229502117) (lf 125906229502117)) (lf 8707854107422429315212) (lf 2056435) (lf 918828887084204048)) (node (node (lf 90673421238059478307602444) (lf 6789032397843495747592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 16913244364) (lf 3375413) (lf 1135007169977434140))) (node (node (node (lf 13221568645) (lf 1080962874132398132) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 9076536752677232869390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 68727060930605) (lf 3219847)) (node (node (lf 14161207443) (lf 1130504670935449612) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 9076843009546522525732) (lf 614467) (lf 614467)) (lf 132507191877809) (lf 107214464090164)) (node (node (lf 1035923583015338118) (lf 1130531061630828592) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53331750395921) (lf 1024113) (lf 98962489376784)) (node (node (lf 26941189316623) (lf 7674584199774221926408) (lf 26941189316623) (lf 26941189316623)) (lf 942147) (lf 3195205) (lf 138546787385372))) (node (node (node (lf 13355786375) (lf 112156629172300) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 7674638249566820237332) (lf 135801968320663) (lf 135801968320663)) (lf 132507057823917) (lf 95668450738192)) (node (node (lf 100065692762246) (lf 1130512367651176462) (lf 100065692762246) (lf 100065692762246)) (node (lf 14027382921) (lf 8781478938181588418608) (lf 14027382921) (lf 14027382921)) (lf 9224480056519836713138) (lf 13086916686)) (node (node (lf 3825508361) (lf 1130517868833275972) (lf 3825508361) (lf 3825508361)) (lf 12544308438262509879316) (lf 3244303) (lf 131948912164880)) (node (node (lf 1071953480082866342) (lf 8560117987306438590472) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 7315726437) (lf 3440975) (lf 94564443078700))) (node (node (node (lf 42334217805837) (lf 131948912312404) (lf 42334217805837) (lf 42334217805837)) (node (lf 516139) (lf 7674593222366639472676) (lf 516139) (lf 516139)) (lf 110620845065368920025317422) (lf 100060054863900)) (node (node (lf 85837127663780156267462668) (lf 1130517865746268182) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388921925) (lf 9076861048134287851600) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 138551552344160)) (node (node (lf 11745452171) (lf 1130531063778312272) (lf 11745452171) (lf 11745452171)) (lf 2056415) (lf 3162407) (lf 94563771711516)) (node (node (lf 131953275027628) (lf 6125057699778824273932) (lf 131953275027628) (lf 131953275027628)) (lf 7047274567) (lf 3490139) (lf 918829987132964910))))) (node (node (node (node (node (lf 90119) (lf 95663954706478) (lf 90119) (lf 90119)) (node (lf 92487031301390908245950482) (lf 7674584201973245181964) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6912794663) (lf 3440993)) (node (node (lf 918828891447050372) (lf 1135039055815114838) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056381) (lf 7305703376888051138596) (lf 2056381) (lf 2056381)) (lf 131957436268718) (lf 6442999836)) (node (node (lf 319523) (lf 1130494776941264932) (lf 319523) (lf 319523)) (lf 59928820162573) (lf 135805928259766) (lf 98959536390160)) (node (node (lf 59926672416811) (lf 1130533264412213352) (lf 59926672416811) (lf 59926672416811)) (lf 6510321749) (lf 3391789) (lf 95663954444316))) (node (node (node (lf 1597587) (lf 8855355988668131672116) (lf 1597587) (lf 1597587)) (node (lf 93091568007182266614972436) (lf 8707800028486463782924) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16175145189) (lf 3309935)) (node (node (lf 44531361882121) (lf 1130531058946473992) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091061) (lf 7674737337554715590692) (lf 16980091061) (lf 16980091061)) (lf 7584194641) (lf 1135001675037114412)) (node (node (lf 1026915284114751620) (lf 1130517866820010022) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535523106831) (lf 68727329366077) (lf 1135001672419213328)) (node (node (lf 97318390243469) (lf 8707502788712033533960) (lf 97318390243469) (lf 97318390243469)) (lf 778319) (lf 3522869) (lf 1135019264605519900))) (node (node (node (lf 13221666949) (lf 8855355989767643299894) (lf 13221666949) (lf 13221666949)) (node (lf 30239992635415) (lf 9076861011850404134926) (lf 30239992635415) (lf 30239992635415)) (lf 110016824881924623630630956) (lf 3359103)) (node (node (lf 5704491029) (lf 1130517865075179532) (lf 5704491029) (lf 5704491029)) (node (lf 1613893) (lf 8707655927592038826022) (lf 1613893) (lf 1613893)) (lf 1085498367919587536) (lf 107214598307894)) (node (node (lf 2617548809) (lf 1130511270958104632) (lf 2617548809) (lf 2617548809)) (lf 12396716473473078771728) (lf 3195139) (lf 100061329932304)) (node (node (lf 91276186993368266130636814) (lf 7674593206973476683784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1876131) (lf 3211591) (lf 9297942734051098345516))) (node (node (node (lf 1122313) (lf 1135019264605601868) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 9076861015148939018260) (lf 1515577) (lf 1515577)) (lf 139104127590573) (lf 5637693456)) (node (node (lf 1261038683465875464) (lf 1130538755930636302) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1613961) (lf 7305793459875714990136) (lf 1613961) (lf 1613961)) (lf 13724904574675183108148) (lf 6443139139)) (node (node (lf 7046832137) (lf 1130534361507938372) (lf 7046832137) (lf 7046832137)) (lf 12618104422856248672278) (lf 3375385) (lf 138546787287056)) (node (node (lf 26941189365777) (lf 8560181037701221892104) (lf 26941189365777) (lf 26941189365777)) (lf 7852564549) (lf 3375445) (lf 94564443144236)))) (node (node (node (node (lf 1138821) (lf 95663954772014) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 6494001588452941152268) (lf 16308953267) (lf 16308953267)) (lf 15638257831) (lf 3539297)) (node (node (lf 1171471) (lf 1130481580922486792) (lf 1171471) (lf 1171471)) (node (lf 137451571396778) (lf 8781442902787499622436) (lf 137451571396778) (lf 137451571396778)) (lf 62129856946281) (lf 138549404860444)) (node (node (lf 1368227) (lf 882795691481792539) (lf 1368227) (lf 1368227)) (lf 100344827939109294114947084) (lf 2023609) (lf 5771591696)) (node (node (lf 59926672416781) (lf 1130534364192292972) (lf 59926672416781) (lf 59926672416781)) (lf 6241820749) (lf 3359023) (lf 98961818288156))) (node (node (node (lf 4630585349) (lf 1135006070466002996) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573461) (lf 6493992582353198022670) (lf 134702322573461) (lf 134702322573461)) (lf 7315742795) (lf 3277173)) (node (node (lf 10035389090457605750796) (lf 1130538755527983112) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 516143) (lf 8560226089090658467876) (lf 516143) (lf 516143)) (lf 62129454063665) (lf 107214061436974)) (node (node (lf 3691372583) (lf 1130537658029604902) (lf 3691372583) (lf 3691372583)) (lf 1712209) (lf 1139548161054703804) (lf 1080959575597105168)) (node (node (lf 130303739076749) (lf 6493920521460625080328) (lf 130303739076749) (lf 130303739076749)) (lf 827459) (lf 3359035) (lf 6443139100))) (node (node (node (lf 4764803079) (lf 1080963973644025910) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 7674584206371291693076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 139104396091627) (lf 3473791)) (node (node (lf 10000416900) (lf 1130537656284774412) (lf 10000416900) (lf 10000416900)) (node (lf 1026932878448541828) (lf 8781478932684030279718) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1085498367650955440) (lf 112163272949836)) (node (node (lf 7046832167) (lf 1130533261190987832) (lf 7046832167) (lf 7046832167)) (lf 1728595) (lf 3449251) (lf 112155823800336)) (node (node (lf 97318524510375) (lf 7305703361494888349704) (lf 97318524510375) (lf 97318524510375)) (lf 1892515) (lf 3375437) (lf 8855247897879028072492))) (node (node (node (lf 5033287691) (lf 6443139150) (lf 5033287691) (lf 5033287691)) (node (lf 466997) (lf 8560027923010472411158) (lf 466997) (lf 466997)) (lf 8855504637150434525356) (lf 131948912074768)) (node (node (lf 153935386148872) (lf 1130512368053829652) (lf 153935386148872) (lf 153935386148872)) (node (lf 15638077577) (lf 9003083065844430651448) (lf 15638077577) (lf 15638077577)) (lf 16980549861) (lf 138546787287107)) (node (node (lf 10920940896786848186376) (lf 1044943972181000219) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 778323) (lf 3522841) (lf 131948912312336)) (node (node (lf 62125695688721) (lf 6051171644292049518604) (lf 62125695688721) (lf 62125695688721)) (lf 15906676933) (lf 3359063) (lf 9298239971626505338924)))) (node (node (node (node (lf 1138823) (lf 9298239972726016966702) (lf 1138823) (lf 1138823)) (node (lf 31339638579221) (lf 8560081960708442816524) (lf 31339638579221) (lf 31339638579221)) (lf 16577781959) (lf 3178857)) (node (node (lf 9961593105863934074886) (lf 1130494775062216712) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8389107765) (lf 8560118002699601379364) (lf 8389107765) (lf 8389107765)) (lf 7584211049) (lf 918828887084392492)) (node (node (lf 3557138469) (lf 1130533259848810532) (lf 3557138469) (lf 3557138469)) (lf 8117504253868195217548) (lf 1908921) (lf 783720896249823248)) (node (node (lf 90673421184014633310388236) (lf 1130538762775740532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 6241755165) (lf 3506479) (lf 918834384642424860))) (node (node (node (lf 9463472261) (lf 1135006070466052148) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025317) (lf 7674584203072756809742) (lf 134702591025317) (lf 134702591025317)) (lf 16040943787) (lf 3309943)) (node (node (lf 3422740499) (lf 1130493675819008012) (lf 3422740499) (lf 3422740499)) (node (lf 12617973936) (lf 9076734923155465437220) (lf 12617973936) (lf 12617973936)) (lf 132507192107217) (lf 98962489376803)) (node (node (lf 127005875364007) (lf 1130511270421233712) (lf 127005875364007) (lf 127005875364007)) (lf 62128917192783) (lf 7986864223) (lf 98961281417232)) (node (node (lf 8707709976289488486540) (lf 6125057697579801018376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 843843) (lf 3506491) (lf 131948912230428))) (node (node (node (lf 9597689991) (lf 1080976068271784012) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 6789149498030877360148) (lf 135802102669479) (lf 135802102669479)) (lf 139104127639725) (lf 94568939094032)) (node (node (lf 5838921751) (lf 1130500273023090702) (lf 5838921751) (lf 5838921751)) (node (lf 126457193447558) (lf 9076861025044543668262) (lf 126457193447558) (lf 126457193447558)) (lf 16443662515) (lf 1080976073842098252)) (node (node (lf 3825606693) (lf 1130538758749208632) (lf 3825606693) (lf 3825606693)) (lf 64327135043605) (lf 3358987) (lf 1135019264605519888)) (node (node (lf 131403384971431) (lf 8781442887394336833544) (lf 131403384971431) (lf 131403384971431)) (lf 1990851) (lf 3490125) (lf 918828887755554860))) (node (node (node (lf 24740957921293) (lf 138546787385422) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515701) (lf 6789149506826970382372) (lf 1515701) (lf 1515701)) (lf 7584210991) (lf 94568939094044)) (node (node (lf 10478164980977407000588) (lf 1130534358286712852) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291179273090748661770) (lf 8707908152260916215888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023543) (lf 131952334995552)) (node (node (lf 11745468587) (lf 1130534361642156102) (lf 11745468587) (lf 11745468587)) (lf 1827037) (lf 3473693) (lf 810742494416699420)) (node (node (lf 132503030849709) (lf 7674512144379207122956) (lf 132503030849709) (lf 132503030849709)) (lf 1892455) (lf 3539287) (lf 9297969756748374245422)))) (node (node (node (node (lf 1204363) (lf 9297978767246163886132) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 8707691942095406694412) (lf 64324987297813) (lf 64324987297813)) (lf 1621357445551800420) (lf 3244397)) (node (node (lf 44531361898509) (lf 1130511267736879112) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548469) (lf 7305793448880598712356) (lf 1548469) (lf 1548469)) (lf 62129856716849) (lf 94568939520044)) (node (node (lf 125905692565637) (lf 828753594659684379) (lf 125905692565637) (lf 125905692565637)) (lf 8707854109071898083468) (lf 2056427) (lf 94563637493776)) (node (node (lf 97318390292645) (lf 7674476113383164837896) (lf 97318390292645) (lf 97318390292645)) (lf 6510338135) (lf 3391797) (lf 112155823800348))) (node (node (node (lf 10000375941) (lf 1135006070466150452) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 6789149494732342476814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 62129722466349) (lf 3391869)) (node (node (lf 14161436819) (lf 882782497342185484) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 9076861023945032040484) (lf 680003) (lf 680003)) (lf 132507057856721) (lf 1080962874132160564)) (node (node (lf 1035927981061849222) (lf 1130533260654116912) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 62127843418129) (lf 1024097) (lf 1080962874132037648)) (node (node (lf 61026184060967) (lf 8560027915313891016712) (lf 61026184060967) (lf 61026184060967)) (lf 106994141370981130044981282) (lf 3227973) (lf 1135039055815114780))) (node (node (node (lf 11208351879) (lf 1080976068271833164) (lf 11208351879) (lf 11208351879)) (node (lf 828762948696850582) (lf 7674674278363839266836) (lf 828762948696850582) (lf 828762948696850582)) (lf 139104396091597) (lf 98966985670672)) (node (node (lf 1543675913) (lf 1130517865209397262) (lf 1543675913) (lf 1543675913)) (node (lf 1908935) (lf 9002839867066505691184) (lf 1908935) (lf 1908935)) (lf 2007157) (lf 6443089987)) (node (node (lf 7046897701) (lf 1044942872669356059) (lf 7046897701) (lf 7046897701)) (lf 12544308438262509764628) (lf 3408145) (lf 138546787237904)) (node (node (lf 1071953480082866318) (lf 8707691939896383438856) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 7852597349) (lf 3539279) (lf 1135001672419491884))) (node (node (node (lf 81000833945388945089052676) (lf 138546787385428) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 417835) (lf 8560036937906308562980) (lf 417835) (lf 417835)) (lf 132507192090799) (lf 112161125400604)) (node (node (lf 1237135) (lf 1130531059885998102) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 9076861061328427384936) (lf 59928551710789) (lf 59928551710789)) (lf 7986667575) (lf 1135039058432458864)) (node (node (lf 15772016811) (lf 1130533262801600592) (lf 15772016811) (lf 15772016811)) (lf 2056403) (lf 3375401) (lf 94564442800156)) (node (node (lf 1466419) (lf 6493992581253686394892) (lf 1466419) (lf 1466419)) (lf 7047274535) (lf 3539291) (lf 918829987938271278))))))
set_option maxRecDepth 524288 in
private def p19119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac2c145618c5615822d0c6390b41160631c85808b6319042d8454b8c82152a2dbc6410ba116ce32485b280e3192403845a98c9216a2103c625040d16d631a85e48ab318f42ac43bf8c2a0efa1bac5ff06e916ce2fc83748b6317ec1ba42f78b9a0bda140c5b70501166e2d982808aaf16d4140454b8b620a02103c59b040d01c62ab80708017152c0054631880e01541938b528bfb01445c545c3821e2d222dec05516a914ce28d85328af3018c59c44dd8a3a13720c0c111030104f6087813c8277043c09d42f9858a0be2095c10d025504a60868128824b04340924127821a049a09cc10f02710b3e16082ce8a63146c298452f8a3614ba296c51b0a59084608982108247043409142d380c62de20dcc05f16e102f60dc8aa7017a0b4c02880ff146d06e617089bc836b06d414281b885a726f416989bd14da014c1708aa680bb0174035452b891e107a0ebc3750502075c2fe4433819a007c04142d385c202f212ccb7316a502f64de843305ce2a8405e8a4f154e0b4c2878515156e096455a40bd937a00e405e8a6d0497016403540bd88662a9c12580bc88670b4c05e815315290f462bc828103af18342db40bd94fa02f41e8413f80b6043c5a4841503ae04fa1e8c9bd149e00e4080c05b00d502f653e82d3154e0ff405e81010b96180430d8a7d05a60f4420f810f137a0b4c256849715122acc0e98b48820326f41ce8ab700b62a9c15d855d14da095408043d1937a0b4c1f082e7154102f654a80e114da2a9c4de83d115120b9c05e8aa087a32a540b282d2873b016c557413f827e0b36129828e859701ac007809884970b4c1fe82bb0a1e145455b8ab509a60d84125855c84b3134c1ef83fd057600d41ab82cd0b86180430d8631083e14f42714101937a0374008806a817b26f402c806b002200545bd8a07006a0b4c1f083fd0576244c06e810101fe096451b8b810b8e172c31e86010b7a186c16582cd083e0bec1858357091a2ac455a83ed0c760f4421a8433017a0a3c1c1852b07392e060878b81171604f420a8ab29683043c12b8419027526f616989bd02d22a545a082b5151108ce087813f027a094c0e740d38466034a557c10f155d17a632085e897230ae41664b8183a2074c51b8b8b15652d064de816705a52c76087825516392abe20c8b808c3b18f430e44e787ce0d5c27346238c6a188a31bc18f07ca0c2c5ba45af8c9216bc140424b849618da169caaf05a6145c5a04b8f86562e145c54b4185e226f454a8b4100c6054453e4b8b88020cac5a94b89821e2c72169c2d3137a0bc45574b85812a090c2e44b7d807201aa5bdc03700d518de2e586370a012dd62168448961710b45854b7183a22cda5a0cb711529142e26b828e84b7096c14742d3955e142c55b82d308122e22169c2d30a162df455b46138c7a184c1df463b88d611bc2958b408c6f180431b454d8a9a170a319c63b0c650b4e16f8ab1154e2e2c02782bb0a16145c55b8a95080a05440b18a7d1512043c09e8b7503762dec55982d3085a2e125c6c5cb08fa18043134b8b8812102c5598535156d2e2629a8ab2970f01cc04c4b858b961804313849108f92e0e0df847c9703095c09f4b7f857200bc1664b7d8a6a2acc25a8b2882ff05fc1474b7b96ea0744559832b146d2de62078b3896ef043c09f4b7583a62cda5b9cb1f0b8d2dc60718a6c96d7172c5b5841e96df0f442424b6d87a2122a5b5c6010c352da62e286168abb10141b082d4848718d42ae424184860a0c1204b1d80ca2c725b3c03700d6005c0434b65821a010409146438c86162e315858a96c705cc0e54b6180e6020a42ac33b06820cfc42a4b5f80f61e8a5aec073010d2d6e128864d0b5b18e42d64b5980e60212316c63d0c592d5e00d83da96ab101c5a9c2bb05a52d4615d805505a918be312862e969f08241474b4d808e033a1a9c10f082a0f6a05ec0bd06a52d2e05d80cc9693105402d813c968f17142f045eb8c7217aa26cc3db0a3a13641c14b4585720b2a2e2c63b0b892d0e15c83e105952d060d0828e811b02e406740898112003c0464b3f88560d2c2684b3d82ee07d40ef4533873614ca068c0d10022034a2a4c10d00760fcc11b81288a8f002c2a485469677181c2b5c6390ad52ce60878255027d2cde087840f02792cd610482608a9b15343184b3391ca0e0a598c6010b85073e0e7828e965f01e403d87808fdf150429f87ee965b0e641c687ec96570fc42374b298862120a0a0c10f02812c9e0bb81de85af0b0c16b4b258586106c16b4b2385420ada2adc6350ab5176e32485da8c3f18d430f45a78b4e222423187ec8b4f117c23487ea8aab15542d34b218a3614ca58fc63d0b792c7620d813e9637187c31a85be8bdf19242f745f58ac618122c3c6410b0d17ce30685f48a9f153c2f94b19854215ca58bc5a10c7215d2585c3bf161616ea58ac5bd0c7a1862314c17703b90f0e1e083c3090515462a8862896270444089828e8ae705dc0db45638c8215ca2a9c5530ac5167e320859e96230d441ae436786a20d9a308c20902ee0a94147457d81e20e6407c44898c7615f2243c487079212222ccc5550b3115162a28611077d2c3e0e58b0d8c9e165631585948b1f19242c7463f8c8218fa323c6490c8d2c2e31d86109613154c2bc4b0781e201dc07d8b05815e2c0e2b986410abd) (ReplayFast.packedGroup 6 0x28a42e18aed012a2b9402c82e715e60b8417682f115ea2bf457f80a9060a185425785bf0b6a053c1a28ad7064a0c9c12a8b010126291a308c03b024d170e04a8ae50b86052c56b45c3812a2b942e1816515fd183602d8325064e2c0401e8a468c170fcc09445c3812a2b944c985c302ae2afa2fdc05b0379170e01d805b059513a61f5812689730c9c31242d5806e175a165c40f07d62ddc09e81290c22049a121c3f50251025616a8ad7137a2c0402d82cb148e0b8457a80510bfa0cac2e385c9163e090c2748a2900da0bb457e809f012a06ec59b8aff0c2a12e457944e985aa12c656b83b180b62dea1bcc3f5024d0c7e0d3812685ab0b2c52382d514ce0b9c17082ed05e22bcc57a8afd15fe00d431885c7163e2d0c30a82fb14522d9c0d38149157d0c6601d812285ab0b541708af485ab00e40808ad705ce2bcc1788aff05da2bf41658a4700a20ff41938b530b8e2c7c30a8a290072054c5768149157e069c11a81228597015c03582cb15ae00ec55f814905e22bfa165c05703a20b2a12cc0570379076602b8b7c837b00ec03540b586320de418f409383b210540a0403d83b217ea018c0b500b600c401e8b25146900f60498031016a016c05e806b007a00dc51989ef015228bc2ff8a3b037a0bc451c41bd88021264069c3e10356185204bc4e907b5024e05e80b5006218dc51a80971456014c02d82f105ce28e4519809314620e7451e836105aa29aa049c03105ce28cc1788a39017a02d431b8a350126182c4de8165145d025e0188637146a02d405e805b05e20b9c51c8a330126182c20a89bd16ee28bc12a81651461024e02d8b7b13de0c1430a85bf0b6a18e41a2403185e202d402d80bd037a0c9c0288259073a2dec0188abd1412101404f8b530b92090c04b8a6f06c21d62018c0b500b62dec0de8051017a0c9c1fe8b530b8a185c018809f0c7601ac4fd803d093218345014031817a06f4193805107fa2d4c2e286170b92188c12185c704b202d402d8b7b05a2025c1738913012612c4527841f07fa016c5bd8327075a0ec41f08a0d122200c4552813f0072034a258c2b504b1024e02d8b7b093212c404989fa896312bc2fc89ff0b8601b40dd809484b302f412c80b500b606f4173863d1516028c5518051064e12c439b8b7b14111cde0198305075517862c5855687570d142f185e1163e17141d544b1817a096405a805b037a0b9c31e84b1151518f6028832707fa2d4c2e286170c7a12bc20f83e102ca2a4231ecb7b149d18d602885fd03822e122fcc4af09322a3a12cc1bd00a202f419380b500b62df41738b7b04b217e404f89fb140628241fe8b530b8a185c24c860d87c2107a2fcc26d04de1d1439b82b3041208ea25cc03d020106f605a805b017a0b8425c863507c218341ce8b7b155a28141fd8615163e18640de85f9083d06f602d85ff0c7a06f2306c2e1016a016c05e8a510c7a26f43064a5185c218d425c80b5017a18340dec05b0bfe2dec5558a050932027c0de463d964a18f2526c619083d025e12a81390376025a516cb6b16a528360e0847c93f7016c2ff8b7b141918de05a805b164918d617082f1155106f630a830513f506ae58a841e816b06ac05a8a2d145e0bc40a78a38816b06ac05e8637064e01440de8a7501460bc41738a7f07fa12bc5a985c70b92156412185b50c6a0d1401b8b7b05f602d231aca79014627f431a806d00660d1404081e9012906f61788637017a18c42e4824300a20c9c52680a3037a025a526c1ab0c6e02f43188a8b0b8a185c20382e715122a1231bc1ab05c20bc431b4547806e2dec05ac017010900c658f80510576293450180b500da00c42a34a0786062d0a4fdc649068912e61708a6883570bc40d58a2d1472054c15a8a3083570b8405e82e714f60c9c0288a070c6212e42e3809f163e27ec5518a09006e2dec00b801914a22ae40d5808294a30c0c1f28b45006a033c52849fb864e01444fd8a0794fe29e41fe83e116a6171430b8a06897329ec02883270c62172412185b515262a8c0498a09012e06ec0e28abb09722ae418184a706892a4e53d89fb8c62171430b89fb02a60ad45488a8987c2281a53dcaa914f6054c15a8a92897306ac25c81fc806318540188a4c812701b40494a7d87ba128c5b54a6d87ba128c20f4a6b96f627ba534c2e7153d096654b8a0104b22a42527ca8b150a09644ff46158066185251bc3e71721281e255841e93f70ffc2038aa88c03180454b8a77029e2a0a16ac03307fa18545b982d484b300cc30a83fd04b126f602d85fe922727ec5378a6b14d20ff419380510066096430a46498b6a16fa320c617083d18f6194832715550eae5a283ab16a518ee051809f13fd18e62578499145e17fc51d460d8c1a2a4a31bcaa914f6053c543463593fa0c1453c462b87fa2d4a312c3fd095e2d4c5a383468c2b0c145a1460d950e0594554460b864e0c9451d46018c022a2c0a58a7e8c03054c0b28a748bff074c2fdc415027917e654384af1551179614c8b06886700fc21945d780ae01aa2dcc4950c6d157615d855c81f303c407c40fb81e203ea07ec0f101f903d607880f481ef03c407b42c985720b22099c10702650b5615d82d48af716e42bd456f8b7215ba2b2c5b90ac91756306860a8ba318342eb400b8c02002a2e5c6010b95173631585d48b07)) (q (ReplayFast.packedGroup 6 0x1fac57e887c8883117c299440388c606ca190c12f1029081608a82408407147c0bd828e823b0a9408e84f30479072e3f58b390f7504c63e28b390f0d01c65cc87d2805b29045288ac080170244155817303ce0a6c078839900ee179459c85710aee163c2d785610b16071c0e58203040a02ac0cc8193080604c423c8321088200b4038800a9737162c2bb4b9996721e6a5b7c4d309cd2b7e56d852315bd2c6e58d8448872b0e542218b6e971705dc5c54431886206ca5cbc171051d0a2614482850479139e2738092972b08f411f8045024d2e4e37b86f907b52e3e1ca83990f452e2e0ee8b7903bd2e1e02084e896e31f643ee87c500d22dc25c2c84901221fe2583c561160d2e0602f8aae96f3017c5bb485d8856133a167c7af15da2172021c043059d2dce02d813896e3024419a80b096df01ec5abc33514612c562218b1496ab0244415431f80820c7a5a4c16b022a090406180ee96730e6453d4b3187b62c8409b82609643140c28283da962b01ec0cc4b0f866a2c02583c06901612c0603d8a9088ff11fc24083da8973028c25c42fd86d60bf2579c39f06cd14ae1fc852a952b013c5a945df86622a52079c2950bbd01c60798070840f042c10342f7857a0bda572c29908b5264e1538992954b0a74579463780be18da51ac3f31549024e01a80928abb0a6c51a449587d604a2029c0530ab911f6195849508020704216847c845f08bc572437980920de222dc39708b52bfe1c880c7053a03e257ec39314f52bb61cb8aec95eb0bd41c78374932713c4297407383ba077c039899295e70e6407d446988d214ca576c07901f52b9605d84d68a570f742954ad783d60abc0e54abf963e2d0a188c31108d52af62318084957700745ab4ab98192031c38341af808206ba523c045148d15360248a4689cf153427341af87e206bc093480586ae201255bc03b148f06a45234ab5806e0212559c06304aa04e2324c6491689170e03285c2800f0c1401983450e6e178c003855901012ac620484828c6b01f438b409d80da02741958634955b10542414aab88620d4a554c06b05e51fee0e287fa954f01b404e80808d330c2c5a246218c422cc45a2465b8d3219e403c865a8c1b05cc0cc860d0b0a191c2c782498a7609240e44aa5846e049222dc07d01f51146228845b07b52a8e1c685de95430e8c078838d0b612a7e0be81de952b0e245184a9388b2113c1ed44ed89da13d41ed4a9183e22a2603480b284f30e3453d419d8aca183a0cbc19d04f2065a53dc29900ee03ea1b9c3f302550bf61b982fd06b529e60f28173033129ce23d81ca94df11ec587853a94d7106409d4a6989c20892533c2a31641294602f8138949f16841114a4787e2049a2ccc1cb0b320cb251ec185044128ce149820104d2045c1108a33033928ee1f881249473163458480fc946f05cc0f48198946b110c1ca8528946716842c44a3185ea0c3a515c4f10a6128a61b7835c877f04b427b8264826b04d412f400b80160efa506c45d08a60f6a504c4150275281630985c69407051c56245ed8af617b24fdc1b113df0fc409449ed825e093a4c9c05f0051244e100812f0aae16562ca81c88bbf031407c421988720c320cdc219033516662cc85de92231d1407346518b9a15da2f9c5f30ca10e0e1f9812485f30be41c147458ac615a231ec045024518ee1f581248467049409183c1001a04f20ebc3eb0c2106961a881d6812b0cec19f81a481270d5c51b403d80be00f2026c09313da013456b8095028e08cc0228abe8c1b16bc2c2819887570f2c5b7409594ce024c4f68095075506965a28b730b79025628b8aff009a2b5c049815513d9013604989ed0c1a2bfc31d8aed05a629cc04a860d15fe18ec576804d15ca024c4f681a50c4b0114312463b812627b4026816315c918e614784d789ae0842306c04d012627b40b38ae4886f0fd402482ce834b056455f404d809a105404989ed1326074c09e813b002e003430684bb15fe05a40b08aed157e094c0d2828f033e10dc0c0460d809a074c243804c817302e43064239808a08e4305463783a22e1a312c3eb096308d409443ab81ca2bb2165c20904c50136580809313da08cc1658aff009a28a40208abf02ba0eaa026c2cb15fe024c4f6804d15ca05340b1815915ae2bb455f82d3008a0254539404d85962bfc006809313da013456b81510c49013604989ed03722cdc52381bb009a01b404d8b8f05be2bd2165c00d012627b40aa816902ce058456b8aed15ca2afc022804114ce28a41658af5009e12c45398255027206ec0e88a4700da026c5c744b18126037c4f642cb812627b40b48aed02aa2b5c58e80df14e508ce04989ed04662bfc16584b08c4b0ad457642cb812627b44c983eb0252049c152862514e60b2c56b8151029a2bb4572819f0c6d0b2e03182ca8c6f264c116c22d051d189604989ed01c6037c576823514cd08ce04989ed132605540b4816702c22b5c5768ae5157e08cc00c806314e6037c533860d846a0332119c1a504660f040948127045a067c14741a5834a08c409145c3883604f2258cabf02c2057457f83ab8a2e2bb204ac0df14cd024e049809515ca0bc457f814f0961024e04982ed15f9024e173809515ca28a4054809314e62bcc0198305012a2b9417082f115ea2bfc02984af029e0eac3068ad68127) (ReplayFast.packedGroup 6 0x201a02bc1ef053e1ef4023877f01620b1c2088209047a08fc3c382af053e1dfc14d817303ce0adc02b8a4700d2115c4d344118f0e0abc14d817303ce1e6c3c3805700d209b409789a516e628fa163c1ef058d081614c823d047e0454061855c83df104414f80b1008e155c0f78205041208f411f8115018615f43f689c5053215fa2bec1ef053a15f42bb858b17c218fe03b81730325155e208829f0162011c15b81e3040a082411e823f172a045406184270a3213dc2ab829900ee15fe0b9855d97be03d22abc0470fda1f9c14e857d055e0e942b886470a7611ec3ee4205853e104415b81e30162011c10287ed138a214414c8173055601a42ab80f501862e822abc26d0aee15d42c1856b16910816078829d040a01dc0b98b390ae215dc2c58193022a08f40ff85af05562e12102c0470fa601a4136812f0aae0a742b8857f0afa05ac06182048aaf0aac2c781cd0fb910465ee8815008e04c42ba856b0aee15843e28077053e02c42ab820d04120adc3fc81e300d22a44136832f01de030c1208115102a04c42bb858317ae05bc21c841d098e146420885068aaf011c14f80b1047a08fc08a8815026215dc2c585610f8a0a6c15b81e317b2064c1bc8a4702e22a44147832f06f60e0418a455396722e7a1afc2af012229ca058c4f101610b1e5d58786838f07f415b40b1901a011c16387bd0efe0a6c0f38173055e2eac0588057853e03fc5e0879b14a204bc13689a9038e247c02b806b16fa16442a5803b174502c626f80470efe079c0b9835f0f460a6c3d7839100d21ea423d8ad70b22165c31f85530a5202ac0588439032201d419780b506f20b9c4d1435f853615743218b14858f203414f80f1058e079c0b9829900ee0d7c1578069015615842af85770aae161c07a81ff15c6064a1afc80d012221dc40682af101a0b1c14c807703ce05cc59c85770b16064c08a85750bd615c41cc80f1053e16bc0ff823b0186024426f886f162221c2163c29f09be011c3f68b2d17ce0adc0f187e100d22ee403c87d900ea0a7457f80c70aee15d42bd85610bd619140588529065e10e405a82c706bd2f9e02380910fb9203626f8047102a04c42ba85eb0f0e0e644064be585322bf41674be38a7a1eea5f0c53d0fd507be0f781e70fd52f7e5cd8192958b057c56249d98af627625eecbb710292f6e03b8bb8978308245e18bc104c527163f680770f7926de4e289b702be27225ecc8150f8a2f5c22187fe97af20543c387c502622f5603b8bd38aee162c0cb4bd18aee01dc5e7c1730b16064a5e6c1eb03e21f125dec335012202ba5dac4190a312ebe58180b28e8b1d140774a0387262eba407c80f1516280c4e9480f901e05540b08a74975f031c07c4ae3822a2ef256ec05700b6076a407c9b90292270a023c277008d20364068787101e031c5884047854a011c4f1c1f5056d119e1e683d3090501665d78518808f2ed402c804704122b7222bcb7d00720064067404780b2119c15284690a362c4c0f184f113262b742988457035208341058377070a090406180cf002a003401c804707b604e457189e300d226ec4ee81491389278e205840900d2278c29a89e095c7109428c841701ba0414179808f065e01a413680b10f3621142af8563179113d620a848488cf0a9427a84670a5d2b7615284f1132606a411e49d7827628245b9840f13ae2b740b48ae2979711842644bc980f203da5e3c29d15d92f1614e857c936b13fc06b89b480b309dc02c4bc38412097a02cc05903ea2ed25ddc56b01d9016613b8058970b01a45c28bb893b3191429449d593b2148c4ea4abd957a06c202cc059176b0a9415b4bab81221ea259bc935113605944534935913224d40b4893c8adb187c2244059856a01620cfc5610ad901665da8059166e08241528263083204f400c800d00be04141be828f033e033c11d4b37976a01645d581fb01b6097459b851909be14f43dd888310fa0e6457f80c717752f0620c805f02792ed602c8a5116e607ec5d58bbf176a2eda5dfc44d00d209b44d24bbd818608ea538c0d714e12ee65528b03015501660fd8bab177201625ddc5ed16212ee61048261054a080c08e85050a0614f45c94059975601640fd8bb78a7a204a488c29d122215f202cc1fb1756113402c89a8976316a42b849a980d22ec24d3c9a90a46269a02ccbab00b22ece0fd844d8a7a213a02ccbb3089a016410580dc976704bc0fd8bb3176b024429e8874976709b45388a3f01ae015c0358b7d0236090428882ed1596220c2558ac8889b0a9402c844d00d52c3623d83a7039a2c3429d444d823611325d8c12f04da27125d5c27717552ebe27b853a97571bf437d82a5056e07d40fd87bd00d22eac1048203023a2c84131826101aa036c59b88850a32137c43f80c7072603a458885e90ad12eae444881510a20c84136847717562eb65b98a0913c12eae444881508ee121c5674ba980b2015c0824ba780b62dda5d2c5a90acd19063ff812f108913f62c785a9039214d412741cd88f6073227dc4fb09fa15143204b49825e2d225d1c1ff0475073604881cc889b00e411d432186422142225c46113250eb622683ad08952e8603b80f11742064c08a823b03fe16bc43f857115f92e862c68b09173f2bf443f4b9d88c606d25ccc33510e9290619f886290971f4c57e884a88f3))) (q (q (ReplayFast.packedGroup 6 0x16b61cc8069018a1d14079417d808e1f340f8807710e2284c5b2817d1506003401b87e7139a05840a38ad91582103c5bc402d8016011c15082b3005a04c641f885104d204d2016c00b05422f341598047005a1e443c3879b0efe0aac1348173126616b2016c00b05422f3443880f105660a4455b802d0ff21f4c57f8070805b2f3409882ab0059070e14a8393019603e209ac83f026a1fb44e2811714262d94541403980720332005c00b008e0adc0fa81c3107e17863de88510fda27141008269052a045c062863901e9070e00582b703ea078c4ec81c310e20eac1008be1022e2f8c208c2970df22ce21d5c0470f221f3441e8077167215dc2b08a9106430cec415424380ee2f4c59c41c3808e20743cd884f0fa601c421e811717a904ee02386b70fe5012602482428017011c005883f102a1ef4428820103d60aac0788295056e04ec0fd87ed138a045c0b981818bc2064a09dc851008e20fc134881503d60a5407882ab0642222403480c508ee244c0b88bad1242295c567828f01760eac108400b808e10445e6800b103a1f4c3fc80710f360a5c57f400b8822060415b88710386002c270813103fa2f3409d812f0556247c2d681730fc104c602387f30f8a1e1c0988201052e045c37cc0c50c7315d42d0822083872f3402389530c722adc37c8ad10556294450485ad148a070c577402d825e16b40168ac10386275a35bc7c5022e2f5a208c41117660ada208c181008e21c435b8a1d056e07ec5db8523082204bc49089a9159a06a40d08a77051e087c52b8039169504ee523813a943b0adc0fd82048d6f060443880470df204bc568841194d604ec20785188303060420884df0d6e1f4c428879b00ee073c21e884f13b307e415b46b7808e10441c1818109be0adc0f181f90d6e080413489d90fda271444481170526088c2d1858b032e129c25080bd05d62a5a4ecc4df056e07e435b829704d208045f18be1022e276459c46b7808e20fc3c8883d0f9a01dc21e81ce8c73011c09787f304022872005c047107e1adc35d800b0f2106062088bcd10e2011c55b818115c60a5c31c87d30ff201c43cd8aff822e2f42571c7ed138a0c8408b8a1116ca29da31cc4df008e1be4157812f15c6247c3bf81730b59060609d81390c720f2400b818095c703c409782af124216b40b8828f045e031452b4ab7808e20fc35b86bb0f222074005c00b0fe516b614b82010b36244c2d6853513d9287614b87c50262045c4ecca4f0ae921c6023860a80171f34005882a8c1709b4137881c8823278c15b81e303f6182c0b881a108211be63f98787052e09a41008399018a03cc292cb17044910460238525107e20543de885111120a5415780f1082114960238bb7055e11342928b7314d6294409c8063177e024403489b510e1149609781ef052e09a4100891f159a244c2d78525092215c407987ba8c17011c31c80470c1620fc3de8851064209a4062892114ae08bc147460b808e2edc305844c8c73294409c8063020a00641be86388c1704bc0f7826912420a3c26b89a909db004400c806a882311dc4894205808e07be29e883c839f0e6414e89d9154904860db81b3011b0104305404784ee011a02bc00d019d011e1028121008e015c153851b041203645898411039e2f0c130808d0a0a13b2046c08d03dd13b6153801509da154e11f8045047908162a98121054e011c15b86f90a6214bc1cd857f01120d3455b820514392ade42a8b9910d108161a6820510aa2adc120845715c52ade55b8ae380d2267a539c017001a021a37cc4f102411bde01180150105154e02b8121054e13ce0fc84eb84ee0ada102c26d109d048602381210fda1bf437d80570aa6082443781e3053e09c40fc80d901b6222403489c50f7a13cc0bf8b95047a08fc10283eb16fa229c25088a88243015c2a9886f008e082414f827103f2036427980db00d213ac5ca823d047e04845be86f7039e02345e146f7915a148c45444f387da071a275c4eb09e6082429e86f90dee2cc22afc33f00f602ca2a9c05710de07e40238a730fda27143de888910ee0cec548855f0ac6154a539c06910de015c0fc853d14e52b5e2b08a9094e7213c5398a9f81ae220a539c047109e072c1368bbb0ae921be13b886e826b07c43f640db81b604d21f6c3ed08d9291e2108bb4947f044408781dc94572b6c5418191142507be11d81ef024d269e1f8846c934b13fc29d417f841213cc2758b3081b3147c0bf402981b6036401449a38fce018c0ed486f853e0ada406c1f103e61faa3f3c7e703bd05f65b08083002e05f454f87e783b610545bb464388f21eea2dbc2a7145515fe2ae877f00f21f622becb7b006e005c041455d80ee2d7a02bc27700ad0b1e0978a5481d715ac07541ef84760fcc11f41c7847a0fc45ca40b1858e1f6202bc057054e02c402381c68163015c05882a70a5e116402381ef0efe1e1c0f3855d09822e54104879b025e146415784f7161a1ea22aec05708230a9c15b4205972e08120f7c04703de015c15381c683df015c15380b10a5e110421c81ef08220a6403b81e702e62f942abcb9b033110460588057054e14c41c2852f0872110402384110abe0adc0f18b708823011c3ec80790b6e0b1e5ab87dc83df02c402b82a70a620e1429784390882011c3e287ff00ee2f942bb85cd16ae) (ReplayFast.packedGroup 6 0x21f41008269055a032c2d7822102e204540d984390af906063dd829501620a8409b846910d22bb42bb856100f2078c0fa8813177a21d209bc88901620a84005845b089a09a444487bb153e0efa005c2b5001504961c18a3b0a5d036e13789ba8163036c4068047039614f405887cd0f2220fc151829900ee146c0e6883315fa15c42bb85a90ac2162c2a88199032e05c413e827f051e049440e8137104a157c19f8161028e12cc29a815d049d04de02387910f9a0a8c4198077073614c426b822f003e004400c808300d601a40638998824b011c29e883f05461f340e6879100ee20cc57e85770b16065c2b0812502ba0c84059412584ea011c29e883f0f9a0a8c0e68791053201dc4198afd0aee162c0cc8171032e15d42b585510ac2146c35c86bd024a035409b8089104a157c19f8161028e12cc508853504b6288a092c069018e039a058c1cb0a7a07f42f082a3024a1dfc3e987e1040209a41c981c308aa15dc26f85cd0a5e14c421c839b0afe02c2092c2a30a362034023811705260814142879b0f5e0804134821f0aba06041cd81250a62137c11185a30b1606540b8828f09ae08bc008801900d201ac06489aa843f0a8c3d78285019228ca102c293022e0a8c406804700ee087c21c81970b1216342d08b0901f6212c1c2820104d214c426f822283fb072c10281fc826f0a8c13a840d012e04dc132421f854614cc29780890706282c253834d017908161518275040a1dfc03487e1052a0314137874514050816023811704de034410282850f5e03245258a3b14c5081603b80c514962d944fa41cb901a011c3dd883d0fd60a5408b8205111207f40e5844d048615d410082690a46293a102c7eb00ee011c41e8295054621f423c80cb0aee15d42c585a1032e064c21c827f045107f613a800a81b707f440680470c8614f406d87f30f9a1e4441f82a3026a11dc15781cd040a207206dc80d03fa190c29e80db026a098402382a3056e182c06889a914762424298839b0afe02244f989ff043e286a484c4df0a26271408b8a491516031424b8787052624224e2c77f0fa61f84489c20108a9242608b81731212292448980c50f3526a6299852f0afe02242898a190942285a09ac2a308b5036e02387bd0fda2054078829502e611dc15780db122604d413a88508c87011c3dd883d0fd6204c14a80710b1a2c2432144d9882e13624d2c0c91621254e23d832c92670f2c5b6491184d60892438c2a9051d218e1f8846a88ab0a5422a81c284a309ac12846f9869a297231fc29501e20a4231ccb1701e5183614a80c50b5b18e4079403f807e0332016c29503862c5c016459f855a149427f80d716b5166e43180790f69164e3c880791049160600f8011010915f643a8b5710d104ee14a813a8a5b09ac11042298a5e137c11442cf852a070c1674525874a2692277c0c90f5d1196154846888b709d415b413184fe07fc098432d85ea0cd4196445581961492208c0210026020a0c0c39b0301036e03b80f101b51036282809687570e5c5ab4369962e03d20c0c46509de14b204bc39b0a6614c422a8465012d036e06d8180843710341ed4217801a02620c0c077053203c407a821b042e060206dc29301b50a5e51b8b9b08b50a462d0859a850b10e421f85330f45098615782ad0ff108561e880f4840b05cc03b829901e20664306858d06d22c2453d41cd887210fc299882481d703ac2ba416f8b4228f206dc5710aee16bc2c580da8263098409681c881b709fc10a81928017011c09881cd0016078c0fc80db107e1ef403487ed138a222414a826f018a045c07a85770ac2160c2c58a9102de128c0cb40db8262002c0fc81e3039a0eac1378be3123e15dc2ba858b0b422f8414b8204801707340238411039a04c4005804701b60a14034877f04de07c408b8290850b002c09881cd01b60a0e13785ac840b045c03b887104fe064a06dc0470f221f340f88077167201a41028bb90aee023c2b080b313b20a0c14280db03b620ac09b832705ae28542be89ce839b04c40bec2a113c505ae1f8803b025104c6098816b0f7a011c41f80c504de01a440a888908ee21dc243809102f905ae5f1804702d607bc5db853d03990efe03481d9818a24420e6c069018a121c43a809108f605f65218a6503b227820b5c26f040904c6023817d03c607ec098883f102a1ef43f689c5052a01c42c68b090277031407a413182fa07ec0f1800b02621e1c023879104de1dfc03487a9055e05cc08b829701220e9c1af8a6f0b22164c27b85870b3e16040ca816b0a4604b411181ff04c104c614e81e3001604c448f85710aee191c2c7858b027601c403482af04de031448880d50fba11ec1d381cd077e14ea09dc26f027504c60f1813082fb011c591817d082320fc137813482fb2c8c5e6804702fa1e443bf811700d209bc148c9cd06322a0a0becb23179a05f42d681308277247c2ba85a1053a1f1409d80c5022e148c115417d84de04c602387f30f9a01a45aa8bda80e3045c31f402d819629a2005c00b008e0a84159813100160acc1508047005a1e443cd877f04d207c408b8a83070628ec56f402d80160acc150802d050a0a44023817d0df21f4c03881f1022e01dc2bb858b032609fc3058410923f0e640794871822e090c29182228df3002c142802d05420acc0be86b784d2)) (q (ReplayFast.packedGroup 6 0x15605c805505d625344c682ed114e038c12e823881c70bb407188a684ab12f4099423982a224a2072c0b900aa0bac12a894d131608e447980e50809095605c825501720154244850912ad12260b4840585da1424457425592aa05a437c40b980aa145405c850f132d02e628a805505d6143c4c6896b07fa157c202841f0c322c7c04988f901720952202c4a1095a01342bf894484ab241417688af04aa037c47c43e78942107a0e8c55f07fa2daa02ac48900aa123420282eb0a2a0bb427781d1114e22b41f0841f0c32185c58f85c50126014c44880b91125074624481d104ab08d406841d180aa1224277851505d607444c588f307ce134c04983570b7617042e2862f00a623fc27384e30426148c4c383f109ea04a44948011001a095406e41d18a2a10141f0843b0c32185c58f85c500a605540b385510126240c49789430af2095403184150afe0f0409c899503a226422a8c16702aa23a447588ed0af2095403184150afe0f0409c88f711ea074618f81d10bfa00ac45844ef85da1454246840505d6258444f855f083e185c2e2805311f605544918579082a14d44b3443b891a107a164c3e109a6107c30c8b1f0c5a168c5c882c909c610ec454448980aa13bc1758489097a14d44c444ef80aa0bac277816905da0a5c25e855089df14d44a884bd09130bb414b40558a6a0bac28d805512c226242f28987091224f4099892905da229c27787bb0a2a262c291888709fe09d442947bb8f7624a2277c2ed114e13bc291898b0a2a1eee0a8894c89df146c2a084ee89130bac28f8489155a24a2244c2eb09111d3e291898a8bcb147c28d81af07e215fc23589a7119224f417d8183006617945a285bf09ea156c4948aa7007a23822f2c3e70e9e262a27ac57f127a12260a682ed114d015629a84050a3e146c02a896707c212244c781af07e215fc23588cd12820bec01984ad03562d12244c3e1080a128420f8619163e0bb4455802f0056059c5a288cd12820bec0d380888447238c4b2805107c228b2099c51f03a613d202ac4050a3e121c1e184830376105402a86170266248c1f0841f094212b4495857f123904ce202814f0266107c250815505da22a42bf889882670f841ee85e480ab0bac02a83e107ba157c49189650a2a053c176857f044501562e28489080a1eec02a813309fe101a3ddc92305da225c0b3891d0afe0c7c49588b9094206ac01544b1808a12c23d9cb070c111ebe4a7816911511d3e11c851511e6253417680e5114d1be617688ac8c93053449646438a6a22ba2a8c53511550c7618a838106f615fc2a8831c862b0e041bd8317035e0c52320c28d050e048c09483f1036d188610d810d07ea184618985b98b7224a22aec38106f615342ae831a8c1710b424784488bcb25942bf89368bc3225c0a78898843704341f5821a8b73053449e40e381c62532283c02f140d0c4e28f851d05860c4a21dc43b0006184a12ec51d0832097428340b9808a02e2188c51f0a36123425784a5114a0c4445445a387c22dfa2c9c94509a6250a10dc51f0a3a0b0c10d45898082069c5ae457f898615fa015c02b07ba1a622bfc51f0a3606a44d340e381c623fa2bec51f0a3a043416083f507b515ce1fe83ff1249157e1f083df12d10d2618183e50c920d22046c237011915760d383788aa3069c5c34407880e2d42292c30b006618842dc44ef80161dc225cc11704de2a0a0aec15d1382277c0a289ca82bb12e40ae8151150112e654c81471599015e00587528033006402b44b381ee11e62fa83a888d30a8c297444185461102226c29501f110360fd8bca87df0e5c5e443bf80a212e21c5c38b171d0e3e14a8aa280e728fc039436382b6050c569434d853203ea19fc9d1028e2b0a189c41b07b5010e18980428677050c0ac89c6850b0434142422d901e08b449e88990643055448e4297852e24d2167c38d0bc90a5e59b816302ce2532142c111036509961f8847084c30e241c3874e84b70e341c483870f3d094e1e383d508e1093e1f8861084630e2c1c683870f6508be2b18ae480870fbc021422d846208b2114c229048608bc0a48161136d090e114816902a626da117c9bb02aa29da114c229045e05140ae89b6845f2b2c0a389dc84532a5c53f8151137d088e11189d302a62732111c15502a22b6210fc2ab13d9085e1cf8362840b01f421f8bd315c907f603e843f052d07ce15a8a4a839307940b981c883df0de451d8b6501690736147825303b500de01b8b58801f003c10b413795ae15da058c3a70122254a005c047001620f40f980b103de20fc2328825067e011c232882510660e3c3c8859300d2031c0598b0301ed002e005813683030ab4292400b8162002c0c082a108d207cc02380d10276215437c41818162002c15081f508d2011c068813b04de060415a81cd00d226c20e6cb730a8e295c4fa864100f21e1c097879a83030a84137827508d201a40c041cb89be11520c0c13b008e03444d881810f460cfc1768a5e830304ec3a282ce82770314277400b81620a8429e87bd0016116c29e81f30542011c03480c5030205dc43b833b027601d42b981b107e204a401d8045135d04ee5d7813a830314f442882690402205423b859f110904de3dd813703020a5405882a108d221a457685750b4215dc2e68571072e01e40788135109e) (q (ReplayFast.packedGroup 6 0x231c5c381a7127607740df814d029622944a582590a92189446f898311e20cac4024133820e0f9415d80550b7617142a284f9080d0396003802b12fe01444c0842d01460f941f58315002a13a40c180e5063e231c18580550d9616fc23a856c81cb001c015897f002a13a4146828701c90146003802b12fe0fac28f828d0a3a0a1c086840907b600542748051097603960db82b7000e028c015851b0c4a0234478898306ae034e29186f080a3147c55840078a3e001c028840908f9027e28f851b096a11aa028c0a300a20c0c182809f130e06bc464409f81a6001c0518051060a147c28e851b05a6027c0d783f1117609744588353077e0c9c1dc409f800e034c0518051060a0b4c1fe8303013e123418383270445034e00380a300a20c0c182809f091a00ac18a83df130e232c18f858907e6238c0e88238813f00ac18a8035130e232c07283c3063d014600380a300560c54168851b00a200d404f89870266034c49e803d095224a4436814b05e625342a4874e826700d44c3813303aa121a099c13312520f9447083c30c620c7c2e388c9163e015204fc02b05a20bcc01d85d70056014418a84ab000e0eb41e18857063e0c9c04f88b0875b014400380e585a6034e28f828d0906121c20a81da80a3001c051802b062a123402880d3035e0f7c46480e505a622c2183c3fd11c6011446b841502ce059444788d9073a15e447388d314fa014a169c03d05a624740b38259112d0b4e0aa814f04b2226212ec8bb029e22e2069c051091a001c051802b062a147c268806d01a6039412e85891172055412c888c84bb235445881550172223a072c3e107fa2dac11c40d38a36261c4648041034e0c7c5ae83f311c2262c193852310b1014624680a300560b44028809f04ba238204fc081014501b60e98415091501460288327013e1cda022c8e111ae053c46a40078146001c036848d008a263c0d788cd08562624040c3fd01a50116036848d000e00ac05183150a3e14740868303008a22ac04083eb068a0c9c47280e51282058c0a68951125a189416988f701be2402072c1b9125a054415a895081030b44179404581460c0c1f2843900da001c015831507020df41bd837f008a26242658259166608e42e38b1f00aa02e44664045891a147c28e810d07d60d14193804480db001c01580a3062a147c28e810d006a263c18180e513120fac036894109521b5c1ed840f125a053417888aa80db0fac01a898f06060f9428d831f119a00cc02a85bf0ab60c1c45580a700da23940dc892d02a2254431288f701be03fc480406d864e01b442b8859087a0202183c3eb063e23341c0837d06f60dfc0eb818304b22ccc04f806d01010396051800700560c5401a898f06060b4420e84a310ae0c9c179804584b22392003c02b01460c541928425000e0eb401a89870932215c015831501460b442128325000e0eb401a82f3060a232c05c83b1060d00d628f851b10c5001e015831501460b4421283250a3e147428d810d091a12240d783f108e20f7c0c18007006a283436582f3060a22ec0b288bd0962152402288cf06ae1b7201ac0a3064a06bc015831507be147c28d83f108e2060c00383cd006a0c1445d816502ce053c45e888d117212c42a4803b08320114467812911a2012e1098b6e806b028c19281af00560c541ef851f0a360fc42388183000e0f8416882f3006a2d1458f804a800f232449e80a9000d00d61ef83f1035e00d401988b501ca22ec25881651179012e19284010b8e2d4c02581bc891300ac18a80a3098e1096192851f0a3a04341f5842507b61b2c18183050856147c28d846b0dc6232c24f831f127d0c1e14681dd060d0eb6181849310ad0c1e495893f093e06fc40440a380560c5428f851b075a25841f580a312ca10ac23540a3875a2584015895d0a3e028c24684931562259a051c02b12ba028c4b383250146259c20084890c4e172c5a9804b009e12b2051c0a308720eb44b083eb0056257418a851f051a1474143810d08120f6c00a812709c623040db830709761b5a271c3ad12c20fac28e851f081200f44918abb063e24dc0a684ad837a227a244c3ad12c20fac015895d062a147c28e810d068a0c1c460831f126e12241fb8409081e259c491842d1705122628f851d07b610ac371434590ae1b2c21183da81470eb44b083eb0056257408688db064e12242e485b501460d1449b831f11811226028851f16a617f41fb896708fb10ac24140a381460c9c28f851d0a3616d4311834708fa259c20483db077314fc37243ad8056257418a83fd075a236c11c85cb0c360ee449b83df14da2592202c15512450d16183809f06890f7e28f851b07e206a423843b982ca059c2578947113e15242af841e875b107401582d104bb0964179423980a20c9c31540e58a3e147428d810d035e0fc446483db084611aa071c51f0a3a146c08683eb07b6102c211846b009902e60d38b6680ab00cc34c404586060c1447a81af116900ae17680e500aa0f7c1fe80b905d60a5c2bf87af0a46128420f86190c2e187458f862d0b8a00ac44d889f02a6024c44b8891008a038c22283ad0772060c27282130245038e17d830b111a069c31b8a73111e17fc2fe88aa8057039402a83df017205a40aa8947124200bc0158b45117a0bec0d3863714e623642ff85fd12a1) (ReplayFast.packedGroup 6 0x228c4b8803b00c223140358007008a25d402d857300b90186030809280bb000c003805d12b5024e0038971127217ec052407386522372022c00712b60f84001832f062a06bc1ef803500a6231449c848d030600cc18286150b7e2c7c2ad8619154e2374052803d12ee0fe420f402b80060cbc18a810d0056011417088a907e20f7c18985e080db053c44b406180060cbc18a80b880a324dc0a78922808b00ac1618003065e0c5428f828d0a3a04344c38961035e0fc41ef88c906260f6c49e83051252104c054898903ba06fc394402b808a00ac16180030a3e147408688a71156227c20983db07e622b4028888d00c229b430c8b1f012622440368897029e22640d38b65046a054c44d406d8826019416b4061914e0ffc1fd8897115e01942ff8aaf052d014618184a307ba18542df8b1f0c3e186420f83b307fe112444b818f00ca17fc44c402b80060114453889f07f200ac44c8051111a017630a8b1f0c3229b2028c003113e0c0c239832f062a0a3418f85890782223c19482d700ca225c0f087fa8057000c022889f06060ae445383f907ba124c239843905860cbc18a828d0a360a2c1bf81e3014614942658801111a21b401581dd00820a5c0308b1d155e01cc28a80c1115e22b411a82c909c2209a022c03b00b900ae0f18473051a077c2e1880103820112001c007000601b4015809b00a225c204dc21b05de228a015c06d000600ac003851f0a3a146c086810112b625c415c83e507d6026c312851511de25e404983570b76041c06983da820f0fdc204840b081e25dc4bd8925085a134c08385448137001c4a48109000e2524015810d0a3a147c1f583db000e256c0b181511272249418e81b9063e2374462830b0136198a084c40f02a22492036c00300da0b6c00382ed114501b60368003000e04044bb816702aa24e412a892482030b6c00140e382ce0c82036c00300da0b6c17683f90056123c1ee800712b624e445180e30356015446281a7011a2d944bc8235012623ba071c169129101b600182db00d9028e0dd81bf0b86225a036c00700560f744ad8525118a053c0b389250762228a015c00705b6256c4ba83f10afe24e403689710146228c01d81290426038c4bb849b02ca25242a4823512f200ac47740e38146228c1278183035e2314019806d12e215fc49c84b7006a0bec5a185bf0ab62a9c46e803d014b053c49240a380da25c42bf809d82ce24e2036c57f127206bc46283f10a3e147408684bf05de228c052814d124a103c1ed84670cca19c423a897680bf2ac44bb405185ba229a001c007021a0c544b6821b12fa000c4bf83f107be0c4c025c93b029e249a001c04b12ba001c4b6821b12fa0f84001894b00a226042958619163e015446381a702ca24ea028c0031296001c4b6821b013a25f2001c00712da086c4be80511306012c0c1895d1116017c4938b8900ca091412b8985000626042ff893b05c2059c452400387f6134c1f082b9085a123c29586190c2e14e429b861d163e184c319860b088e0424001810b0a020bfc1848527034a2e4202fc00712da01444c1804b12ba017c08f821b12fa055402e88a480bf086c4be83ff020e0f8415c82c30a3e0e0428e837d06f6043426c84b107b62614478841309a6024c585898080a3001c4b6821b12fa04341f9831300bd012e003896d043625f418a804b118e014c4bf805100da252a04ec16502d2054c49d88a5137a249a036c16905c22292029c51f0a360992028c95d07c2015458f86190a1e26141fd83e68097001c4b6821b12fa25740d7804116ca25fc093821307e6260c025823511e21284015404b800e25b410d897d062a038a015c3e10126139c58f83b51499001e01583150146001c028897d07fa0f8404e8983009625fc029806d118e01045b2812701c608d447880930b762c7c2e28619020224ec252841e82030ff42c488df0bfa260421d83c281c7252c0b48165114a02e449d406d80560c54051800700a225f404e89830096014c4bf83e107fa147c02a8b1f0c32038c31e82351296054c0b28927127614ac036898081c70f8402a8b1f0c320c2c4c1851b11e20d5c3ea8861087a107a025c1af07e20f7c49d816702ca053c452894b124e00ec1ce84b10c82261402588f080a7060c051802b000e01444be83e112fe014c4c0842d091e038c463830b16360152071c007005601444be8041034e24ec0b3814f114a04044934053800e00ac4bf80a300a225f41f083fd01c6231c0d3893b02ce05940a784a5114a252c493839d082a26142bc88fd083e2da402940e3800e00ac028897d0a3e0a34143837d00ea06dc036892702aa229401d82590496041204ec3e10a3e0fcc04e893b07be0c7c4bf88c7061601542df861f01c6060c305898100da017e493815502a6017a071c3f3024e28d401d894b013f05a4452409d82ce059402fc8a50a92252a028c00700560c5402883df1276017c28a894b02c60bc4452405f8056001c18a83eb00a2027c4c083df127606bc463809d11be147c28e810d01c6103c02f8b7707b60054094827301cb0a1c15b40e3800e00ac4c1831507d6014404f898107be24ec21c80a3051a249c0ee81bf0296252c31288f106ae1aac29a80e280a30fac00380a30056147c146851d021a25fc0288981080210b407283db0816103c4c289270266))))) (q (q (q (ReplayFast.packedGroup 6 0x280a052c3a90bea0e3a04dc09b0d960ce433140a384da045c100860c81370cf4198866481270e341c48680811b0aa4230852e80e3070c2f6835c80bb0ad44dc4027804e1a22015c3331461009e04683d3079a0f14013801d002a0f5c015809b0d5e01740388093172609d4066813d0d8e07b416340938056009c00a80cd00ba00ac35e82750d8e0804049409f88c2299a049c07100ba099c04d86af00561af414a808d079a0074049822104ea04f4363812f14aa056c2158a588127017404d86af00561af41e280150b4a2c2413a81290d8e024c15581710c7d024e04982a100e200ac35e8295011a06cc0d8846100ea1bf41cc80fc812701c404d802b01250276148822081270f1400a812b0d421abc35e808d004e045c0f280cd149101c615a805d80ba02740f180930dfa026c357802b0d7a0a5404681fb088219b435086d100e201dc1cb8a38813b024c37e82a3056d024e049809d03f6017204ec6a1013a01dc336409d81361abc0b981e3073200ac35e8295011a03f42bb858b022e064a04dc09b012700ac35e8295011a0f1401380150cda024c15b82a305421bf4350812b0dee0e645e280770af6191406689f513e627c410e818d0a51024e336808d079a0f1400e801504ea024c035812916ee01a44d689af028626aa04dc1f900b9024e0138015019900ae109802a811b1a24062802a80e709c415b4067853e019a036c39b0b6d019e1048271047d01960f586b280c310ac268405f818e1b3a02ec00b0cd9016e19685db0ae1015633883390dc5014e06384b280a3023c056404f83ea2c62026c3d3079a0f141eb804b172614f437e404b8a8214fc3804049873614c2022c6ed0a821ba201ac29f09e500ae33680470d79001e1e083c908dd000e00182e30056001c4be8035000e252c00182e7013d00d60038003008a00d421b82e70aba22940b3893a808b0b8c0014035800615f401a840f000e0b8c4be4035800e000c171803505ca25f201ac00700060ad4171804a80570b94001400780060b9c0038003005600d40228049043618842a689868093000c2be897512e215342078050808b00d4001802b000e01144ba854d0139011616c8002806b000c015800707ea043445488a30a9a086c022402b8056012428f8003058214741fa803506a615f420c840f009a059c4c48535131901364a085351289012628f8003058214741fa803506a601542be4035800615f41fa8053006a2264188849f114e1024455403580a600d4257849f009e000c026857c806b014c001857d0092016c01a893c80b7102424e894080a7000c029805b05ca24f202dc0030afa014c02e805a809b1024026405d80060534172892880b70a3444c8897114e10240ee88ab064a06fc211880880a710740018049006a1782022c899114e0c4c03640078056001c0228053114e2264036800700a6000c2be83f50582147c28e835300ab106432188aa80a70b9c0014045800600ac003857d07ee107410d8409081e011417488a3113222ac44b842d064a06fc5c685bc8057000c197802a80a324e40a68924809f19244a040458952124c49e84091281001e19780030056000c003857d082a0b9402485b9006b019c146829702ce08b2003c003065e001c015c55d086d001e00182d9065e0b9403384390afa0fdc1bc828d050e06dc26580070952059c0a6892908320a5c0468971131626244c682bb009e0f8c192842d09a62d4c3708a04800f000c172832f0872132c1bc828d050e06dc16c80670afa0fdc0248939128224f415d804f064a10b424983dd16a61b8414b822d0b8e023420c85930c25000e00380510056001c10d800301c616e2001c035000e086c0158003065e0c54022896112520c0c0298151129a14544c5851b0a461d5a029c007043600ac001832f062a028405388e10b122322022c02b080a000c01a802b0a0e2c7c30c815502d2248453683fb0a1e24c201ac035000e0114495805180ca2c92022c035000e086c4c38155005500d601a80070436000c1978315021a06bc1f883df06260114182825d11910116086800707e20c4c001832f062a0f7c10d805112c100d6001832f062a01144b283df00690116003821b0056000c1978315021a01144c383f107be1842026c14d12510116015802f07c22d0c58f8619000e00ac001832f062a00d40b4815507be253c495850f00ca17fc026898f07f6126420f4035806a001c10d802b021a24f449f815507e20c4c48e4035800e086c161802b00060cbc18a851d021a059c0a68987125200d4029841b1419001e0038003065e00ac03382f2800f00ac003895b005e000c1978315021a0fac02a897507ca0c0c5a285bf0c3e01140c1805d12ee129c02d405d89262dd2022c00712b6000c02a8975060600ac01783e5168a16ec1f582b90a3e1474086863b09d200541ed840f020e24944bc8151046e2522015c003065e0c54003851f0a3a043401583eb0436256c451804500aa25d4181805b12ee0d1412c807280b7147c28e840907b610ac36b405580060cbc18a842b00690116003802b0436011449c8003065e0c5424684a9006a25d2022c02b000e086c45181d70306256c1f58003065e0c5428f810d07be0c7c4ba88c507ca0c0c02a85bf0c3e0114246849300bd011628f851d16ea25dc20484bb0dae0f6a015c0070056) (ReplayFast.packedGroup 6 0x482080c0f3176205fa07cc2bd057e16c207bc463009d025e23084cc8027004c04b401580260052052c01302510266009810a8107004c084406b80260402012c01301f1008600980f68037142c298401380d6004c01281c10041004e00981f9003604ca009c0130266004c00dc1430035008600d8132802707ec009401b8a7e150437f401382860acc0a6814b07aa0f3c00980210106006c0df84851626026435386ff00ee11dc46640998036052c032c53f0015006e1598b130026008404182b30322050c15a814d02960f541e7810f00360e0404c848b014a1304262831b00ca22e4089814511790296052813112520714470419186f62c4a0a6c6b10a7e1ab20a5c1430ce614fc3344131826225440a2892c82870acc28d8b12812f0a8c04b41418a06083c13140dd8022003406e412984e604a205ac3390169000e0018140804f0e4c01340fd850e03f2098c0031231044e00188b682230ab427e410d84f604c2083c2670485039610784dc819b146c43840b583ce0244167409b852a2bb2032c0650345024e06289f480d7146c0e8406580ee01e434a405586a201c2026c07701e9012e19c8106808b12d45474025804a146c0668025021e006c086804d087201545bd8045009601940a68906809b0094049809b009a1434035851b021a039437d86c30a8214d408b80b50dfd0396012809301360134286806b07aa0f3c1e383d9021a14fc29e85350d722e4c08b80b5922e12d448c409b81ca0092049c025050e13aa035c10f021a251448d814312610136087810d009a24f4485814912390136087810d0136024c48a40258222044c01282a3051d0096012811102260ac41474025804a013435186a70a861a7a026c42b021e0434026402580d60094087810d009a10e420882e905de10ac05a814b0dfe10fc36c414b888610f4369406b804a2c4c158806b019b1a9c29f869e80d7004c01080cd010601aa066c10f021a06440c780cc80d7043c086806b031a06940a589fc80d7043c0868a0f1336051c4ff402596260094035418b834e203a0aeca9915b6062c50f406b80d60a7c158865f021a043c02683d5078e04440ae846d096a077432b865d022e0794066c9b9034a054453a402596260a7c0d5806b004a004c066810f021a07c40ce80691356050c4d641ab87aa0f1c0ea846d04a60d2c00980210106043c086806b056206ac4ff8a0f028a284a0d5c10f021a06ac05389cd137205144e1406b8026006c03541d5821e04345468ac70562051456d41d185462c4a0e0c2a100260444086802103f62af414241bf8d1e14f434541ad89fe05fa0d1c67700f619fa0cec693018a19da0bfc20104a1049e0ef812703b505963f38017802e0034042405b80b62bb20abc0770aae09e2038c393019601c20a0c1a3035a0a3a099c00b0cd100a61a18b470c55005600a8028812f005404b4129802a05fa093c0151555042e00a847e821300545904101802a2a4a07cc01508a103de00a83da814b000c07b80a5121903de001815f02a6241a052c15f0292248202ac00300aa242c45d8191127d026e001815b029e241a049c15b028624a2032c003112a063445440558006019402a891680cb06340c588ca80ab063c45b404b8286056444b40458006247448581471131009e06380f68047045c0cb401580aa005401180270096119404980450ac618141d183a880ab005402a802680bf09c459a401d83ea18a200ac015078a026c13b8129003a01ac1e68023054207ec22d805f0282009c085842b081a0194407409b804607ec591405f80460a8422d810b079a2e2a011c05f0caa19e404d80a508821a0403d80270746024c011832f01a72a440ce83a880bf009c04d80a50882008c19783a301260ea4302856300be196c029869c814b009c07c838d00460cbc0698541014a1b0207cc5410d19034e04d899301a616da04dc023065e009c099809b0d221aa4045c38d0115026e29f8026811729ec03b813680bf0a64572805f01f1021e14c8a02809b1804026815702b6050c565404d82ca051456240238582008c16186f7009a02d400e8015010e1304554408782162172026c2c505820c5c06980b480470f1400a809b0046049c05e4023809a0f4c1e2810908de026c08580150046022c0438afb15ee289c24b86d70d4a01f434640878212026c0268027010e128435283a303220402043c10b15f2021c24886a4810f00540118191010e2892026c3d3078a0424237804d03731444234409b8136009a07ec28d01f906ae05e833b067d042e0858026834f05640a1815b1391069653b8a83029a26ea0b2cac102922b620b1c351018e0bf42d941338a7e19d208fc1fb054213aa085c11f021501ce14f8072823f0f4c1e6848b023e119c25b82a308d214544ec411f8a7e0f341e98467091612f408f84730cea04cc22d89d909e61b2413386c50402167c37a41338db60f1400a802305420a7c04581270d521a44362807d025707c408b89fe80cb14fc0328674823f119c1a5810b88ce0426161801d002a0b042158aa8814b0e8c05240d387a60f14069846e820f0e841d441018d1a0a641c6847901f503f600181b2808b009c02285410dae1a3433880c707dd038e14c81fc81a70e6c23640c1871a029202ac055066e0d0433240b99406031c3a240ad845e1812054c3a90bea)) (q (ReplayFast.packedGroup 6 0x25e03381fb0212112c1548461012e13440bd8409002206ba152c56b0561080e08983a88287050c3c780c90f59038615580e0802b08240668179054a080c00a422184fe0882159cb4f04e610d4595828881c309b407042b181ae03b208ec56315ca1c7c041c5e90ac60e241a880c7004e2a84180835a802b09cc278811d0aa6020c00a82ca81db01a413680ec853703cc0438820849f093c3bc41138a7e044a029c3a30a821d94029871284b309640cec3a9033a182214bc781165e088c3f1402383e2008a148c5410e490a3629f8740849b14fc3a641c5890209320cac293022e09bc0ca827f03890a1e2a087be84e303cc57287d0848714fc38a423f8f821ca43fe87f101920a8c3c2808901a201dc1384235847e181430485630ac208d45808242850b14fc2a0881684a30cf403c80c70446009c1b8836f0aee15d42e685eb061e09441ae4271824a094a128c43904a1066e14d844315ca01f42b88577039e16bc2c5819a84cb210c3cb80c900ee094a130c0f107a229ea12ec0f114f60a641e8405f825a017a12bc703067a095a12cc7070e121c34149820104d6045c0e242578e061dec0a6877684ab01f4129c11713e1044e19e811284a3137c234424f81e61f22126c423099d092e3898ae50e49090e3ba80270f8508d611a8704847f08fc03c807b0ee908fe31a8704845b003411641d1852a07420d6c2ad03590426225810882db12340b642398a4200120d6c0d70359055e14c815680a70e2402940a987460a64054405380fa014a11bc75d08ee1caa11acae50e2d05ee26884cd084212540bd848a837b2ea40de41e18ad215ac2f4860714520ea20d8c17715ba05dc0f081b0845f0d8c561814915c105ee0bd8430845b00440df404183ea05dc150804084470e3402941bd96fa06f41204041809e01040d9421f86720d0410dc53f10f1085e29f886c828b085c0af814515a5085e57481491591083e2a0853f110107f60fa8177054227ec02741b1837a06c20f6c53f0fed075e15081d6829f27444e3814f13d1075e0bb81f502fa06c40eb84b083c32b745bd41d7836e0fc40d841d5885613220e8c201018a2442054c38d0151071606483a904421554307414d819205341d4404180822d620e0cab90e1a031439c41af926606bc24541bf84220f2c5bb41af8422080a0d5c17703ee06c20c8c53f0a821dca088c005022202340fd82a30297145415b4111800a01fc232817f022206440a5854110f60e8c029414b8b36052c03c81a78a8221920d2c54110f5053659d81288223053408888828133026426641a381ea067e2ba856b025106762b08b0082130aa42308109011906461c683890f4103ee14a80fa82ff15043db414b82961eda0bac17500f601e43be41758fae01dc3d0416d8a86002a0a6c3411481052e2a087b481f307ec07c401d87d20a840be8177167a0074229840f16f2008428e82cc80cf0a840334143818a031c4184005800a221403f87b5008e0a0c41c41338aea15ac0628128826307d4437411983e212e2002c53f000904461a0833d10c90016099807f000a1ee408c81f9071a00d441d838f0aee173408882a102ee05f422d887304ce2134100860d022a06cc0d8843908c601d42ef886682330ce443941118fd201dc01a883b026e0e3a002c0051022123403f86f30f720e3409882a103f60adc437845b04ce20ec426806903d60e3c09782010ae215dc088860d0b52160c0ba8119043e13ec0b64131826201fa099c541110d04c63dc88110fd202d443940f988c62cfa070c12f0499037e2a0853f110d01fe06f876d0ed215043b587610e1e01fc390844b03f6023439d813509be09bc489874680ff1da42a0876b01be1db4387844104c21d843a883a300fa01fc02940df8a7e1da203fc3310eb1019e0fd845a801310a4268400581be019c004800500ce0e3407882bf057a0e8c2d985e700fd037e06f857b000a019c1c680f1057e0af41d1837481bf001403380df0a821bac22086cd15ca1a6c22586b50136199a03fc0c700fd037e00281c300ce0e3407882b9057e0af41d185410b66173c06f86bf132616dc21c839b0daa0c3419e866e81bf11040028067071a0af415f83a301e216cc2f38aa10c0a0ae41d4835909be023406f869714f6198206fc067000a2b9419e865880cf1b9c00280f1057e0af41c9866b008e1aec0e1857100ce16ca03fc2b9057e0e1c1ad4067874e1b7a002c685000a1a0a004c53f0ddd001634382b9076e0ebc1dd82bb0266019c06f800912b20b8416f889d12be150420f853f0c3218742ac8445000a258c0a18161035e243a004c13301be019c16c854105760b944b780e1076e0ebc1dd841f0c3218742ac80050286010c4b9853f088900160048005014e01fa070c2d905ce228206fc387074a0ef415c82bf076e0ebc15d813101f2179c1ad83590192038406f853f0a82139431686190296107c16c82e705ca279a0a5c3b7075e107c15c82bb02962b9c28b8af082970b8416f89e482870ae415d88c305b222fa099c067067a194a033c387074a0ea41c382b9057e0aec30186050bde17a410b835b06b213fc06180c909be19f4033867a82630afc15e83a50b6503e615f82bb01f217c41b2412980d209bc0774121853e2d3a089c75706621d7a087c0470ee1042e03480ed033e02ca084c17703ee) (ReplayFast.packedGroup 6 0x155c1a640a5814a084c098804a814b00340368213009600d405283a10225029603680ad041e06443f78077043e088a04cc0d9014900261a581c5004a002404c40ad850e150c08e405f855e11ec056404b80be037402585410fe90376025805f001a01b4142404b80be012c006844103d9012e0068441023e14fc39887890f8e0e3413c85630c0a012c40540b589b6084202fc05f01ba02d4076810788ca003205ac0dd00be04142a0882d0f2602d43e740e9868203a2082c5410e7d03b62a0853f1081037606e80eb81f2003206ec0dd01bf110400640dd80be02cc14680c3016a034e29f8794818714fc3e840b38a7e20ba004c34b001102b60f381730742024419c8b630b32165c1b585d50095017e02f800d00da0e8c157853f050e1c5408f886f0f06078c0b987ab015a11ec19c809101d502b615787ab08f60244069405f81660034061806d01e2064408f886f03c614fc393829900be15c4043876680bf05cc23d82af0742191c2c780ad0a76072412684f700bd030e0488339071a09dc14f82b70096078c3d940b3801a01b429f875f0a7e0abc1c68113053e047c13b886f0fbe037c0f1829902e601dc06e82610aee15d4034843903fe15842c5856b0166064c1978115047610ac06184c701de006422b85ff020d03ae1b5859881d30ce441640df8fbe09e43d540dd82e6055a069cb630b22165c2b185d504f2012c3d5409d84020aac04e408385260e5c041827f0c19033e06780d302a605a44e540d395aa05444f540cf95d6277c0aa8acc819b28440a3899c818302e42f9818081730e9405c40bb84de299205bc5950c9d02b61d3847b0c8e163c12485ae812f109c22e84d080e31384038408380fa2f7c572402b872e10fc03e8ae50ca200aa035c26f01d603ca006c00d00d6020c0d3854104b60e8c42387a510be035c27f80c706ce17c42fb854f0ac615bc303802701d20ea405387548107020c151851b00d600342a087a50eaa02b404b8826815b217c063819f071d025e00a84f10566264a041c00d00d6150410b4073974a03b2037c44b04e501ae12d806f001a047c0358073023e00d429f88030fb61d5c05a885880df02b41cf800d01760a8c068806f0f1a1c2c3cf80c9029a09bc094832f0ace025c2d480890ef204940d6811704ca09d4525406f801a01bc04185710aea16a42b580b710320ac439a40b7818a06b4094874281070a8c04181fb02960232037c0f101a20a8c1cf800d048a019c13a8135024a27640f1823f055e020c2b885770aea158c2b0858b0ad617ac30283a90182208439a87c906a2031c588833900d20a6403b817304c216cc07480ab14f202dc26a820700de10bc17b40c1818a04a40a1871c817701cc29f8829071e03142ba856b02521d5a056c00d0f4214fc43382a310b60444044807f018e1f5c035812502ea208c068825281070a6c12740738a7e1e9a029c5410e25003603980df001a15041c480bb073e014c3898781067a2cbc0694053873e0e24029833d075202b414b4053873e0e2414887650496020c02940bb871205fc03f82510349003603980df0a8204441cf8389018204c400a82770b6e13c44c9886f06ee06840d481e3019a090405d80cf001a037409c8105011e058c19e87b30751058e397874b04da04bc53840c1873e0e240b1833d01821e4c0a687b081830cf41c48251018220d20b1c39f07121c4c39f8765071e0304041c571010615d206fc54100e6058c06f839f023a05ec1c483a90c0a158c57287ee82f701cc08e80df073e0e241508191067a0ea403c86050c12181c03485630ac215ac0598bc70562078c22d885281d703140754163867a064208ec53f0f7d044e2a0821a821707945e740b981ae13fc1b340838bd6020a039c1af00e5020e078816280e701cc03580890106042a035c2a309e209dc4c985b710de071c26084c306ee082c1068519037a01ac20b82f3086e2d34120408387460a8c1c480d1024a02e4041825702260cf40e087070e1209b408b84ff1496143c529411387460e2412c408381a2020c19e811d038216ac2f8811309fe035c0d68af30e71044e38d82550e6502e606883a3071204d413a81e303f202e412b8113067a07043838143822e09bc525411387120e8c12b83a90c1208d42b0817316020e241d486050bd2161c0e0870d0e0e0d440ca8293022e0d6c185819281730344041833d038202e403e89f113ea057c21589f881730cf438c871f08560a5413780b914c20584525408387460e241d480c10c0a158c0418ae50f95042e044807f067a05d4034810b09e209dc4c985b710de0ddc26181bd133d042e068814313ee0bb44cc4073800a0e7c29f807302f621bc0f1811304861e0c3ce833d00f6035c136810a80e714fc1c4820300e606740f1853f0227044c1c483a90c0a18242b1856115ca1c9c03c8a88840714fc1c48203033b090c0ce8782840714fc1c482710ac618141014273854e13c44c982730412071a0cec33d033906be0d7808d09be112c154838903f6019c04b8111056e0cbc1cf851307521034301860508e6191c2b185e903020ae43c5808310350ae61c789a50f310a9627089a4835f019c002811f02f70e2429f817b067a1c543a0824d02030ab427f80d7020105ee1cf83a902f6181c3ce82a5048505ee1cf83a90182181c3a082a5103d))) (q (q (ReplayFast.packedGroup 6 0x4ec2b881150bb6067c0ba80b101a5006e083807500f206dc0ca817480230a5410082ad001e041c0788281013a2c2408a80f507de01d45ce8174801f03c403b81730429002e066800f008e05440c980df023e002c04385710bde02e403f400f819a004400d81130046038410080cb01c2003408480a5088203a415181fb056e099c068808d09be1184089800f0bba02c2007c0a5012207ec2d08227022a06cc0da8179010a2ad400780691341008e04f8385011a137c0848441003e05140a080bf00f2009c0388577066a02442b081eb015d007e31c81d08037033400884410212044c0aa815702b2057404d80790aee158406181eb1779004609080eb02b2048407080cd088201ec13582010242033408984410546146c0748089004605c40b9828f000e029405a80cb066a0bd4008812914ce14c400d844f08b2135c093801f02060be2094c293070a0c3c068800d0ba605bc4f94011887206240c3846913fe135c008837280470a4c1358201004610e423484df01a20034459822502521672011c023088203a414982010b0a16342e880cb16ae0db4094c2ad0b5d048e21c8022824303342208113024205540ab810b013615dc2b08b0f018504860668113088204840a38101013600641cb85770aea17342d081d109be11a421c8b57020904860668441022604840a28ae50aee1584587807082430a64066844100f6045c09d41138882064c0b1814301be080413580c5052a0e5c22685750b42089426f808d0146043a066c04b02f503260fb8b268077060c51d863b0c7a2d94091803b13ea063c52d405580aa28aa01dcadb15d6056c0b38a990076277a03ec0c9025101ee03d816300fa037a03dc07b00ee03a204cc0c70281006603c807b01d5002e023810e800f002c0fc804b00160ad40898007034e09b40c9829f0412026411e4007834a0ad408981f5021e001c0a18117153207e4059817b08ea2a6c59481d3081208a454b84ab05da02f2003c1f503f2044c15a81a5053e03340038018819b0a2c28d851f129e0fb411e401982260ad412081f902f613c40d4400783ea043c0fc817b056a044c0f1818d132601b427881630112001c144801908ae037c03e820502422ddc06641a583ea043c0fc817b0872069421e80ad054614ca089c1f9009607d40898383147607e40bd8469035314f4056418d815a07e40d04113808e07e40bd81130a7a014a089c04703ea043c0fc817b022a078c06f820500da058a005c00b02260632067c233147618ec18c80ce801707ec005411383c6064402380bf0526045c0528077018a09bc07a85770aea162c2d08112827703141b4813a834f09bc0a141a582c6043c21f817a834314f40bd419f854207ec201413b84020314296400d801a04ea014c00d00510676006834880af003402b4195801a169a0c9c00d0e910646006872c831b00343e2417f801a20520bdc00d0edd05d6006886a82d300343de4163801a1d4a0b0c00d068d057600687f882b300343cd4157801a20720aac00d1089054e006885082a300343b1414b801a21fa0a3c00d0f99051600688248287003439e4141801a20ca099c00d10710476006883e821f0034391410b801a1f4a083c00d0fd9041600687dc820300343ec40ed801a1f82075c00d0efd03a600687a281c300343c840df801a1c4206ec00d0685034e0068876819700343d440c3801a2122059c00d0eb502b60068770815300343ff40a5801a1e1a045c00d100d01c6006882a809b0a64026405f80be056c0b0889880bf229c0ac893c8043147428f802080ab078c0ae818d031e2802029c00d021d011e006804680170034005872c8097002c006c0a5001a041c025400d80aa003402980e9001a014c0a58541106a02a43e7405580a60034082404b801a014c076400d81be02940298055001a012c069805f06720e8403880c301ee01d4111815080e3014c02f80550672022c069405f80a602ca02ac28d00a7014c05682a300aa032c006805f08ca0e6c038853109be04a41c38569023a158c1a0844d0f01032e056805f00a6084c06882a30426060c092811704de07c40f98a4880bf031406480ca80a702b415180550426014c0e0800d071e11941cd857500be14c42d08152815b0154056838f0aea15ac062805502520642065c0550a821ec2038c0550a821f8a02fc29100ab037c075800d04260d2c0f78055028602f429f80dc80ab0154118813300e10156118805503f2090c14a800d00d6035407c800900be09d40a0407380ee04aa038c53f01c1017e1188243028a0934065820104d200b42d681170e4d0166085857680ab0034220800508820164038844100b2015402f806700e6051a02fc44100b2015429f878300be1eaa02cc05900a9038653d81c30fc901c629f878880b304cc1c74055801a11040708243000a0e8c215838f0ae2191c080824d04ea051403880550ebe137c157847b00b1051629f876681c314fc39840d7828a0ad411740738402035c03980e082a7137c0a641518a7e20da0a6c293022e09bc115414b8a821e4a080c38d0201051e29f879c828714fc0a1407186a201c20a1c783022e1e5209cc3910549046e08d822c803b12d400e40bf80961fca05ac0bf016904761c381e08037147400d41138442064a088c23708f611d439740dd8f560ce438a40d98532) (ReplayFast.packedGroup 6 0xbd400d81e3065e0c3c21c81d4807b030c08280cb055a017c0c2805a8077003c0aa810101d20804156805f030a0972012c1f1028d006e1a58011004a006c0338055014a079c075401b8022078c246800b071621bc0268031003600ce00881eb0151006e008801b003d00c600881eb0115007e00e8010803703145e285710aee176c2e6803b0a46007c00d4025869600440f1886f009a1234018800b096e00cc0278041004900ce1c5800f005603ec2bb85cd03e2042c0808105003e148c01d40318696078c25b8031054203f40be817700820732018c011005f01540154027802a0342012c08902ee0592009c0110472004a000c00105da26e403480108003000454382e1137202f40178a8b101e009c05e803d0bf20092000c043150a02f401782d105e600c400082d513fd00060178a8b060a00cc01e85f9151e0c940004033805e2a2c0198081005e29d454583e1012a0042021c2e7137200bc05e803f09a2010c4ff80a70021009e0138a2e805f00bc17889b8805f00bc17580bc805f00fc16f8a8705ca2a14034848d005e014c54684010089014e246802f151a12d4547832502c22d1c54a40278142004200cc011000f009c00c8213000e11040fd811700a5009e00c8213000e07ec01381ef00d20164276803904de00340f940598032078c02e80da804f0d2c0034019802a0132003c1fb03f2001c04482b5002a00640168026806f0314075401980320134034826f006e267408b84ed0072024c0754027823a09bc013404d80120382003c1fb000e040400780e905320024062811700b2013202fc295027500be017819c80b703c40cd402982ee0a84147400181ba00a42f18001157d015600480c5001e0a540d140498012031402a844d0aea15ac034804901dd01561c28399072e015202bc009018a076407385690ac6113404d838500ab027c0ba404983f60a8413382b6801301240048067009500260048047055a055a024c047028e01c4024811d167215dc2e68395028a0e640258077001209f403481f1177203640488439000e2cfa024c04b008e01c40a38077088205141cb8335009100260238071008e002408e804b0882051403c8397066a01240a38109001a02fc1f7809103d62c12024c13714f5002603280470092051c00480bf053a01c41d3809108f6016c07c81448093011c00480bf1672079c0b985710b1e0d7c0384009809600240bb82a10376001c14e804702fa116c02481b102ae01a402a80570c96158c5528aed00ea03dc0a2405788e60604099405582ae06ec00381df03ba2e044da81328013011c0a3804703e22ce42bb856100ee01a4055808f15220cbc0b680cd0b9a162c2b886470376001c1cc829d01e210ac0e284d1099e01c421c8473072a0e9c1918327039e066429d81450b66137c0b884f700120d3c0ed80e517122e9c4e7405381d6051c1418106809303fc4d1403f8096004201dc079075500d62c0803e805b1484246800b006a118422f806f026a09d42608a3b0022003c044802c806b019c22081b9006900b6068800d005a27e201ac521091a002c037800d01a20044044800f13f211a413a8383005b27d40af89f0801b003404c80e0805707c40754025899e033200ac0470021004e005848d009500460128015002600440a180cd032601fc098819108ee03040a840118026009400a819301be09ac10080cd01e214f4056846502c605441cb81c308aa02cc00885770af6137c57a833305ea173423483550431009600a81930026037c246800b023e050c0d38201005a054200ac01300ce03340d4801300ce09d400a8135028607d406881c10222121c05d4013805600d40568013000e04d2009c02b006a02b401280cd01be043c23b82af03d205cc14c80f104ea05440718a0302c615c4009858f0b5e14140864035804a0682015c02501be043c0c980350286080406680b30056058c29e80ad05460544024826b039500d601280cd021e037c29e80ad00da015c43780e3000d009606f802509ee00ec01a814304ea043c0d3811700a602b4220813502c6078c04140538732045c30681ff04c60354035403584ea00d40378087166a0b2c056807f178a018c09e83990aea291c2f584df1622054201dc025032613fc03f4025821e123406f80530322001c01a8143004a002c0c983990145009601a8143018a043c0788275026a069c056811700760e643068a4b153a09fc13d84330a0a140c0cd8055004a058a029c10f055e05cc00880df053203c40f28085032609d402f853b00a6192c326812d0a96153c0ff825f00fe03541b38150810f031c0a8408583ca05cc008812f00a6017e23d80b280a70abc05b853a806f28041c180cf0a462882013c17f020e05a40ba81e5022e020a011c159025e029200ec1eb0149006e058815c802f05dc15081fb022a06cc0d5819f003a160400b87e7006e017c14781bf031500461d380b2801f006403d81008017002c0a980ad019a014c08e820102d20a5406280f1055a003c0bf801105022c2407a83ef00ea01dc0ba80f7020d00460668053023a02b4007800702d205c4069801100ee006c1508106802305c4056811d052a031407a813b0aee04542e68011022e041a008c2a1033e06cc0ba84390755003e156826b040205a414a80c5019a003c08381fb054200440b8801b01ea)) (q (ReplayFast.packedGroup 4 0x24ec09f816b01ae000200ec0110506002200bc0030032003c15082b704ce025c03380150856134421c801100d2007c06580e9003a0cd40e28017004206c405e8029029e046c4f7401f80ce00541c580110012247c019857700f217345ab80310082030a007c019002a0044007802b0506009200dc48d0016019c007400594760e0c18c89d4800710ac016834b002a00640018011001e019c15082b7003601d403482ed13a600140eb801e800b0054008804d00d2099c01189c30b862acc5a089cf1366276c1b08004804701a4246800b0716008c0a4807900ae1834123815480370d2c0018019001e019c00a8011009a006c2a3803500d2007e00689ae80370a8400a801100d2266c2768039036227cc5b980c50046283a007c015002202240078011009a01a44cd84ed00720c644f9812b006d000e1a58011005e019c1a58011002a013400d81e3065e00ec0ea8439007a01d40f182a1056e099c00a8011006601e400f8629035607f408d800280670054246800b0716055401980e90402005c306403d802a00f40aa8033008203a201ec011002a1234005838b007a17645ab80c30062032c020c01700bd00f6246800b002215942bd8aa5003e01a402880c880770d2c0088015009a1234005838b001e00ec01e80410bb215ec552802a8083) (q (ReplayFast.packedGroup 3 0x162c2d085eb002209d40338239009a04e4076814d00ee013400c8523002e065c10e8a5a802f013403384e103e203b2002c011002e00140338106800b0014220804900a9005e0038047000a060c00b82a30882022409280730011005e002814b00ee011c08e8299001a03d42ba856b00f9004e008803f000a056402380e104d6006410080130b3e11cc001885c800b00440258011003221bc070806701d600b40b48275005601a40028118801f006403d808910de009c00689f280030064000848d001600440168067020e07c400d400180220064001842b099e134400a800f05420adc0348017003a032c074833513a2) (ReplayFast.packedGroup 2 0x11000200140018013000e0034085400780260024001839901e615dc2c581f1002601dc01f80090002001c0078123167d000e01f848d000a002a000c03f000e000c01f84630001000e0018060801b1adc0044005807e00140098015001a03445e285770aea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19119 : (runProg 6 (evenMask 217) (s19119,get4 s19119 0) p19119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [12] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [12] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h72 h76 h78 h80 h84 h100 h103 h108 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u79 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80) u112 112)
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s19119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5555,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),Z6948,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2587 49),Z3756⟩,⟨⟨Z270,(R Z5848 u106 106),Z270,Z270⟩,⟨(R (R u29 Z1483 29) u61 61),Z7496,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2820,(R Z4156 u78 78)⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z6280,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1931,Z7844,Z1931,Z1931⟩,(R Z3023 u60 60),Z4716⟩,⟨⟨Z1091,Z6616,Z1091,Z1091⟩,(R u109 Z2325 109),Z3510,(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5618 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1328,Z6989,Z1328,Z1328⟩,(R u124 Z2659 124),Z3816⟩,⟨⟨Z360,Z5993,Z360,Z360⟩,⟨(R u96 (R u93 Z1528 93) 96),Z7523,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u64 Z2851 64),(R Z4352 u112 112)⟩,⟨⟨Z929,Z6408,Z929,Z929⟩,Z1980,Z3158,(R (R Z4807 u72 72) u107 107)⟩,⟨⟨Z1125,Z6731,Z1125,Z1125⟩,(R u45 Z2384 45),Z3566,(R (R Z5159 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5648,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,Z7107,Z1357,Z1357⟩,Z2752,Z3875⟩,⟨⟨(R Z455 u77 77),Z6064,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7567,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2879,Z4456⟩,⟨⟨Z988,Z6480,Z988,Z988⟩,Z2050,(R u64 (R u63 Z3272 63) 64),(R Z4836 u72 72)⟩,⟨⟨Z1158,Z6801,Z1158,Z1158⟩,(R u113 Z2506 113),Z3637,Z5422⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5800 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1408 u95 95),Z7242,(R Z1408 u95 95),(R Z1408 u95 95)⟩,Z2775,(R Z4015 u72 72)⟩,⟨⟨(R u12 Z568 12),Z6148,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7661,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2965,(R Z4633 u103 103)⟩,⟨⟨(R u20 Z1005 20),Z6548,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2209,Z3395,(R (R (R Z4883 u72 72) u106 106) u107 107)⟩,⟨⟨(R Z1200 u95 95),Z6835,(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u49 Z2525 49),Z3689,(R (R Z5489 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5562 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1281 93),Z6953,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2602 113),Z3761⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5864 u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1493 93),Z7504,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6353,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1941,(R u124 (R u108 Z3081 108) 124),(R (R Z4756 u72 72) u78 78)⟩,⟨⟨Z1102,Z6660,Z1102,Z1102⟩,(R u45 Z2331 45),Z3530,(R Z5113 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5623,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1332,Z7029,Z1332,Z1332⟩,(R u100 Z2666 100),Z3829⟩,⟨⟨Z369,Z6012,Z369,Z369⟩,⟨(R u93 Z1535 93),Z7533,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2856,Z4364⟩,⟨⟨(R Z933 u84 84),Z6428,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1987,(R Z3183 u61 61),(R Z4817 u72 72)⟩,⟨⟨Z1134,Z6745,Z1134,Z1134⟩,(R (R Z2457 u16 16) u44 44),Z3572,(R (R (R Z5167 u78 78) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5682 u103 103) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,Z7203,Z1375,Z1375⟩,Z2757,Z3881⟩,⟨⟨(R u12 Z475 12),Z6080,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1733 u36 36),Z7580,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z2888 u128 128),Z4508⟩,⟨⟨(R u20 Z993 20),Z6500,(R u20 Z993 20),(R u20 Z993 20)⟩,(R Z2056 u36 36),Z3320,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z1170,Z6812,Z1170,Z1170⟩,(R u113 Z2511 113),Z3645,Z5434⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5807 u112 112),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z1415 20),Z7310,(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2780,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z6172,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u100 Z1860 100),Z7706,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u124 Z2973 124),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨(R u20 Z1009 20),Z6560,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u45 Z2297 45),Z3433,(R (R (R Z4889 u72 72) u107 107) u112 112)⟩,⟨⟨Z1205,Z6857,Z1205,Z1205⟩,(R u113 Z2549 113),Z3708,(R Z5497 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5575 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1304,Z6960,Z1304,Z1304⟩,(R u113 Z2612 113),Z3765⟩,⟨⟨Z310,Z5964,Z310,Z310⟩,⟨Z1500,Z7512,Z1500,Z1500⟩,(R u64 Z2842 64),(R Z4184 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6364,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1962,(R u124 (R u108 Z3092 108) 124),(R (R (R Z4763 u72 72) u78 78) u112 112)⟩,⟨⟨Z1114,Z6680,Z1114,Z1114⟩,(R u45 Z2335 45),Z3538,(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5632 u106 106) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1344,Z7084,Z1344,Z1344⟩,(R u113 Z2708 113),Z3848⟩,⟨⟨(R Z378 u16 16),Z6032,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z7541,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R u64 Z2860 64),Z4414⟩,⟨⟨Z953,Z6444,Z953,Z953⟩,Z2032,(R Z3207 u128 128),(R Z4824 u72 72)⟩,⟨⟨Z1142,Z6753,Z1142,Z1142⟩,(R u49 Z2494 49),Z3591,(R (R Z5174 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5700 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1383,Z7209,Z1383,Z1383⟩,Z2763,Z3885⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6096,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1765,Z7585,Z1765,Z1765⟩,(R Z2892 u128 128),(R Z4604 u112 112)⟩,⟨⟨(R u20 Z997 20),Z6520,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u45 Z2084 45),Z3335,(R (R Z4870 u72 72) u107 107)⟩,⟨⟨Z1180,Z6821,Z1180,Z1180⟩,(R u113 Z2515 113),Z3672,Z5441⟩⟩,⟨⟨⟨Z218,(R (R (R Z5823 u103 103) u107 107) u112 112),Z218,Z218⟩,⟨(R u96 Z1440 96),Z7321,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2785,(R Z4036 u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6204,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7735,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u124 Z2985 124),(R Z4668 u106 106)⟩,⟨⟨Z1042,Z6580,Z1042,Z1042⟩,(R u45 Z2303 45),Z3451,(R (R Z4896 u72 72) u112 112)⟩,⟨⟨(R u20 Z1213 20),Z6903,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u113 Z2555 113),Z3718,Z5512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1316,Z6977,Z1316,Z1316⟩,(R u113 Z2616 113),Z3794⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5984,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1508 29),Z7517,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2846,Z4336⟩,⟨⟨(R u20 Z898 20),Z6388,(R u20 Z898 20),(R u20 Z898 20)⟩,Z1973,(R (R u124 Z3100 124) u128 128),(R Z4800 u72 72)⟩,⟨⟨Z1119,Z6714,Z1119,Z1119⟩,(R u45 Z2339 45),Z3543,(R (R Z5131 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5638 u107 107) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,Z7089,Z1353,Z1353⟩,Z2734,Z3861⟩,⟨⟨(R u65 Z434 65),Z6052,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7552,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2870,(R Z4450 u112 112)⟩,⟨⟨(R Z983 u84 84),Z6460,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2039,(R u63 Z3229 63),(R (R Z4831 u72 72) u106 106)⟩,⟨⟨Z1147,Z6794,Z1147,Z1147⟩,(R u49 Z2499 49),Z3620,(R (R Z5181 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5794 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1400,Z7221,Z1400,Z1400⟩,Z2771,(R Z3991 u72 72)⟩,⟨⟨(R u79 Z550 79),Z6128,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7637,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u113 Z2933 113),Z4614⟩,⟨⟨(R u20 Z1001 20),Z6533,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R Z2157 u44 44),Z3373,(R (R (R Z4877 u72 72) u103 103) u107 107)⟩,⟨⟨Z1193,Z6826,Z1193,Z1193⟩,(R u113 Z2519 113),Z3679,(R Z5476 u112 112)⟩⟩,⟨⟨⟨Z262,(R Z5833 u103 103),Z262,Z262⟩,⟨(R u29 Z1470 29),Z7491,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2803,(R Z4132 u78 78)⟩,⟨⟨(R Z694 u16 16),Z6228,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1920 u103 103),Z7804,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u63 Z3011 63),(R Z4696 u112 112)⟩,⟨⟨(R u93 Z1076 93),Z6592,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2315 109),Z3456,(R Z5093 u78 78)⟩,⟨⟨(R u96 Z1236 96),Z6911,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u49 Z2576 49),Z3733,(R Z5527 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5557,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1266 29),Z6949,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u49 Z2588 49),Z3758⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5853 u107 107) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1485 93),Z7501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4163 u78 78) u106 106)⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z6284,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,Z1936,(R u124 Z3029 124),(R (R Z4753 u72 72) u78 78)⟩,⟨⟨Z1095,Z6620,Z1095,Z1095⟩,(R u109 (R Z2328 u77 77) 109),Z3512,(R Z5100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5619 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1329,Z6990,Z1329,Z1329⟩,(R u100 Z2660 100),Z3821⟩,⟨⟨Z363,Z5996,Z363,Z363⟩,⟨(R u96 (R u93 Z1530 93) 96),Z7525,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,Z2852,Z4354⟩,⟨⟨(R Z930 u84 84),Z6412,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1981,(R u64 Z3169 64),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1128,Z6734,Z1128,Z1128⟩,(R u63 (R u45 Z2385 45) 63),Z3568,(R (R Z5160 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5673 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1359,Z7124,Z1359,Z1359⟩,Z2754,Z3877⟩,⟨⟨Z459,Z6065,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7570,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2882,Z4462⟩,⟨⟨(R u20 Z990 20),Z6484,(R u20 Z990 20),(R u20 Z990 20)⟩,(R Z2051 u36 36),(R u64 Z3278 64),(R Z4840 u72 72)⟩,⟨⟨Z1164,Z6806,Z1164,Z1164⟩,(R u113 Z2507 113),Z3639,(R Z5424 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5802 u107 107) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1409 u95 95),Z7243,(R Z1409 u95 95),(R Z1409 u95 95)⟩,Z2776,(R Z4016 u72 72)⟩,⟨⟨(R u12 Z573 12),Z6152,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7674,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R Z2967 u60 60),(R Z4636 u103 103)⟩,⟨⟨(R u20 Z1006 20),Z6549,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R Z2210 u44 44),Z3397,(R (R (R Z4884 u72 72) u106 106) u112 112)⟩,⟨⟨Z1201,Z6837,Z1201,Z1201⟩,(R u49 Z2527 49),Z3690,(R Z5490 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5564 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1286 93),Z6954,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2603 113),Z3762⟩,⟨⟨(R Z298 u78 78),Z5922,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1495 93),Z7506,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2839 u103 103) u127 127),(R Z4174 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6356,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1943,(R u124 (R u108 Z3086 108) 124),(R (R Z4759 u72 72) u78 78)⟩,⟨⟨Z1107,Z6664,Z1107,Z1107⟩,(R u45 Z2332 45),Z3531,(R Z5115 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5627 u103 103) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1333,Z7054,Z1333,Z1333⟩,(R u124 (R u100 Z2671 100) 124),Z3830⟩,⟨⟨(R Z374 u16 16),Z6016,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1564 29),Z7535,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u64 Z2857 64),(R Z4396 u106 106)⟩,⟨⟨Z934,Z6432,Z934,Z934⟩,Z1996,Z3202,(R (R Z4818 u72 72) u103 103)⟩,⟨⟨Z1137,Z6750,Z1137,Z1137⟩,(R u49 Z2490 49),Z3574,(R (R Z5170 u78 78) u103 103)⟩⟩,⟨⟨⟨Z88,(R (R Z5688 u106 106) u112 112),Z88,Z88⟩,⟨Z1380,Z7204,Z1380,Z1380⟩,Z2758,Z3882⟩,⟨⟨Z478,Z6084,Z478,Z478⟩,⟨(R Z1735 u36 36),Z7582,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2889,(R Z4592 u103 103)⟩,⟨⟨(R u20 Z994 20),Z6504,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u100 Z2068 100),Z3325,(R Z4845 u72 72)⟩,⟨⟨Z1172,Z6813,Z1172,Z1172⟩,(R u113 Z2512 113),Z3649,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5809 u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u12 Z1416 12),Z7311,(R u12 Z1416 12),(R u12 Z1416 12)⟩,Z2781,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6184,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7718,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u124 Z2976 124),(R Z4659 u106 106)⟩,⟨⟨(R u20 Z1010 20),Z6564,(R u20 Z1010 20),(R u20 Z1010 20)⟩,(R u45 Z2299 45),Z3434,(R (R Z4890 u72 72) u107 107)⟩,⟨⟨(R u20 Z1207 20),Z6869,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u113 Z2552 113),Z3710,(R Z5499 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5577 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,Z6971,Z1307,Z1307⟩,(R u113 Z2613 113),Z3767⟩,⟨⟨(R Z322 u15 15),Z5968,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨(R u29 Z1505 29),Z7513,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2843,Z4318⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6372,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1969,(R u124 Z3093 124),(R (R Z4764 u72 72) u78 78)⟩,⟨⟨Z1116,Z6684,Z1116,Z1116⟩,(R u45 Z2336 45),Z3539,(R Z5123 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5633 u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1345,Z7085,Z1345,Z1345⟩,(R u113 Z2713 113),Z3850⟩,⟨⟨(R Z379 u16 16),Z6033,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z7542,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,Z2863,Z4416⟩,⟨⟨Z962,Z6449,Z962,Z962⟩,Z2033,(R Z3208 u128 128),(R Z4826 u72 72)⟩,⟨⟨Z1143,Z6767,Z1143,Z1143⟩,(R u49 Z2495 49),Z3593,(R (R Z5176 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5703,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1388,Z7213,Z1388,Z1388⟩,Z2764,(R (R Z3979 u72 72) u78 78)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z6108,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1788 u36 36),Z7606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2895 49),Z4606⟩,⟨⟨(R u20 Z998 20),Z6521,(R u20 Z998 20),(R u20 Z998 20)⟩,(R (R Z2133 u106 106) u107 107),Z3337,(R (R Z4871 u72 72) u112 112)⟩,⟨⟨Z1181,Z6823,Z1181,Z1181⟩,(R u113 Z2516 113),Z3674,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5826 u103 103) u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u124 Z1443 124),Z7390,(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2787,(R Z4042 u72 72)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6212,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u100 Z1867 100),Z7761,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u124 Z2987 124),(R Z4685 u107 107)⟩,⟨⟨(R u29 Z1044 29),Z6581,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2306 45),Z3452,(R Z4899 u72 72)⟩,⟨⟨(R u20 Z1220 20),Z6905,(R u20 Z1220 20),(R u20 Z1220 20)⟩,(R u113 Z2557 113),Z3719,(R Z5516 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5591 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,Z6979,Z1321,Z1321⟩,(R u113 Z2617 113),Z3799⟩,⟨⟨Z354,Z5988,Z354,Z354⟩,⟨(R u29 Z1509 29),Z7518,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2847,(R Z4343 u106 106)⟩,⟨⟨Z926,Z6396,Z926,Z926⟩,Z1974,(R u109 (R u93 Z3141 93) 109),(R Z4801 u72 72)⟩,⟨⟨Z1120,Z6719,Z1120,Z1120⟩,(R u109 Z2363 109),Z3559,(R (R Z5133 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5641 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,Z7091,Z1354,Z1354⟩,Z2742,Z3866⟩,⟨⟨(R u65 Z440 65),Z6056,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7553,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2873,(R Z4451 u112 112)⟩,⟨⟨(R Z984 u84 84),Z6464,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2040,(R u63 (R Z3237 u61 61) 63),(R (R Z4832 u72 72) u107 107)⟩,⟨⟨Z1148,Z6795,Z1148,Z1148⟩,(R u49 Z2500 49),Z3632,(R (R Z5183 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5796 u106 106) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,Z7227,Z1401,Z1401⟩,Z2772,(R Z3992 u72 72)⟩,⟨⟨(R u79 Z555 79),Z6132,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7638,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u113 Z2939 113),Z4616⟩,⟨⟨(R u20 Z1002 20),Z6536,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R Z2158 u44 44),Z3375,(R (R (R Z4878 u72 72) u103 103) u112 112)⟩,⟨⟨(R Z1195 u95 95),Z6827,(R Z1195 u95 95),(R Z1195 u95 95)⟩,(R u113 Z2521 113),Z3680,Z5479⟩⟩,⟨⟨⟨Z263,(R (R Z5839 u106 106) u107 107),Z263,Z263⟩,⟨(R u29 Z1473 29),Z7492,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u63 Z2807 63),(R Z4139 u78 78)⟩,⟨⟨(R Z695 u16 16),Z6256,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1924,Z7808,Z1924,Z1924⟩,(R u63 Z3012 63),(R Z4702 u112 112)⟩,⟨⟨(R u93 Z1077 93),Z6596,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2316 109),Z3458,(R (R Z5095 u78 78) u106 106)⟩,⟨⟨(R u96 Z1242 96),Z6918,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u49 Z2577 49),Z3735,(R Z5551 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5559 u103 103) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1267 29),Z6950,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u49 Z2589 49),Z3759⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5855 u107 107) u112 112),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),Z7502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2835 u127 127),(R (R Z4167 u78 78) u107 107)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z6288,(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,Z1937,(R u124 Z3034 124),(R (R Z4754 u72 72) u78 78)⟩,⟨⟨Z1096,Z6624,Z1096,Z1096⟩,Z2329,Z3527,(R Z5106 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5620 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1330,Z7010,Z1330,Z1330⟩,(R u124 (R u100 Z2662 100) 124),Z3823⟩,⟨⟨Z365,Z6000,Z365,Z365⟩,⟨(R u93 Z1531 93),Z7527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2853,Z4356⟩,⟨⟨(R Z931 u84 84),Z6416,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1983,(R u64 Z3172 64),(R Z4809 u72 72)⟩,⟨⟨Z1132,Z6737,Z1132,Z1132⟩,(R u63 (R u45 Z2394 45) 63),Z3569,(R Z5161 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5675 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1360,Z7125,Z1360,Z1360⟩,Z2755,Z3879⟩,⟨⟨(R u12 Z471 12),Z6068,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2885,Z4464⟩,⟨⟨(R u20 Z991 20),Z6488,(R u20 Z991 20),(R u20 Z991 20)⟩,(R Z2053 u36 36),Z3318,(R (R Z4841 u72 72) u103 103)⟩,⟨⟨Z1167,Z6807,Z1167,Z1167⟩,(R u113 Z2509 113),Z3642,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5803 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1411 u95 95),Z7244,(R Z1411 u95 95),(R Z1411 u95 95)⟩,Z2777,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u12 Z579 12),Z6156,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7680,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R Z2968 u60 60),(R Z4644 u103 103)⟩,⟨⟨(R u20 Z1007 20),Z6552,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R Z2211 u44 44),Z3399,(R (R Z4885 u72 72) u106 106)⟩,⟨⟨(R u20 Z1202 20),Z6842,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u49 Z2528 49),Z3691,(R Z5492 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5567 u106 106) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1287 93),Z6955,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2604 113),Z3763⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5956,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),Z7507,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2840,(R Z4176 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6360,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1945,(R u124 Z3087 124),(R (R (R Z4761 u72 72) u78 78) u106 106)⟩,⟨⟨Z1108,Z6668,Z1108,Z1108⟩,(R u45 Z2333 45),Z3533,(R Z5118 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5628 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1335,Z7082,Z1335,Z1335⟩,(R u49 Z2682 49),Z3843⟩,⟨⟨(R Z375 u16 16),Z6020,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7537,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u64 Z2858 64),(R Z4402 u112 112)⟩,⟨⟨Z936,Z6436,Z936,Z936⟩,Z2001,(R Z3205 u128 128),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1139,Z6751,Z1139,Z1139⟩,(R u49 Z2491 49),Z3575,(R (R (R Z5172 u78 78) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5696 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1381,Z7205,Z1381,Z1381⟩,Z2760,Z3883⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6088,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1736 u36 36),Z7583,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2890 u128 128),(R Z4595 u106 106)⟩,⟨⟨(R u20 Z995 20),Z6512,(R u20 Z995 20),(R u20 Z995 20)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3326,(R Z4847 u72 72)⟩,⟨⟨Z1173,Z6818,Z1173,Z1173⟩,(R u113 Z2513 113),Z3666,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5812,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z7312,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,Z2782,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z6188,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7725,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2979,(R Z4660 u106 106)⟩,⟨⟨(R u20 Z1014 20),Z6572,(R u20 Z1014 20),(R u20 Z1014 20)⟩,(R u45 Z2301 45),Z3436,(R (R Z4892 u72 72) u107 107)⟩,⟨⟨(R u20 Z1208 20),Z6876,(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u113 Z2553 113),Z3715,(R Z5501 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5579 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1309,Z6973,Z1309,Z1309⟩,(R u113 Z2614 113),Z3773⟩,⟨⟨Z323,Z5976,Z323,Z323⟩,⟨(R u29 Z1506 29),Z7514,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2844,Z4334⟩,⟨⟨Z883,Z6380,Z883,Z883⟩,Z1971,(R u124 (R u108 Z3094 108) 124),(R (R Z4766 u72 72) u78 78)⟩,⟨⟨Z1117,Z6692,Z1117,Z1117⟩,(R u45 Z2337 45),Z3540,(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5634 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1347,Z7086,Z1347,Z1347⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨(R u1 Z408 1),Z6036,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z7543,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,Z2867,(R Z4443 u106 106)⟩,⟨⟨Z979,Z6452,Z979,Z979⟩,Z2034,(R u64 (R u63 Z3216 63) 64),(R Z4829 u72 72)⟩,⟨⟨Z1144,Z6777,Z1144,Z1144⟩,(R u49 Z2496 49),Z3594,(R (R (R Z5178 u78 78) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5791 u103 103) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,Z7215,Z1394,Z1394⟩,Z2768,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨Z512,Z6120,Z512,Z512⟩,⟨(R Z1789 u36 36),Z7618,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2902 49),Z4607⟩,⟨⟨(R u20 Z999 20),Z6524,(R u20 Z999 20),(R u20 Z999 20)⟩,Z2144,Z3339,(R Z4872 u72 72)⟩,⟨⟨Z1184,Z6824,Z1184,Z1184⟩,(R u113 Z2517 113),Z3675,(R Z5474 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5828 u103 103) u112 112),Z247,Z247⟩,⟨(R u124 (R u96 Z1446 96) 124),Z7489,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,(R u63 Z2795 63),(R Z4044 u72 72)⟩,⟨⟨(R Z692 u16 16),Z6216,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u45 Z1873 45),Z7789,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2990,(R Z4688 u107 107)⟩,⟨⟨(R u29 Z1057 29),Z6584,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R (R u45 Z2312 45) u61 61),Z3454,(R Z5088 u78 78)⟩,⟨⟨(R u96 Z1229 96),Z6906,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2558 113),Z3722,Z5517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5593 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1322,Z6984,Z1322,Z1322⟩,Z2628,Z3811⟩,⟨⟨Z356,Z5989,Z356,Z356⟩,⟨(R u29 Z1510 29),Z7520,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u64 Z2848 64),(R Z4344 u106 106)⟩,⟨⟨Z927,Z6404,Z927,Z927⟩,Z1975,(R u109 (R u93 Z3150 93) 109),(R Z4804 u72 72)⟩,⟨⟨Z1121,Z6720,Z1121,Z1121⟩,(R (R (R Z2381 u78 78) u106 106) u112 112),Z3563,(R Z5136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5643 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,Z7093,Z1355,Z1355⟩,Z2749,Z3868⟩,⟨⟨(R u65 Z447 65),Z6060,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7555,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2876,(R Z4452 u112 112)⟩,⟨⟨(R Z985 u84 84),Z6472,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2045,(R u64 (R u63 Z3266 63) 64),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z1154,Z6798,Z1154,Z1154⟩,(R u49 Z2502 49),Z3633,(R (R Z5185 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5797 u106 106) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,Z7230,Z1406,Z1406⟩,Z2773,(R Z3994 u72 72)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6136,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u100 Z1851 100),Z7639,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2942,(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R u20 Z1003 20),Z6540,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R Z2159 u44 44),Z3385,(R (R Z4879 u72 72) u103 103)⟩,⟨⟨(R Z1196 u95 95),Z6833,(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u49 Z2523 49),Z3683,(R (R Z5483 u103 103) u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z5843 u106 106) u112 112),Z267,Z267⟩,⟨(R u29 Z1474 29),Z7493,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2810,(R Z4143 u78 78)⟩,⟨⟨Z696,Z6264,Z696,Z696⟩,⟨Z1925,Z7810,Z1925,Z1925⟩,(R u63 Z3017 63),(R Z4704 u112 112)⟩,⟨⟨(R u93 Z1082 93),Z6608,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2320 109),Z3498,(R (R Z5096 u78 78) u107 107)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),Z6946,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u49 Z2578 49),Z3739,(R Z5552 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5561 u103 103) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1278,Z6951,Z1278,Z1278⟩,(R u49 Z2591 49),Z3760⟩,⟨⟨(R Z296 u72 72),(R Z5858 u107 107),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1488 93),Z7503,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1940,(R (R Z3051 u107 107) u127 127),(R (R Z4755 u72 72) u78 78)⟩,⟨⟨Z1099,Z6656,Z1099,Z1099⟩,(R u45 Z2330 45),Z3528,(R (R Z5110 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5621,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1331,Z7011,Z1331,Z1331⟩,(R u124 Z2665 124),Z3824⟩,⟨⟨Z366,Z6008,Z366,Z366⟩,⟨(R u93 Z1533 93),Z7531,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u64 Z2854 64),Z4362⟩,⟨⟨(R Z932 u84 84),Z6420,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1984,Z3176,(R Z4811 u72 72)⟩,⟨⟨Z1133,Z6743,Z1133,Z1133⟩,(R u63 (R u45 Z2396 45) 63),Z3570,(R Z5163 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5676,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1374,Z7165,Z1374,Z1374⟩,Z2756,Z3880⟩,⟨⟨(R u12 Z472 12),Z6072,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1712,Z7573,Z1712,Z1712⟩,(R Z2887 u128 128),(R Z4496 u112 112)⟩,⟨⟨(R u20 Z992 20),Z6496,(R u20 Z992 20),(R u20 Z992 20)⟩,(R Z2055 u36 36),Z3319,(R (R Z4843 u72 72) u107 107)⟩,⟨⟨Z1169,Z6810,Z1169,Z1169⟩,(R u113 Z2510 113),Z3644,Z5429⟩⟩,⟨⟨⟨Z141,(R Z5805 u107 107),Z141,Z141⟩,⟨Z1413,Z7285,Z1413,Z1413⟩,Z2778,(R (R Z4023 u72 72) u106 106)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z6164,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7688,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R Z2970 u60 60),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨(R u20 Z1008 20),Z6556,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R Z2212 u44 44),Z3432,(R (R Z4887 u72 72) u106 106)⟩,⟨⟨Z1204,Z6850,Z1204,Z1204⟩,(R u49 Z2530 49),Z3707,(R (R Z5494 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5572 u107 107) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),Z6959,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2605 113),Z3764⟩,⟨⟨Z300,Z5960,Z300,Z300⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z7508,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,Z2841,(R Z4182 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6361,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1948,(R u124 (R u108 Z3088 108) 124),(R (R (R Z4762 u72 72) u78 78) u107 107)⟩,⟨⟨Z1111,Z6676,Z1111,Z1111⟩,(R u45 Z2334 45),Z3536,(R (R Z5121 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5630 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,Z7083,Z1343,Z1343⟩,(R u49 Z2687 49),Z3847⟩,⟨⟨(R Z377 u16 16),Z6024,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7540,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2859,(R Z4404 u112 112)⟩,⟨⟨(R u20 Z941 20),Z6440,(R u20 Z941 20),(R u20 Z941 20)⟩,Z2030,(R Z3206 u128 128),(R Z4822 u72 72)⟩,⟨⟨Z1140,Z6752,Z1140,Z1140⟩,(R u49 Z2493 49),Z3589,(R (R (R Z5173 u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5698 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,Z7207,Z1382,Z1382⟩,Z2762,Z3884⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z6092,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1763 u106 106),Z7584,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2891 u128 128),(R Z4596 u106 106)⟩,⟨⟨(R u20 Z996 20),Z6516,(R u20 Z996 20),(R u20 Z996 20)⟩,Z2083,Z3333,(R (R Z4869 u72 72) u106 106)⟩,⟨⟨Z1175,Z6820,Z1175,Z1175⟩,(R u113 Z2514 113),Z3671,Z5439⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5818 u103 103) u106 106) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z7314,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,Z2783,(R Z4035 u72 72)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6200,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u100 Z1863 100),Z7727,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u124 Z2983 124),(R Z4667 u106 106)⟩,⟨⟨(R u20 Z1015 20),Z6577,(R u20 Z1015 20),(R u20 Z1015 20)⟩,(R u45 Z2302 45),Z3439,(R (R Z4894 u72 72) u112 112)⟩,⟨⟨Z1211,Z6887,Z1211,Z1211⟩,(R u113 Z2554 113),Z3716,Z5504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5582,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1310,Z6976,Z1310,Z1310⟩,(R u113 Z2615 113),Z3793⟩,⟨⟨(R Z325 u15 15),Z5980,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨(R u29 Z1507 29),Z7516,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u64 Z2845 64),Z4335⟩,⟨⟨(R u20 Z894 20),Z6384,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1972,(R u124 (R u108 Z3098 108) 124),(R Z4799 u72 72)⟩,⟨⟨Z1118,Z6704,Z1118,Z1118⟩,(R u45 Z2338 45),Z3542,(R Z5129 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5636 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1348,Z7087,Z1348,Z1348⟩,(R u113 Z2720 113),Z3856⟩,⟨⟨(R u1 Z420 1),Z6048,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z7544,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2869,(R Z4449 u112 112)⟩,⟨⟨Z980,Z6456,Z980,Z980⟩,Z2038,(R u63 Z3228 63),(R (R Z4830 u72 72) u103 103)⟩,⟨⟨Z1145,Z6793,Z1145,Z1145⟩,(R u49 Z2497 49),Z3595,(R (R Z5179 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5792 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,Z7216,Z1395,Z1395⟩,Z2769,(R Z3990 u72 72)⟩,⟨⟨(R u12 Z522 12),Z6124,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7625,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u113 Z2928 113),Z4608⟩,⟨⟨(R u20 Z1000 20),Z6528,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z2156,Z3361,(R Z4874 u72 72)⟩,⟨⟨Z1187,Z6825,Z1187,Z1187⟩,(R u113 Z2518 113),Z3677,(R Z5475 u107 107)⟩⟩,⟨⟨⟨Z261,(R (R Z5830 u103 103) u112 112),Z261,Z261⟩,⟨(R u124 (R u96 Z1452 96) 124),Z7490,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,(R u63 Z2796 63),(R Z4130 u78 78)⟩,⟨⟨(R Z693 u16 16),Z6220,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1894,Z7803,Z1894,Z1894⟩,Z2999,(R Z4694 u112 112)⟩,⟨⟨(R u93 Z1070 93),Z6588,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2313 109),Z3455,(R Z5089 u78 78)⟩,⟨⟨Z1231,Z6909,Z1231,Z1231⟩,Z2575,Z3724,Z5519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,Z6987,Z1327,Z1327⟩,(R (R Z2649 u36 36) u60 60),Z3813⟩,⟨⟨Z357,Z5992,Z357,Z357⟩,⟨(R u96 (R u93 Z1527 93) 96),Z7522,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,Z2850,(R Z4350 u112 112)⟩,⟨⟨Z928,Z6405,Z928,Z928⟩,Z1976,(R u109 (R u93 Z3151 93) 109),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨Z1122,Z6723,Z1122,Z1122⟩,(R u45 Z2383 45),Z3564,(R (R Z5158 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5645 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,Z7096,Z1356,Z1356⟩,Z2750,Z3874⟩,⟨⟨(R u65 Z452 65),Z6061,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7559,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2878,Z4455⟩,⟨⟨(R Z986 u84 84),Z6476,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2046,(R u64 (R u63 Z3267 63) 64),(R Z4834 u72 72)⟩,⟨⟨Z1155,Z6800,Z1155,Z1155⟩,(R u49 Z2505 49),Z3635,(R Z5188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5798 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1407 u95 95),Z7240,(R Z1407 u95 95),(R Z1407 u95 95)⟩,Z2774,(R Z3998 u72 72)⟩,⟨⟨(R u12 Z567 12),Z6140,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7640,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2946,(R (R Z4631 u103 103) u112 112)⟩,⟨⟨(R u20 Z1004 20),Z6545,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R Z2162 u44 44),Z3393,(R (R Z4881 u72 72) u103 103)⟩,⟨⟨(R Z1198 u95 95),Z6834,(R Z1198 u95 95),(R Z1198 u95 95)⟩,(R u49 Z2524 49),Z3688,(R Z5486 u103 103)⟩⟩,⟨⟨⟨Z269,(R (R Z5845 u106 106) u112 112),Z269,Z269⟩,⟨(R u29 Z1477 29),Z7495,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2817,(R Z4154 u78 78)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z6272,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1930,Z7835,Z1930,Z1930⟩,(R u63 Z3018 63),Z4714⟩,⟨⟨(R u93 Z1083 93),Z6612,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2323 109),Z3508,(R (R Z5097 u78 78) u112 112)⟩,⟨⟨Z1254,Z6947,Z1254,Z1254⟩,(R u49 Z2579 49),Z3741,(R Z5554 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19119 ok19119)
