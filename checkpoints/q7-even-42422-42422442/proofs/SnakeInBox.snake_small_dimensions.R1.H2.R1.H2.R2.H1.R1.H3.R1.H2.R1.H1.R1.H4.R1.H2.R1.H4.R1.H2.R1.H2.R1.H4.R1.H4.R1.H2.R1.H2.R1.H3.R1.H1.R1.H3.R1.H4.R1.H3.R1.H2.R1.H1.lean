import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s32494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 6125057700878335901710) (lf 57349)) (node (lf 57728185999399) (lf 1144037463741677664) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 95662746484776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3408255) (lf 7231952421693516349462) (lf 9597722763)) (node (lf 105015105872015) (lf 1008901980485435408) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315496973) (lf 963864884029276204) (lf 7315496973) (lf 7315496973)) (node (lf 140203773452463) (lf 1107975678689460260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 864777994370547742) (lf 8707908129171172032550) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 774704900767809564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 8265105214304626065460) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 1130534361507938372) (lf 16577896633) (lf 16577896633))) (node (node (lf 14832345237) (lf 864791188510081078) (lf 14832345237) (lf 14832345237)) (node (lf 8389140541) (lf 774706000279437342) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 1144026463994495052) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 9002758780282980319240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3490135) (lf 7231952417295469838350) (lf 1597579)) (node (lf 15772016811) (lf 1144000075715018768) (lf 15772016811) (lf 15772016811)) (node (lf 98530627489893313900199942) (lf 105558351282216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 1130493676355878932) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 105564055535632) (lf 828759099465728036) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 100060793061392) (lf 3691421747) (lf 3691421747)) (node (lf 7449731087) (lf 9371765740242601426990) (lf 7449731087) (lf 7449731087)) (node (lf 16577896691) (lf 1130537658029604902) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087519248530) (lf 112161125400616) (lf 129754184122456) (lf 954862087519248530)) (node (lf 135801968320663) (lf 6715398554930970476572) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 1008906378532208694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 1062977065811017832) (lf 2072701) (lf 2072701))) (node (node (lf 15101075615) (lf 954868685058244672) (lf 15101075615) (lf 15101075615)) (node (lf 16980091037) (lf 9371720695450234617886) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 9298167936022699835476) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 9002839845076273135624) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 747678907909849108) (lf 10000343173)) (node (lf 97318390243469) (lf 95660598951952) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528713) (lf 116553870327848) (lf 4899528713) (lf 4899528713)) (node (lf 16040943787) (lf 1130493676490096662) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204107) (lf 123151745310736) (lf 9076626836764408348708) (lf 17043571204107)) (node (lf 93089501971846011145191444) (lf 954873077803057168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510157841) (lf 1144009971320078382) (lf 6510157841) (lf 6510157841)) (node (lf 139104664576181) (lf 138004548419692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117659959222418) (lf 94568939372588) (lf 8781695115361749106744) (lf 117659959222418)) (node (lf 11511056563710617616424) (lf 8264961085922410414108) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 104576584825608356753915930) (lf 1008911876090347584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783935) (lf 6789032397843495747592) (lf 17114783935) (lf 17114783935))) (node (node (lf 1351717) (lf 112155421147171) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 864777995108745246) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 738675560167014408) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 6789041407241773760524) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617434119) (lf 3162487) (lf 6789140491931134230550) (lf 2617434119)) (node (lf 34637770711055) (lf 900814488306286608) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 8264952087519248678956) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 138000521789476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95668115988618) (lf 89620667285532) (lf 9076870031144286797860) (lf 95668115988618)) (node (lf 6936804533563976614036) (lf 1135023662652096528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 9371810779537410097204) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783987) (lf 1062950677531951160) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056277933621256) (lf 1008913530592428078) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548443) (lf 8265060165114212745244) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 954873077803106376) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8559964864919107715080) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199943) (lf 123158389325902) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 1134993975838097438) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 1130531058946473992) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 6789149493632830849036) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 90119) (lf 3260743) (lf 7305649321597894688782) (lf 90119)) (node (lf 57727112224777) (lf 774704900767711248) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 900818886352863272) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 738675560569667598) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3539327) (lf 9076626829067826954262) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 864790088797028368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 8265096202707324796972) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663150) (lf 96768164323366) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5704687637) (lf 954852741804097566) (lf 891813893100847160) (lf 5704687637)) (node (lf 93696104730989123407757334) (lf 918820090991149084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 864791189248278582) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007273) (lf 1130533262130511942) (lf 2007273) (lf 2007273))) (node (node (lf 1302559) (lf 954863187500105782) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 864777994169024542) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 9371954907919625748556) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 96766150770696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3391835) (lf 6789077440436839301140) (lf 1089541)) (node (lf 59926403915789) (lf 810734797835190288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 109956397858856) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 828747553519894548) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 112155286593552) (lf 1044931881579905060) (lf 112711552835723)) (node (lf 12282388627) (lf 1135007169977434128) (lf 12282388627) (lf 12282388627)) (node (lf 6510207053) (lf 9298023799943902789678) (lf 6510207053) (lf 6510207053)) (node (lf 16577880243) (lf 101166881923128) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 117660831105064) (lf 1071984266475061352) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 9297942725255005323292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 9298113876334496874550) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050138345532) (lf 1130538761970434152) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 123158188507292) (lf 1008911880586788928) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 9297942726354516951070) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 9371954913417183887446) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 891787498916200456) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 1071953478270435348) (lf 11074117765)) (node (lf 130304007577741) (lf 109955994943504) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286981) (lf 139646433083432) (lf 5973286981) (lf 5973286981)) (node (lf 8389501035) (lf 1130504671606538262) (lf 8389501035) (lf 8389501035))) (node (node (lf 43433863553039) (lf 138551552344080) (lf 8781532974780047196196) (lf 43433863553039)) (node (lf 101716973740181) (lf 1144024264971190288) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 9298122879135705120814) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 138005085290612) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825393685) (lf 1008900880973791267) (lf 8560181070686570725444) (lf 3825393685)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 9298113881832055013440) (lf 2056413) (lf 2056413)) (node (lf 17114833121) (lf 639585919782993928) (lf 17114833121) (lf 17114833121))) (node (node (lf 88255274414891845003001860) (lf 954875282128011340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 900806792127774750) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 96766150270984) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 6789077436038792790028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2751537157) (lf 3449251) (lf 8560027923010472411158) (lf 2751537157)) (node (lf 11142328850567594852366) (lf 963864884028997648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044945627757707400) (lf 7896026213243641315372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930401964) (lf 1130511269615927332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1140957193) (lf 963859940924637212) (lf 96768164036646) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 1144031961552699408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 7896107282434980642868) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 1098979474550980664) (lf 17114783959) (lf 17114783959))) (node (node (lf 221203) (lf 864790088998453300) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 1134992876326469660) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1144024264971239496) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 6789140484234552836104) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 139648916504654) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581233) (lf 9371900839435329765406) (lf 1581233) (lf 1581233)) (node (lf 7852564517) (lf 1130534357481406472) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 1062946278478807052) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 9002749776382260445198) (lf 548883)) (node (lf 1400875) (lf 864776894657298448) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1144013269854748712) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 138000521609230) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 107212852920336) (lf 6789149506826970382372) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 954862082686615568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 9371909854331165917228) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909421) (lf 1130512369261789222) (lf 909421) (lf 909421))) (node (node (lf 117108525670547) (lf 1144003926154002462) (lf 1071957878195994680) (lf 117108525670547)) (node (lf 105015777091735) (lf 6715389547731715719196) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 900819986267308086) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306679992) (lf 127553751547992) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 1144001175226744862) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1144030862041055310) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 1098975075229401096) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 7231862348601457147924) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 918821190502694928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 126458200121538) (lf 1135017065582231592) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241481) (lf 137998642118676) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552966797) (lf 10939383824) (lf 1107982276363206692) (lf 112711552966797)) (node (lf 1482805) (lf 105558351282192) (lf 1482805) (lf 1482805)) (node (lf 794703) (lf 9298059828740921819182) (lf 794703) (lf 794703)) (node (lf 68727329415221) (lf 108863463579718) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 30238650327059) (lf 139648916504616) (lf 1099009162774216814) (lf 30238650327059)) (node (lf 35737953558581) (lf 7822230220953321111580) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 9372080996614564446262) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 1130537662727225452) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 9371756724247253647390) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 129752774959212) (lf 827459) (lf 827459)) (node (lf 3260709) (lf 1062924286098604040) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8781478922788425629716) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 117653515862032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 1135030259721961512) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 1062934734277804054) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 783715955829489692) (lf 9002902910864219226148) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 1135019264605519888) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 9372080992216517935150) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 138005219508342) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5973155863) (lf 1135001675037114412) (lf 1044943972181147718) (lf 5973155863)) (node (lf 499755) (lf 7527172387765978988572) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 9298167925027583557696) (lf 2056415) (lf 2056415)) (node (lf 17114603713) (lf 666607517547266056) (lf 17114603713) (lf 17114603713))) (node (node (lf 125906229436549) (lf 1008918477656555596) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 918821190637289502) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 1130504670667014152) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 7231862344203410636812) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 8560036930209727168534) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 810743593928343568) (lf 97318524477583) (lf 97318524477583)) (node (lf 99740291179273090748661770) (lf 7527172396562072010796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735147) (lf 137999715860516) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 1107982276497424422) (lf 12013707411)) (node (lf 65425170178103) (lf 6346391615862070296604) (lf 65425170178103) (lf 65425170178103)) (node (lf 134705007206549) (lf 954862082686828596) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577650871) (lf 1130512371275055172) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 9298113862040845713436) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 9298122893429356281928) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 8707601867903835865096) (lf 3449251) (lf 3449251))) (node (node (lf 100067236438178) (lf 1144030862041055299) (lf 100067236438178) (lf 100067236438178)) (node (lf 680003) (lf 9371954882630858309662) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130538755527983112) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 828739303156154380) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 96766553423886) (lf 1335429)) (node (lf 11745468587) (lf 954848888546885648) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 100060793061416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1062934733740933134) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 4496621584) (lf 8560036937906308562980) (lf 42333143965709)) (node (lf 105564995961004) (lf 1144013269854748688) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 7379517380278345973806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1062940781927301158) (lf 1990771) (lf 1990771))) (node (node (lf 117110136348821) (lf 105564055535656) (lf 1071964475265761348) (lf 117110136348821)) (node (lf 100617327796375) (lf 774704903049543708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 918834384776822838) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072827) (lf 130852286480472) (lf 2072827) (lf 2072827))) (node (node (lf 14966579343) (lf 918839888039215168) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 774706002561171486) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 1135030259721961550) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 828737104132898824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 8781388850795878055956) (lf 2483200005)) (node (lf 130304007577771) (lf 1008893184392282128) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 963882476215304232) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1071941933398343700) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707914) (lf 116553870237712) (lf 8560118002699601379364) (lf 918828892453707914)) (node (lf 31339638464533) (lf 1135012667535654928) (lf 31339638464533) (lf 31339638464533)) (node (lf 794701) (lf 954858784151945262) (lf 794701) (lf 794701)) (node (lf 13724904574675183108148) (lf 127555161251944) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145171) (lf 864785690951942188) (lf 1044936275599753272) (lf 118209782145171)) (node (lf 3825655849) (lf 7084369465202851627036) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 9371846814931498893376) (lf 761883) (lf 761883)) (node (lf 14093884496544365527102) (lf 1108016360619688046) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351843) (lf 109956397858883) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 9297978755151535980574) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 698136016694919176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 9076842994153359736840) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 1071938082557329428) (lf 4764803079)) (node (lf 8707709976289488437388) (lf 783720896249823248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 8264925065921484406828) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 1130538756467507222) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988618) (lf 864776894858919964) (lf 8707908128071660404772) (lf 95668115988618)) (node (lf 134702591025301) (lf 123151745400848) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 9371765743541136310324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975162455) (lf 101165472350264) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5973155849) (lf 95668451000366) (lf 9076861061328427384936) (lf 5973155849)) (node (lf 94905178124558540946620442) (lf 9371846795140289593372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 7822338331533634011208) (lf 1728667) (lf 1728667)) (node (lf 1843393) (lf 6051207670890045292552) (lf 1843393) (lf 1843393))) (node (node (lf 1026919682161262724) (lf 117653516173347) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 175926223011896) (lf 9371864810638310735902) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 1130512367248523272) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 8781388846397831544844) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13422895236) (lf 3506557) (lf 96767090294806) (lf 13422895236)) (node (lf 131403519221903) (lf 918829986595848208) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 918828887218683948) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449731119) (lf 1071946881670430756) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 783715955963707422) (lf 8707691956389057855526) (lf 14161436819)) (node (lf 30239992635415) (lf 7895918118056491204636) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 1144013269854961716) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 1130531062973005892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606868) (lf 1135006073083625524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 9371909845535072895004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 954875276826361932) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 31338833174565) (lf 1144031961552699459) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 94563234840616) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 96767426265100) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 9076861010750892507148) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 792723703900438542) (lf 90117)) (node (lf 57727112241161) (lf 1144052854756982908) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 1008901980485435432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1130533258238197772) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3441023) (lf 7305739397988488773654) (lf 11476770955)) (node (lf 131403384938639) (lf 1135002771930857488) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1008900880974069804) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663206) (lf 1130538757407031332) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1946329093) (lf 900809546275553310) (lf 9076843010646034153510) (lf 1946329093)) (node (lf 93696104730989123407855654) (lf 819740897712603164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 9371909858729212428340) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023657) (lf 138001997561926) (lf 2023657) (lf 2023657))) (node (node (lf 12684861581) (lf 918834390481076278) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 783713199668396062) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 8265096220299510841420) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 828759097586679816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3211609) (lf 1071934784022446094) (lf 1335443)) (node (lf 15771984011) (lf 86864103194640) (lf 15771984011) (lf 15771984011)) (node (lf 98531217785703672605851654) (lf 1008911876090232872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1130494775867523092) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 105557613084688) (lf 882802294994272292) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 954863182198259728) (lf 12282405043) (lf 12282405043)) (node (lf 43435743043599) (lf 864786791201767470) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 1130538757541249062) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087049461892) (lf 112163272884264) (lf 130853695766616) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 7379481341585722294300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1135007169977630774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347548) (lf 1130533264412213352) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15101075613) (lf 954868679756505152) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 9371954912317672259668) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 7305793433487435923464) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 828759098391986196) (lf 11074084997)) (node (lf 130304007577765) (lf 98959536488464) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 117653516173352) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 1130494776001740822) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204103) (lf 123158389325840) (lf 7305793448880598712356) (lf 17043571204103)) (node (lf 93091568025198314593337364) (lf 963880277192015888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 598033) (lf 8265096203806836424750) (lf 598033) (lf 598033)) (node (lf 16980549845) (lf 130853696135278) (lf 16980549845) (lf 16980549845))) (node (node (lf 117659959279767) (lf 954857689941966892) (lf 8781713129760258621496) (lf 117659959279767)) (node (lf 106115288719541) (lf 9297978754052024352796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1135012667535769664) (lf 1827037) (lf 1827037)) (node (lf 17114718399) (lf 630578720528236552) (lf 17114718399) (lf 17114718399))) (node (node (lf 29140078370853) (lf 112161125417036) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 7822284265248361283614) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130493675550572552) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 6051198665889813790732) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 7231862349700968775702) (lf 4764917767)) (node (lf 61026049777679) (lf 918828887084204048) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9297969755648862617644) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 828752501791981604) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 85767142006812) (lf 828759099599945766) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 1144030862041055248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 7527172400960118521908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1130533261190987832) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 954848888547295260) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 963880277192065096) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 9076473698983914684424) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 138549404860494) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953526449) (lf 1144001175227056158) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 1062934733338279944) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 828759097855115276) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 738668410120208398) (lf 548871)) (node (lf 57728185999369) (lf 783712100156669968) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 918833285130780712) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 1130493675953225742) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 109962102112323) (lf 1071939182068957206) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 900818886352863248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 9371900847131911159852) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017630382) (lf 138000521805862) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801187861) (lf 963859941058854942) (lf 101166881636408) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 85767141785628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 7822284278442500816950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007225) (lf 1130534361642156102) (lf 2007225) (lf 2007225))) (node (node (lf 10551816850382935736334) (lf 963870386754863158) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 900806791724859422) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 963886874261880910) (lf 8523620447) (lf 8523620447)) (node (lf 3211535) (lf 1044931879700856840) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3539291) (lf 675621313871790100) (lf 872488965)) (node (lf 11068316684945203691532) (lf 819741997224149008) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 117661167575234) (lf 954873077803057192) (lf 117661167575234) (lf 117661167575234)) (node (lf 7047028777) (lf 1130504671472320532) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293049477) (lf 112161125400592) (lf 1062946280089419812) (lf 95118293049477)) (node (lf 16308953267) (lf 1144014369366392848) (lf 16308953267) (lf 16308953267)) (node (lf 647245) (lf 7527172397661583638574) (lf 647245) (lf 647245)) (node (lf 16309182643) (lf 138001058758712) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691241495) (lf 123156241842216) (lf 1099005864239333480) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 9371729701549977747484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 9371909859828724056118) (lf 5973401673) (lf 5973401673)) (node (lf 114852565098911132447113276) (lf 1071986464089030764) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123158188507292) (lf 1008913531800387648) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523358271) (lf 9371729702649489375262) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 9372081014206750490710) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 8560181037701221892104) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3260777) (lf 1098975076034707476) (lf 13221601413)) (node (lf 130304812884133) (lf 112155286634512) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 963886874261880872) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 1130511268676403222) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863667727) (lf 139648916504592) (lf 9076680879959936892964) (lf 43433863667727)) (node (lf 99517816152213) (lf 112155421147152) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 9371909855430677545006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443416757) (lf 135251742343195) (lf 16443416757) (lf 16443416757))) (node (node (lf 5972877333) (lf 1008900885470511148) (lf 1044942872669519940) (lf 5972877333)) (node (lf 105565532897460) (lf 8265006121918684200988) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 9371900858127027437632) (lf 1810587) (lf 1810587)) (node (lf 17114833089) (lf 5534689829625983565832) (lf 17114833089) (lf 17114833089))) (node (node (lf 88255274414894044026257412) (lf 954875276826345539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 8265042151815214858270) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 96767426232328) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 6125057699778824273932) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 8781388851895389683734) (lf 2751602697)) (node (lf 11142328850567594819598) (lf 1008900880973791248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044945627757707400) (lf 8264961094718503436332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 891802896575283236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 963856087936163868) (lf 1044931881714122790) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1135030259721961488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 8265042163909842763828) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 1130537659237564472) (lf 17114783927) (lf 17114783927))) (node (node (lf 221195) (lf 900818892459933748) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 1144000075715428380) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 8265096218100487585864) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 7231862342004387381256) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120682653817520134) (lf 139646433083459) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 9298122870339612098590) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1098963530357309448) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 1071953477733564428) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 9076536752677232869390) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 900805692213133328) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 864791188308672552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1130504671069667342) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559941) (lf 89620801110032) (lf 7231871364596804927524) (lf 15944059559941)) (node (lf 106114751783085) (lf 963869282075574288) (lf 106114751783085) (lf 106114751783085)) (node (lf 990904631520952460) (lf 9298167914032467279916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 909417) (lf 137999850078246) (lf 909417) (lf 909417))) (node (node (lf 117110136283283) (lf 1144001175226966046) (lf 1098979475960266808) (lf 117110136283283)) (node (lf 101717107859607) (lf 7084324429206577840156) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 8265042165009354391606) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 138004279394392) (lf 2056315) (lf 2056315))) (node (node (lf 10671546511) (lf 1135007172595253302) (lf 10671546511) (lf 10671546511)) (node (lf 12953559197) (lf 6420241643651337650206) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1008923970718318670) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 1107982274484158472) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 7305649324896429572116) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 86866653331472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 1144024264971190312) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 1130531059751780372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774704907278172292) (lf 5235040272) (lf 7231952429390097743908) (lf 774704907278172292)) (node (lf 31339638579237) (lf 954868679756480528) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510206993) (lf 918829986730311726) (lf 6510206993) (lf 6510206993)) (node (lf 68727329300533) (lf 138001998282822) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 882806687940509752) (lf 47832447049751)) (node (lf 3825655861) (lf 7896017197248293535772) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565960) (lf 7527172407557188288576) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093884496544902529118) (lf 1108015261108060268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 319523) (lf 1144019866924638272) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 7084369466302363254814) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 138004682096667) (lf 827427) (lf 827427)) (node (lf 3309861) (lf 1071931485487562760) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 882786896731209748) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 123151745089552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 1144037459110920232) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 1130533258909286422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81605370723245044590043146) (lf 810737553593761820) (lf 1044925280483475492) (lf 81605370723245044590043146)) (node (lf 103916265447573) (lf 1144026463994478608) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 7084369478396991160372) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 882806692436803640) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 1144008874291871788) (lf 9076861042636729712710) (lf 3825377289)) (node (lf 516147) (lf 900805692616146972) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 9371954901322555981888) (lf 1826971) (lf 1826971)) (node (lf 2072801) (lf 8559955857719852957704) (lf 2072801) (lf 2072801))) (node (node (lf 810742502000967812) (lf 1008918479804039244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047702584) (lf 7896125284738862252062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 882790748243132424) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 7305649320498383061004) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122436) (lf 3416479) (lf 9076545764274534137878) (lf 1122436)) (node (lf 131403519221927) (lf 819750793317302288) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 900814488709169196) (lf 15772262603) (lf 15772262603)) (node (lf 8523735143) (lf 1044925283906158628) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 1144003926019784732) (lf 7231952430489609371686) (lf 14161191059)) (node (lf 31339772698647) (lf 6420178592157042720796) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 963869282075787316) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 107762542116932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269899) (lf 963869287243235380) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9371900838335818137628) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 9371909869724328706120) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 9002749773083725561864) (lf 3482023) (lf 3482023))) (node (node (lf 126455515504802) (lf 1008923977362178134) (lf 126455515504802) (lf 126455515504802)) (node (lf 1614019) (lf 9372080983420424912926) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130484879725854732) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 882782498684698636) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1044931880103510030) (lf 1597573)) (node (lf 11611234443) (lf 963856087935844368) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 1008906378532012072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1130533258372415502) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 98966985670672) (lf 8707610890496253411364) (lf 42334217707533)) (node (lf 12886352046) (lf 864791188308672528) (lf 12886352046) (lf 12886352046)) (node (lf 1062970472097415308) (lf 7822239238048180518958) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 109962102112296) (lf 108863463030854) (lf 117110136283269)) (node (lf 135801968418983) (lf 8264916049926136627228) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 8265060179407863906358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 138004682096728) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 7895981169550786134046) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1144037459110920270) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 8560117987306438590472) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 9076536755975767752724) (lf 4630683653)) (node (lf 95119232770189) (lf 1134993975837704208) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 1008918473160097832) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1130534358286712852) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 117658683621392) (lf 8707691955289546227748) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 1144019866924613648) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510190609) (lf 963865983540903982) (lf 6510190609) (lf 6510190609)) (node (lf 16980549875) (lf 138004279984232) (lf 16980549875) (lf 16980549875))) (node (node (lf 118209782210711) (lf 900814494413422636) (lf 1071957873766629432) (lf 118209782210711)) (node (lf 4362543157) (lf 7379517370382741323804) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 918839882334961728) (lf 778323) (lf 778323)) (node (lf 115457101795695841518534718) (lf 1130538762373087342) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 109964249645128) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 9371765731446508404766) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130481580922486792) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 9076861008551869251592) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 9076861015148939018260) (lf 1543626759)) (node (lf 1433647) (lf 810742494416699408) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 7379508371979579588652) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590605) (lf 747687708499165220) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10604372106) (lf 900809546141335580) (lf 8781695104366632828964) (lf 10604372106)) (node (lf 103915996881045) (lf 138546787237904) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 864790089736650804) (lf 1744981) (lf 1744981)) (node (lf 69826975162423) (lf 138001058037816) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1261038683465875464) (lf 954858789453594670) (lf 9076870070726705397868) (lf 1261038683465875464)) (node (lf 1564861) (lf 918820091125661724) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 8265060189303468556360) (lf 2056395) (lf 2056395)) (node (lf 139654889996480) (lf 792716006916276232) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 8412526040113556504708) (lf 117653516173379) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 954849988058923038) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 85221278679048) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 9002749775282748817420) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1638537) (lf 3539325) (lf 1062946279149895702) (lf 1638537)) (node (lf 96218744414351) (lf 95662746484752) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 1130534359360454692) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 8781478932684030279718) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 8264852999531353325596) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 7896161325630509187124) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 1062957274601717828) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606860) (lf 1144013272338382900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 9298167905236374257692) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 963882476215320652) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 747672310840082440) (lf 3211529) (lf 3211529))) (node (node (lf 22542605918217) (lf 1135030262339436640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1008900880973791272) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 138000521592844) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 6051198666989325418510) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 6789140487533087719438) (lf 155653)) (node (lf 31338833158153) (lf 1144052852273938499) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 819754091852234792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1130534357749841932) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3473791) (lf 828744800714293270) (lf 13624254603)) (node (lf 131404458745999) (lf 1144009971319816208) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871749) (lf 1135001672419491884) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 96768163627035) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3557007381) (lf 89620801503262) (lf 9076861025044543668262) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 864776894657396764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 9371954894725486215220) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023609) (lf 1130531063107223622) (lf 2023609) (lf 2023609))) (node (node (lf 14832345229) (lf 100066497511478) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 810734797835272222) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 9371909871923351961676) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 882802293115224072) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3277145) (lf 9076861011850404134926) (lf 1597587)) (node (lf 8633859947400709554314) (lf 774706000279355408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 1144019866924613672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 96767426330644) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 109955995164688) (lf 891809494249029668) (lf 95118293049483)) (node (lf 12148170899) (lf 963870381587218448) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 7822284274044454305838) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 101166881374235) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087519248516) (lf 10939383848) (lf 135251742343256) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 783712102304301084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1144014369366589494) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 1130534363923857512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12886196380) (lf 963875884313002048) (lf 12886196380) (lf 12886196380)) (node (lf 4362592311) (lf 7895990176750040891422) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 9372081013107238862932) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 882780299661443080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 96766956077076) (lf 13221568645)) (node (lf 103915728511117) (lf 100059182333968) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 123151745400872) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 96767426347030) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 138549404860432) (lf 882795692824231972) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 1008916274136809488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 794641) (lf 9298113871936450363438) (lf 794641) (lf 794641)) (node (lf 16980549813) (lf 138004682637422) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870386419851410) (lf 954857684640227372) (lf 9076861034940148318264) (lf 963870386419851410)) (node (lf 12416639157) (lf 7379562406379015110684) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1144019866924728384) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 792711608869699592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044227608610) (lf 112163272900684) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 9371810767442782191646) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 747682759421771784) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 6051207673089068548108) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3277175) (lf 7305649325995941199894) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 94563234840592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 127556839325892) (lf 7379517379178834346028) (lf 127556839325892) (lf 127556839325892)) (node (lf 1135037413930598572) (lf 1130504672546062372) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973581) (lf 107212853329948) (lf 882802295128490022) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 1008923970718318608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 900818886755680308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 1071957876786708536) (lf 16577880247) (lf 16577880247))) (node (node (lf 237595) (lf 819754099167117364) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 963856087936253980) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1008916274136858696) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 6125057697579801018376) (lf 3227907) (lf 3227907))) (node (node (lf 88858040197222780681601030) (lf 138546787237955) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953526449) (lf 8265096195010743402526) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 1130533257969762312) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 96766419206156) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 8560027918612425900046) (lf 155659)) (node (lf 10920724715757726105608) (lf 810733698323546128) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125907571875973) (lf 98961281417256) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 1130494775464869902) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 89620666875920) (lf 9076861016248450646038) (lf 1155085)) (node (lf 8781505959783715651726) (lf 918833285130780688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 8265105209906579554348) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983726) (lf 828753601303609382) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371454885892) (lf 1008913529518686238) (lf 1044936280431722552) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 1008892084880736284) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443580601) (lf 1130537660177088582) (lf 16443580601) (lf 16443580601))) (node (node (lf 10551960965571011592206) (lf 963877534855512118) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107741) (lf 86866653413406) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1008922871206674510) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 1062946278210371592) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 792723704303091732) (lf 1409359877)) (node (lf 11068532865973856059428) (lf 864777994168942608) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 126457260597442) (lf 963880277192015912) (lf 126457260597442) (lf 126457260597442)) (node (lf 13282128667113555558440) (lf 1130511268542185492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112710479093893) (lf 112163272884240) (lf 1071953479344177188) (lf 112710479093893)) (node (lf 16308920467) (lf 900825483422728208) (lf 16308920467) (lf 16308920467)) (node (lf 5302231057) (lf 900815588220796974) (lf 5302231057) (lf 5302231057)) (node (lf 9224480056519836713138) (lf 107763951951940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838725143) (lf 123158389325864) (lf 1071986465498316908) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 7084360458003596869660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 9298167919530025418806) (lf 6510288981) (lf 6510288981)) (node (lf 16980549869) (lf 1130534364192292972) (lf 16980549869) (lf 16980549869))) (node (node (lf 15033958558) (lf 1135012670153392192) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 6715425577628246376478) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 9372081019704308629600) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 8781541966586139164680) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 828743701202665492) (lf 11074183301)) (node (lf 130303739076749) (lf 5234819088) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 1008922871206674472) (lf 4899512329) (lf 4899512329)) (node (lf 8389501005) (lf 1130512368188047382) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 139646432993296) (lf 891802892078989348) (lf 81604190059559036492267526)) (node (lf 134702322573477) (lf 954875276826345488) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 9298167915131978907694) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 135251742646390) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825393673) (lf 1008900880973979692) (lf 1062957271447437380) (lf 3825393673)) (node (lf 516157) (lf 9298023790048298139676) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8265105220901695832128) (lf 1827027) (lf 1827027)) (node (lf 2089185) (lf 792714907404632072) (lf 2089185) (lf 2089185))) (node (node (lf 99517413499013) (lf 954875284275494988) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9298059819944828796958) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 138000521560072) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 792723703766220812) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 9076536757075279380502) (lf 4899086345)) (node (lf 97318524510375) (lf 1135001672419213328) (lf 97318524510375) (lf 97318524510375)) (node (lf 127556839325832) (lf 864785691690139692) (lf 127556839325832) (lf 127556839325832)) (node (lf 1135037413527748780) (lf 1130512369127571492) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1543675923) (lf 1008895937198424092) (lf 1062946280223637542) (lf 1543675923)) (node (lf 1499191) (lf 1144037459110920208) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 9298059832039456702516) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 1107986673805738040) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 918833290969448500) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 7896161312436369653788) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 9371900862525073948744) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 738665111585325064) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 1135023665269669972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 9371909846634584522782) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1130537656016338952) (lf 15906709733) (lf 15906709733)) (node (lf 3440961) (lf 1098975075497836556) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 828759097989333006) (lf 1138821)) (node (lf 7181033515) (lf 918820090991050768) (lf 7181033515) (lf 7181033515)) (node (lf 7822338331541218279556) (lf 900819985864507432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 137998239465486) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740152582149) (lf 86865915133968) (lf 7305658340891777351716) (lf 24740152582149)) (node (lf 105564995961004) (lf 1008905279020367888) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062962225558880396) (lf 9371954890327439704108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 893033) (lf 1044926383417786406) (lf 893033) (lf 893033))) (node (node (lf 99516339626117) (lf 94568939094056) (lf 1107986675215024184) (lf 99516339626117)) (node (lf 135802102669479) (lf 7379472334386467536924) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 9298059833138968330294) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 129752774836312) (lf 1024123) (lf 1024123))) (node (node (lf 12819095703) (lf 1144014371850010678) (lf 12819095703) (lf 12819095703)) (node (lf 16980123837) (lf 6715389548831227346974) (lf 16980123837) (lf 16980123837)) (node (lf 8523604047) (lf 1135024762163740750) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 7231952413996934955016) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 738671708655091732) (lf 2483134469)) (node (lf 97318390292645) (lf 954849988058529808) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 112155421147176) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 1062934734143586324) (lf 1925227) (lf 1925227))) (node (node (lf 918820095354028164) (lf 13086867472) (lf 7305739405685070168100) (lf 918820095354028164)) (node (lf 64324987412517) (lf 963875879145439248) (lf 64324987412517) (lf 64324987412517)) (node (lf 647185) (lf 7896125293534955274286) (lf 647185) (lf 647185)) (node (lf 68727329169461) (lf 11812429912) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488019) (lf 819749701120606252) (lf 891813887195267128) (lf 100615985488019)) (node (lf 35737953558569) (lf 8264952078723155656732) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 900825483825446976) (lf 778333) (lf 778333)) (node (lf 14093884496544902529086) (lf 1130538762238869612) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 352291) (lf 918844280247222307) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 7379517371482252951582) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 138005219033115) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 8707908112678497615880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 891794095985967124) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 138546786926608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047159881) (lf 6715398563727063498796) (lf 7047159881) (lf 7047159881)) (node (lf 139104127639757) (lf 1071941933532561430) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723245044590043142) (lf 819744752848519196) (lf 1071946878650351652) (lf 81605370723245044590043142)) (node (lf 101716973625493) (lf 116553870327824) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 819754093462863924) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 1130511270958104632) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972860937) (lf 810743601377476654) (lf 1062977062656868440) (lf 5972860937)) (node (lf 516139) (lf 8265042150715703230492) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 9372081002112122585152) (lf 1728715) (lf 1728715)) (node (lf 2072769) (lf 8781316786604770230280) (lf 2072769) (lf 2072769))) (node (node (lf 1026919682631049378) (lf 1144026463994478659) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223028284) (lf 8265060166213724373022) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 1130511267736879112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 738667310608580620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13422895236) (lf 3441021) (lf 828759098526203926) (lf 13422895236)) (node (lf 105015240155279) (lf 864786790262095888) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 8265042159511796252716) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 1130531060825522212) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 1144000075715338268) (lf 828753596807315494) (lf 12013723795)) (node (lf 65424767508519) (lf 6715326497336932417564) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 1008905279020580916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 138001863344196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 1008905283517022260) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 8265105201110486532124) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 9298167929425630068808) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 792724803009429512) (lf 3514795) (lf 3514795))) (node (node (lf 126456052375714) (lf 1135024764781297750) (lf 126456052375714) (lf 126456052375714)) (node (lf 1630403) (lf 900814488306286632) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1130485979237498892) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 891789697939456012) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1062946278613024782) (lf 1204363)) (node (lf 15772000427) (lf 1008892084880637968) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 900825483422728232) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1130534357884059662) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 100066497314832) (lf 8781397866791225835556) (lf 42333143932933)) (node (lf 12886352044) (lf 900819985864507408) (lf 12886352044) (lf 12886352044)) (node (lf 7449731143) (lf 8264961095818015064110) (lf 7449731143) (lf 7449731143)) (node (lf 7852679251) (lf 1071947981182058534) (lf 7852679251) (lf 7852679251))) (node (node (lf 810733704834072708) (lf 109955995164712) (lf 1107994371796418630) (lf 810733704834072708)) (node (lf 105015642742935) (lf 9297933718055750565916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 954863182198456374) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 138005084799064) (lf 2056435) (lf 2056435))) (node (node (lf 12953313437) (lf 105564055650368) (lf 12953313437) (lf 12953313437)) (node (lf 12684992669) (lf 8264916051025648255006) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 1144052852273938510) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 8707691939896383438856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 792724803814735892) (lf 4630814725)) (node (lf 130303739125925) (lf 1144001175226662928) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286983) (lf 1135019264605519912) (lf 5973286983) (lf 5973286983)) (node (lf 15906726059) (lf 1130537656821645332) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707908) (lf 117653516083216) (lf 8781478931584518651940) (lf 918828892453707908)) (node (lf 64325255864341) (lf 918844280247222288) (lf 64325255864341) (lf 64325255864341)) (node (lf 630801) (lf 1008901980485697582) (lf 630801) (lf 630801)) (node (lf 16443662549) (lf 129754184122395) (lf 16443662549) (lf 16443662549))) (node (node (lf 100066162565266) (lf 918828892922937388) (lf 1107986671322464312) (lf 100066162565266)) (node (lf 3825639465) (lf 819740899323330588) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 954868679756595264) (lf 1007711) (lf 1007711)) (node (lf 17114783983) (lf 1130538762775740532) (lf 17114783983) (lf 17114783983))) (node (node (lf 1400995) (lf 954873085252239432) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 698139315229851656) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 6051171644292049518604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 6125057705276382412822) (lf 2617368583)) (node (lf 25841409253391) (lf 819749693805658128) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 7527082324569524437036) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 1130494776941264932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11678113930) (lf 918823944650850332) (lf 9076843009546522525732) (lf 11678113930)) (node (lf 134702859460757) (lf 139646433083408) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 7822284277342989189172) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975031351) (lf 1044936279022436408) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261056277933637652) (lf 963865988708352046) (lf 9076897092324469669996) (lf 1261056277933637652)) (node (lf 1548467) (lf 7822338307344378200092) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 9298077857433082495048) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 6789077433839769534472) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 123156241842254) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 963857187447881758) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 137997836812296) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 9076536751577721241612) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3359103) (lf 1071953478404653078) (lf 1138699)) (node (lf 131403384971431) (lf 954858784151683088) (lf 131403384971431) (lf 131403384971431)) (node (lf 7315497029) (lf 8265060173910305767468) (lf 7315497029) (lf 7315497029)) (node (lf 69826438094895) (lf 1098968479434702884) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 819744752982736926) (lf 9002839861568947552294) (lf 1220629)) (node (lf 65424633258007) (lf 9297870667660967264284) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002017000365523092) (lf 8265096207105371308084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 1130533261996294212) (lf 2023669) (lf 2023669))) (node (node (lf 10537312397) (lf 1144013269854871604) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 9371954881531346681884) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1008918473160114252) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 8560036922513145774088) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241189) (lf 1135030264486920288) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412128261) (lf 1135001672419213352) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1130504670935449612) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 792714907807285262) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 7231862345302922264590) (lf 548869)) (node (lf 57728185999397) (lf 85764591550480) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 864790088797028392) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1130537656284774412) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3506559) (lf 8560117995003019984918) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 819754091852234768) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 1144008871808450604) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 96768164585510) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704491029) (lf 86866653634590) (lf 882806693846089784) (lf 5704491029)) (node (lf 93696104703966975552176150) (lf 900805692213231644) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 7379562420672666271798) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577798329) (lf 1062958374113345606) (lf 16577798329) (lf 16577798329))) (node (node (lf 8117414155484147122316) (lf 954863182198259747) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 819741997224230942) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 9298167931624653324364) (lf 6510338135) (lf 6510338135)) (node (lf 3326221) (lf 891809492369981448) (lf 3326221) (lf 3326221)))) (node (node (node (lf 873787397950750852) (lf 3359067) (lf 792716007721582612) (lf 873787397950750852)) (node (lf 1417261) (lf 783713199668314128) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 918844280247222312) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 138000521658388) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 109964249595920) (lf 96768029818916) (lf 112710479093899)) (node (lf 16308936883) (lf 1008906378532012048) (lf 16308936883) (lf 16308936883)) (node (lf 61029271330831) (lf 8265006131814288850990) (lf 61029271330831) (lf 61029271330831)) (node (lf 16577880275) (lf 101166882185272) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 116561319460904) (lf 1062977067220303976) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8264925057125391384604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 8265096208204882935862) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675216444) (lf 1130537662458789992) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15033680028) (lf 963875879145463872) (lf 15033680028) (lf 15033680028)) (node (lf 4362592303) (lf 8264925058224903012382) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 9298167937122211463254) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 8560172030501967134728) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 1062946279015677972) (lf 10000375941)) (node (lf 130304812916909) (lf 105557411561488) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 138546787237928) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 828747553654112278) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 138546787147792) (lf 8560172045895129923620) (lf 43432789811215)) (node (lf 101716973740197) (lf 1135017065582231568) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644405983100600336) (lf 8265105211006091182126) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16443547861) (lf 134152231018612) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675913) (lf 963864889196724268) (lf 891820484265033796) (lf 1543675913)) (node (lf 12953526455) (lf 864776895597117468) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 8265096213702441074752) (lf 1810635) (lf 1810635)) (node (lf 2089213) (lf 6789041405042750504968) (lf 2089213) (lf 2089213))) (node (node (lf 88255274378863047984037892) (lf 954875276826345507) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 7527172388865490616350) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1130494775062216712) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 792716007184711692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3342711) (lf 738672808166719510) (lf 1122313)) (node (lf 11142328850567594852390) (lf 954857684640038928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514207752328) (lf 819749695416352812) (lf 110514207752328) (lf 110514207752328)) (node (lf 1067481769849749676) (lf 882795697320525860) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1140973577) (lf 954852741669879836) (lf 891809494383247398) (lf 1140973577)) (node (lf 9002839869819446395028) (lf 1135024762163740688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 7822320306140008218676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1130534360702631992) (lf 17114783975) (lf 17114783975))) (node (node (lf 253979) (lf 864790095440904244) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 1008892084881047580) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1135017065582280776) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 792723703497785352) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952419553314) (lf 138551552344142) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581241) (lf 9298113863140357341214) (lf 1581241) (lf 1581241)) (node (lf 7852564549) (lf 1071941932593037320) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1044931879969292300) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 8781388847497343172622) (lf 548875)) (node (lf 10920940896786378440712) (lf 819740897712504848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377247941) (lf 1008905279020367912) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 96767426281486) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559947) (lf 85766403489808) (lf 792724804888477732) (lf 15944059559947)) (node (lf 8781505959783715618958) (lf 98961281417232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 9298122878036193493036) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 1130504672680280102) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516339626131) (lf 1134996726899245086) (lf 1062950678941237304) (lf 99516339626131)) (node (lf 105015777091751) (lf 1134992876326158364) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 9298023804341949300790) (lf 135804116164807) (lf 135804116164807)) (node (lf 1908921) (lf 1130538759688732742) (lf 1908921) (lf 1908921))) (node (node (lf 10551960982613777399830) (lf 1008906383028650038) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 1008893184392364062) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1135023662652096590) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 1071953477465128968) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 6789140490831622602772) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 900806791724777488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035945575462789314) (lf 1008916274136809512) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 1130512368053829652) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835717) (lf 5234778128) (lf 1098975077108449316) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 918839882200645648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 647241) (lf 8265042160611307880494) (lf 647241) (lf 647241)) (node (lf 2007157) (lf 138001864065092) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 138549404860456) (lf 1108015262517346412) (lf 5838921751)) (node (lf 1515577) (lf 810733700068573212) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 9371954895824997842998) (lf 5973385289) (lf 5973385289)) (node (lf 9335178535360133824700) (lf 1099008061853302892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15033958556) (lf 1135012667535679552) (lf 15033958556) (lf 15033958556)) (node (lf 4228309023) (lf 7084360459103108497438) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 16845766683) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 1044909887320686600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 8560117993903508357140) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 116553870016528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 1008923970718318632) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389500973) (lf 137998776336406) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 89620666974236) (lf 8781541981979301953572) (lf 81605370651179753903570950)) (node (lf 134702322573461) (lf 1008918473160097808) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 9371954891426951331886) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 135251742384246) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5972877321) (lf 1008913530458210348) (lf 9076861041537218084932) (lf 5972877321)) (node (lf 499763) (lf 9371810766343270563868) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 9298122889031309770816) (lf 1827019) (lf 1827019)) (node (lf 2089153) (lf 6789068426640514777096) (lf 2089153) (lf 2089153))) (node (node (lf 125906229502117) (lf 963882476215304259) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 9371846796239801221150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 828747552714588168) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 6789140486433576091660) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4899282953) (lf 3375485) (lf 792724803948953622) (lf 4899282953)) (node (lf 105015240155303) (lf 1144008871808172048) (lf 105015240155303) (lf 105015240155303)) (node (lf 127556839309448) (lf 8265006130714777223212) (lf 127556839309448) (lf 127556839309448)) (node (lf 1957999) (lf 90170356072484) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 1071953479478394918) (lf 10134659219)) (node (lf 65424767508531) (lf 1144052852273938448) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330671253) (lf 9371846808334429126708) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1130538758749208632) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 98961281417251) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 8265096193911231774748) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 8265105225299742343240) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 8560027915313891016712) (lf 3416479) (lf 3416479))) (node (node (lf 127005875364007) (lf 1144030864524427348) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 9298167906335885885470) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1107970729612066824) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 1107982274752593932) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 882802293517877262) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 85767141687312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 918834384642424872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1130531059349127182) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 10939072528) (lf 747687704002871332) (lf 24740957921293)) (node (lf 11879694508) (lf 1135006070465789968) (lf 11879694508) (lf 11879694508)) (node (lf 1062970472097464460) (lf 810743595673223214) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 202317522370664) (lf 1130531060959739942) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117108525670533) (lf 98966985670696) (lf 1044942877501489220) (lf 117108525670533)) (node (lf 135802102669463) (lf 7527046286976412385308) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9371846809433940754486) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 138004547862616) (lf 1040507) (lf 1040507))) (node (node (lf 14966579351) (lf 1144014369366499382) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 7527046288075924013086) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 1144031961552699470) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 7305739390291907379208) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 8560027921910960783380) (lf 4630618117)) (node (lf 97318390292621) (lf 963857187447488528) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964805) (lf 954875276826345512) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 1130533258775068692) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 116559171977232) (lf 828752497295687716) (lf 918828891447050372)) (node (lf 33538930286629) (lf 1008911876090232848) (lf 33538930286629) (lf 33538930286629)) (node (lf 630857) (lf 8265060175009817395246) (lf 630857) (lf 630857)) (node (lf 13724936101522781798484) (lf 16845766744) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118208171532435) (lf 864785697394393132) (lf 9076689898154307928120) (lf 118208171532435)) (node (lf 4362543159) (lf 9297969746852769595420) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 8265042170506912530496) (lf 761939) (lf 761939)) (node (lf 14093884496544902398014) (lf 1099009161364930670) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 8264961087021922041886) (lf 8523341855) (lf 8523341855)) (node (lf 942147) (lf 1130480481410842632) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 8781695088973470040072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1044916484390453268) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 139646432772112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973286921) (lf 783720898397323308) (lf 5973286921) (lf 5973286921)) (node (lf 139104127639725) (lf 1130534358420930582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 864780749122306076) (lf 1107975676206186532) (lf 96217938911371)) (node (lf 134702591025317) (lf 117653516173328) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 8264961099116549947444) (lf 16309182611) (lf 16309182611)) (node (lf 69826975260727) (lf 1130512370469748792) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5973155861) (lf 864786796906020910) (lf 1108015258624950360) (lf 5973155861)) (node (lf 417835) (lf 9298059818845317169180) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 918844280381472840) (lf 2056403) (lf 2056403)) (node (lf 16980385985) (lf 9002677715489687502856) (lf 16980385985) (lf 16980385985))) (node (node (lf 1026915284114751620) (lf 116553870327875) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223028280) (lf 9298077834343338311710) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 891797947497889800) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8560027917512914272268) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13422895236) (lf 3473789) (lf 891809493309505558) (lf 13422895236)) (node (lf 131404458762415) (lf 900815587817930768) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 9371846803936382615596) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 1062939682415673380) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 89620801191966) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 65424767508503) (lf 7379409283991684235292) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 1135006070466002996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 1044942876092203076) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478020865789331144716) (lf 1008913530995081268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 9298122869240100470812) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 9371954905720602493000) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 6789149491433807593480) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652258) (lf 1144031964036055126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 918828887084204072) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 738675560435449868) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 1062926485121859596) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1071953477867782158) (lf 1335435)) (node (lf 11745452171) (lf 1134992876326060048) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768226848834) (lf 918839882200645672) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 1130485979774369812) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 100060054863888) (lf 9002758795676143108132) (lf 42334217805837)) (node (lf 1466419) (lf 918834384642424848) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 9297978763947629002798) (lf 5302181903) (lf 5302181903)) (node (lf 7986896947) (lf 1130534359494672422) (lf 7986896947) (lf 7986896947))) (node (node (lf 954848892909928580) (lf 112155286634531) (lf 127555160834136) (lf 954848892909928580)) (node (lf 135802505322663) (lf 9371720694350722990108) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 963870381587415094) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056427) (lf 138005219033176) (lf 2056427) (lf 2056427))) (node (node (lf 15100797085) (lf 105558351306816) (lf 15100797085) (lf 15100797085)) (node (lf 16980091053) (lf 9297933719155262193694) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 9371909876321398472788) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 8781478916191355863048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 6789149498030877360148) (lf 9463472261)) (node (lf 103915728511141) (lf 94560953106448) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 1144026463994478632) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 1130538756333289492) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 123151745048592) (lf 9002839860469435924516) (lf 1171471)) (node (lf 64324987297813) (lf 109956397858832) (lf 64324987297813) (lf 64324987297813)) (node (lf 794697) (lf 1135002771931119662) (lf 794697) (lf 794697)) (node (lf 16443662517) (lf 129754184507500) (lf 16443662517) (lf 16443662517))) (node (node (lf 117658348609682) (lf 918841537910636588) (lf 8707908139066776682552) (lf 117658348609682)) (node (lf 4362543145) (lf 7822239228152575868956) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 963875879145553984) (lf 778267) (lf 778267)) (node (lf 17114783967) (lf 792710509358055432) (lf 17114783967) (lf 17114783967))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 7527136360068471586846) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 698140414741495816) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 792711609138135052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3342709) (lf 792723704437309462) (lf 4764852231)) (node (lf 61026049810471) (lf 864785690750451728) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 810742496161595436) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 96768030367780) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11678236815) (lf 918841536836894748) (lf 9076861023945032040484) (lf 11678236815)) (node (lf 134702322458773) (lf 1008922871206674448) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 8265006135112823734324) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 1130531062167699512) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056277933637640) (lf 1008901984982138926) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548459) (lf 7896125283639350624284) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 9371864833728054919240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 675614716802023432) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 123151745400899) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559217) (lf 1008893184392675358) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 1044920334828765192) (lf 7047258149) (lf 7047258149)) (node (lf 3277113) (lf 792724803277864972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1107982275423682582) (lf 1006739467)) (node (lf 131403384971407) (lf 963865983540641808) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167947789) (lf 954857684640317484) (lf 5167947789) (lf 5167947789)) (node (lf 140203773485231) (lf 1130537657895387172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946329107) (lf 864780749256523806) (lf 1044926379995103270) (lf 1946329107)) (node (lf 65424633159703) (lf 9371657643955939688476) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 9298113875234985246772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 1071964473856475204) (lf 16577896681) (lf 16577896681))) (node (node (lf 12684861589) (lf 864791194952532022) (lf 12684861589) (lf 12684861589)) (node (lf 4362575901) (lf 9372080982320913285148) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1135019264605536332) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 8707610875103090622472) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174537) (lf 1144037461594194016) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926090784102505085681668) (lf 1144008871808172072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 1130531059214909452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293509) (lf 6051207674188580175886) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p32494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18e434352d38f321e92968c22106f14b3e0d9861105fe07aa966c1b30c2607aa965c61b09d14b2612d80e0a58f05f402380bca58b0fb4307850308494b0e13980d8a5831a6c36f4237848a08dc1bc52bf825e109295ec7f910094aee41687bca573096c14d525f87d6179c26e84028a430fd422f925e8a3f147c2a68520a56f133428e46a18d4217e42ea52b589be100a8c1c3f323054ace1f181a48efb183c2848424865720b43be432986520d94195524b8362492a214c1b308514ac63dd878d90c61e32957c017027910a6303806103d50bae1fa842885cf0bac1ae82e698c70e041bd837d18c54ab601f8072a55706e402481d29fd7031c0648b829fcf03bc08e466d9fce1a4c7f546698cda16f433452a98aea126a953c7150ada026c920865304624a9643b87c990ae1f22951c6050c594a86275855ea53f0204059529d87820c8a94dc0ef027d4a6625a84c5097a35f28bec2690e2e45f20e3c1b1006a08a40e3529781de048a94ac11905c94a4e04080b683ef18940fb523b877648ea948c0dd0436020412b528f87e615cc2ba841aa51b22243f2c3590fea1f92945c3052513220c3eec8690fb94a1e04080b4a50b05cc0b680b4a507133c3564859900a21b442c52818102036a93fc1bd0436009a934c05924d149f617a81eaa4f7184c211c3ed084549e61f680650849216e428885aa4ef0a8c1bc5275809e047a939c1bb0c421752938d1810ef149be31081f2a4db06e42ea47af80e21ebc436877aa4d74604423526987da108c933c071100621ac3bc526588b210fc6ec5263893e2afa930c4b1098a2932775ceeb057238f240cc8691031497e02284188d4f175438e86a70abd21c61d383d08edf21c43b7925d906216a292dc3810e491c8e2b2872288030fac200441f87da107a92cc86b1005495e2a5855d092549560d881c68e4b1c5439252538e2a0e1c39246a38e3a1a8a928c3eb0bba112c200524f8d0e493610c83788d471a8c2af524b8572177c01c81c8a4931774227862c817b03bc08f40b98172005405e523fa47e16a2923c579080e124a922c167075e04ac0c7524382ce0ecc0658190a43f0e9c90f52418716194c394523f87aa48f641a88370fe148ee10c82930519049638c857b0d861cba090c50d0ee21e9a006c121002e0492002c00d000a48e623f80a08ec706e402185fb05ae07623b0c0130ec61d8291bc63f08f148d643e882e8f2721a43c9443187ea145c3118430a4670f243a252318bde104a276c5df038d13a60dd831303e909ee27484ed0abd03660dd861b03e5021e043827b01b116be36f85af0c5948be0c9813f245b007406d522b835a15dc0d2522985560de2913c579092d48963658710a4470a8c1925221809e048a90fc38107a948762798122a43703bc0a0521986fa45923a2c71b0e891f7e42887dea42f0fcc0dc8051004d4856266855e90bb484c31647698ed22172909d209109148462fe8051082d483e2c081aea41b20b43ff520b832604f400e80d8a41321b43d752078c3248028fcc0f106f11ed60c991f88edb1db43da408b82e6022a136c26f04da0de2412c8511049481604480da88570fd42155203a3ba11aa900c3f5085947fe30f8627051147f60dd91fca3e30fd48f851fd83ea186c313846aa3cb15c42b38c928f4747943d151fb8cde0a32391c7150e4547e606d801d027947de31c8682a3eb0f9c83a51f38e3607dc31086250e8947c6313842ca3df18940fa51ed837607da8f5c0f5027947a6077813ca3cf05d40d751e590fe20ba8f1c1170222009a8f0c57909ed477e31191dd87ea10c28edc3f50c4e10c28ecc1bb0c4e07da8ebc74d0e9e1d1c6a8478590c61e128eac57509251fe643687f8a3a7189c0fa481d90fe2072410c79910611f1e43987c6903f20dc41047718ee2207a8e8c7ff105a1eca8e7c3912359208e3fc886d104547363eb88690f35002e00580010bba10048e5c62d23931fe44368848a38f05bc0b980daa38b18e433251c38fae21a443a51c18c3a1a0a8dfc219051146f62e385cd0d0546ee2dd85bd0d0546e61ec8878a36f023432391aca36b0edc5da48558236104427f47738ee621528c9c389232546ce43e886e8e671c5c2ca86750e6546c6196836d052146be0de81bf06f146ae38b8595075619d48d583d2a35b086412a51658e2e45928d5c79f0e71459633a9164a35311d42af51a78e320e7c330872ea30b1c548c251a5802a036a8d1c7eb0f3321cc3cc51a1a30e0f428cfc2c3233b1fac3eac8730fa9466e1fb83f90abd4666264850ca32f03f435784f8a32b193c11851938ae2193c39451918546462a8c7c38106fe2d5a8c6c0c70b2e45ca8c5c219072e0de28c4c1650ae205e28c3d1750fd546162b88726a30717e420c518190d61eda345c79f07ad1a2634485c50d152ef65de917f818e45b241dc8890fe70f443bbc7770fe51d7e3af883b0b7145f639c917b910a1f4642b87d08f9b21fc3e6517981de009a8bbc4cd09f145d64398870a2db1c5c8b6517382ce0ea41ea819122e31fa48b7c87f0f4545b62cb81670cea0edc39c819122d7221c3d5c8370f5521f643f887ca2d3023412a5167872e09428b2c3ab0b2a1ce48b1c3d50f3f21f443f87e88eeb0dfc0b283d5012e1fc40bd83d98eea1e7a1ebc3d9069a0f5a8b0c4730921457e19b83a507ad) (ReplayFast.packedGroup 6 0x181c435538f82820624176938ea72317740f5538fa18e424c7e8805d0c0e4ccc072807f0f761e34067938d8942477430f90c8a6c303449b083fea71741948318fc5093e017c03f847f256b4ad40685031a062052c8625389822603ea960c5db0c59472e01b91caa0271c1c80982ff25814e1e2f38402a70b1e243ae812901994e0e1ad832c8027004c068538185460b8a9bfc2a501f5215642a90a080271e34009537d8af24dee27b855509254de601b91cb098e204c3fd53778bba21029bacfc50a0a3f529b9d0b721a6080484b50cf8942127c867518389e6460a9b8c5a503354dbe23a808a9cd739ac736855ea3630f048d847bda6661d9c3de536d893e017c95392bb23de186c0f9825b01aa1e2c3c687f9100e108c2d6860f21963f749b5c47f08014aee02f849f1f96424c950807f019e4ad63c5878d0ff2201c20085ad08454ac60728fcca54f017c98888070f1a033c03f8fcca5433f2c23f9092a4fb42cc23f8fcea48345bc0c751f3a4f64aec94151cb88fe49428cad0cd02ae40ca42bc85724f5464e019876090ff1854319874d237521ce8f7901290c7218c853486da2ea20a2435c47f006e17748e5925090d3127c24e900e90cb034495881e890c7140c8584857901a1efc0f44855a1520804847485184e649ba422c62705d5210e8cd92a08fff11443ff48418c0e49f241fc38b254d20de0dd91f2906b0e2c8ca45b380c216ca350c3f30d411df61f6877c89db06c4276482d8e2a4902415c57910a905e60b281788317059c0c5419182ce0642395c7150e5507160d881c4839706c40e541c9836207220bdc16502f505de0b2817687ff0fac1ff440587d610120c7c167031d06360b3818c83db06cc0f641e583660792212c3ed084907a60d981e883cf06cc0f347358e2e1cd239dc7170e751cde38b873690531c548c947278e2a1c9a210c3ed08411ca638a87288e731c5c39c47f5889e4ad23d0c7f50f411f9e41b88348f2b20dc3ca476b8fce1daa3c3c7e70f0d1dfe3f3877e8ecf20b43b3480b905a202a3e0c8570f811f5e43487d68ecb21cc3b2435990e60d623e1c87f0f851f6643f87d889972144265482790a22192238c86308e1204e43188128f0721b43c1475d90d61d722dcc8450b71205642185b8901f21042dc47e3907e16e22a0c82b0a811f0e41385408ecb20a42a044cb902a132a238c80f08e10d663f18358842f1f0c10b40138eca004a3aec75d00251d9e3b380128ed71dac00953698b9a1992988c61300ca127c21152cd80be4c42941c06525990c7e222831ea4df06ec93745e58e3a4a0a0e3c5e5038d49ee032927aa46f0fdc91b52438b2e490a925c207249548c61f9923081f705c407d46ad8e3a1ab2112c1bd044907ce0dd81f288f30fdc23c418782da061a0edc1b903b507660dc81d883ab06e40ea41d78372075a0f8c1bb03e110561f9841488370fcc20d46458e3e1912157c1bf055d13661fc84d883a706e40e9419b82de066a397c7190e5d46161c69184882f0fcc20b441387e6104a217c623085d48461f99210a34f15fc8d3536780be0194800536586da0d9c1925363899a14629b0c7890fed4cf6227933ca6bf1b0c3ad41eb8c0e06cc99d81eaa6bb0b3c1bc4259837609c40f9425384a60d7c12c535b8c4648029acc04508be01e29abc07f01a14ad601d92b4a6ab187c90053538c72198a974c073008a119295fc1950279200e2fa92e88f6f06cc30283ed2546211c43587b710064afc0f55191878246429a8c2b102454d3e02280728f7f1f9c3df52f784024bda9a6c3c703594d2e23a8496861b0c341bc534987ce06b29a3c073268b005406e534382824d0600b8072a67f1684919533d807649248e492b4a4fb080493e933ba4d618b28f7c1bb064247ba99cc46f240107de0dd831503ed4cde09480cea5b306ec96c4817906221cc40b52b587d6177495a5335a3460f3a996c3ed26594a86351855f01ee1362277c4ef254116be30185ae88070fac2015333836607aa97bc1b30c0e4bda998c0e300e1219e0dd832103ed16be42788670b5d4cbe0be811ca3a706ec8e9532d8a0a10928e9c31323a54b6631292d8a65718e439e86828a2718ec2af450f8a26143a217c3f50a2e10ba994c57909f14c9e1dc8326a64b0f340d253238bce138c35c5321831204fa3c4c86b0f114c7e0c9813ea63b011403a47e190fe1f841ac531b87c60a7298cc39705d14c5e058811ea62b0e641bc5313894a4c04988c60b094a108a987c5cd0d0d4c360208074885b0fd430c846108594c2e0dd91d2a5bf1b7c96f87be89ff1bc419444fb89f6151427f52f380ca4bca984c391049d4c1e378851e88330fcc20c5305808201ca981c4232603034497fc78d100d4bf62de8686a5f715542a78518a5f300fc03a45b38b6616b497bc2f303d54ba61f9804b25d14bd616982c906f14bce96292bb24fb06cc93e52f182fa0692977c27101b14bb62e485cb004d4aee95d880aa5d70fd42f6804b08ba4ba62478416891b1234243855e8a1f143c2af52e784b60372972c17d008e02d2971c6e10ba90c7e02c92c486370c6c18f8378a5c3117431952df8fce219a96ec3e3053520f6436883d0b7107d60dd81f48fff00c426e925f0d6e1da63b487fe90c321ac43052db8102037293ec61124f94b6618a81f4a5af0fac0188402a5ab)) (q (ReplayFast.packedGroup 6 0x11fc8018851201e21a4305900b09be0ffc3fb9259083e018c28188731ffd018e031932c81ab1a6c92f86df104e1ff2004c00500f610cc7e5846108c64ab400480e525624c140398fd31fa23f547ec8fc300524b3426f88050ff212f41ff4009800a3f2c956861b03e6096c03d846308c210cc075849f00be002406a84211faa01fc23f80372569108630d81f304b64ab424f80d500be218c9ba8fc50842201440387f90f1a0344001925f1fb605443868fce90c7017c24f807f006e03449c5878d0a0a201c21040d580be418c06a92ff08410026075805f093e00147e592ad0c3607cc12d807b08c610cc96591ef10c64b0c0048fd521ae01fc30793028013017c24f901320664a6c0c4800926da1e3401b8807258a3f72819d03300be127c03f803701a243343c684df100e4b1481d501380be3f44865807f26024b12431c0051f96186c8f792cb01d6017c24f92ad03e6096c03d8433260a218c86a90131fa940ce7e781571f85218e24f8ad70a06218c86390c0a0274b3403f930081d700147e5807b08c203ac80992c3214903ae231846121864ab47e980370c5203ac30d81f304b610cc819906500b6433426e870921a140ce23092cb206642d2831d0c50a0a418a866c07f08fe4d82864c5a90eca20c2856c6932159431e5268339067e0cf45508ab1151e0f7c84ec2a305c1425631281f2a0bb06bc0be82e6a0674c148ca40d5a0c63f4402d935681a708842ea400981aa00240695013a3b6433a7e5c07b1f964ba2808c31302854016279841aa00317143314fd990a24ab47ec4fcba3b60012075d0cd08c2434a002c0eb000a400a075c00501d6423a409c6cb09e903ae0028fcb1026001403d843301d6417c8538505093e2b5a7e5d2ad256121ae2d381ac81d74c4440281b300be127c1f692ad25624a9c7e6818900fe4a6c09f902d01d6464a409c07b000a1e06852846121521a4c40890ac898f0f0c0d641ed88fa4942002c07b086600142308463098e40048059009200e4d9c30981ed1ffe14142128809104e054480290130e1a40420f6c613255a01cc7de80170052010423f81411ff60bb426f83ff0fee460492c81ed24f6096c43486150d0e4b5414d82970c820f7c12b44c780f6001423184610866131c84a90970f0241740a8870f21211e0695680731f96005c01480e5027e062495d44c780f60014219805d0f02127c9888805100e1e0c3c6881310d640cc9bb80e5098d40ce03d8433262221ac231849f100e204c3c688050f061fe402e92ad00e600a4020925f206603947e18fdb09be0ffc0ab870d24f940ce92f84c70e123f6a435c07b08664c44403878d00ba118c43580e5255a3f42435c07b08c6431424f903310d6418a819d2ad00e63f4400b807f272604fa3c0d2ad00f60014230846321860fac866805d036610cc7e980e500fe00dc23f903320ca42741f1829d0536089c12d80a3270a1e0284ed06502a242d2819c47f006e01fc072805d00e6005c020813f2066062426f83ff0fee1fec3c48785019a028c12d8227052d41ae1e28378a06f0fa414d44c780fe00dc23f80cf0142131c0c481752063169c0d3500d87d20a72002c07b000a4ba27ebc5f5083521ae2828ad6800b01ec219845f000a400484c909d21264ab47e592a101ca01fc8e5803710d61fec2d3878501420fa48f3486ba1263f2c9509378800b00148068693201e204630f91dc8f77018497b4005836601ec22f805d1022001486990c507d61eec9568fd501ca01fc8e5803720621fdc8338789266e1d723ddc4a123ba187c86a400580f610cc3dd8005260a4ab402e81b310d641ac8349037271e3f5a835c05d20d603947e2814b1f8541ae86383e320d5431e3fa90e0a0d71fdc3c4829b053a096c06a8189034a48ac1ce8186800b4c14002503985b213d2002d2ad07d601740d9906b0942436c8ee861f20723f6401d87f501ca01fc002506ba55a01740d9906b0c0e431c07280731f860f8c00b87f502821fdc1769181257207b2863d2ad20620f8c0398fc3002e1fd409f87f703121e2495c80d4a0d74e647eb503187d601fc8e5803726421fda435c4a123ba187c81c814b20d51eee03d845f218e40c49c692ad1fa203949568fd100fe181c02e8073002e04fc0a0818905da033c3c687bb03da096c96e4811902201740d9807b08be10cc864937310d64e6c9568fd727324e74834539988fe00dc03f80e507d64e6499084db09be1e0481b80a1008205d405e539987d6039403f847f26424e629cdc07300820804817803b0fea1fec3c292ad07d23f3c93e829d01ca01fc11380a2a71f00ec03f847f273521ae86382012165204603d845f08664ab440890d3218a21ac7ea4811a55a01740d9881120624e3c8348fd7273b01fc01b847f27364c1481b539b87d603b426f875d27331fdc1ff538f8c0e492499e88490ff2472c9828fc2a0634c14818906290234ab402e81b3271e0fac9cc90db1fae039403f803708fe4c843fb881107fe14b426353218f121d7406780eb26414e6630385dd24924cf40f5884905da1fe490d90e0a71f4ab49a0938f027d4dde9568fd4a1c3472c7e150c980ba128486d91dd0c46187c87090c926ee42f29cbc3e7035d4e562ee862ca13b12848ee861f21394e4e0c480cea1b712848ee861f21b500163fb87fb0eba1e1407f800490d7) (ReplayFast.packedGroup 6 0x461c39453518aaa125a944c30525121cda882c387220a1c9a99bc7dd0f4d4c862fc8416a5c318848f652b590fa1ce291cc1fb21d5206e3d0881aa43b19d439c51c3849e464e2fb81d8a3070e342b886470e514576266851aa2b31abc172515781fa0b9a8a9c3b70e6e453e8b58190a28b19f439c512f820a05e2882d1c30585437e1b68250a1b71b7439b50d185421f82860c79102b5207e40f88868f231e643c850b5843a198a846c1270da60c9a831c5f103a9416e0ea85bb03e540ce2f792e0a04b00f486891d124bd3fe607980269f77184c0f4426181e20aba12cd0b504c209647dd912f04f2037c0c990329e6b181c02b849b26660a841d683590f9e09a220fc4e3270d098612c8fbb2572441482d826103f6418c02690de84c33cd412c8fbb204a0154130914f00624304038832b109a423420f939522b1107e12c8fbb204a015479a8261229e00c48608071083e1dec3fc8ff8a11b107c79a82591f76409402a8261229e00c486080710ef61fe495c91050c0e45647fcc2591f7600c4386915724be45722d9c6072491107e8a2841f1e6a09647dd902500aa09848a78031218201c43bd878320b605d40be8ff900fe48e220fcf3504b23eec812805504c2453c01890c100e21dec90487f920b616cc02690df0bd6100c20f81c88b673cd412c8fbb204a0154130914f00624304038877b24121fe482d85b3029a423407780bd10e6136c86f840305be179c8ae45b39e6a09647dd902500aa09848a78031218201c43bc91810ef61fe482d92b9220a00347f384db211a16cc20150c1a04a09640738fba9e6b09647dd82612182453a130d05b009e418c79a915684bb177c017860700aa1dec3bc9209230213b40e4849b26660a841c1825d04c21f843e28230a0c7416c95c910504b23eec0fd81ff0406437c8a290db22b13cd681282591f76039c8c991531e6a3fe482d804f04b23eec812805500e2053c0ac802f211a451483190dea2a74ae488282591f76409402a877906564604426915322b2181c22d918326664c8490e9144a2a71de492c92b9220a40948c993112662454a8c1c32b109a4ae488282591f76181c22d862c9e6b416c02792b9220a409412c8fbb1e6a45641018607266e460c8ae85db22ae116c95a5337a572441412c8fbb1e6a45643039025040610cc958877923020154999832b109a487499b9144a61f171c987521da572441430382591f76080c82d804f05e6423431680ef0bbe176c86f915d05be487299bd2b9220a09647dd90251e6a4564303820325620cac42693210c593cd681282591f76038c015905b009e4ae488291572662454c3098445093e49a40fd8f3521bd4cc622e9206a65b1fa41ea53218bae177c2ed90df22ba014495352a18bfa4a82981c32b00e14c0602690da90e717ac43946a58d4a0aba7e5c5fd00a23f2a97fc1f3232207d297bc04d0bf60b7c0ec52b9a57244ba973c51523b94b762fe8051083548de0429236a5771fac1e952b990a242d295ad15b256300ac02a9330a54f0b5c0ec52a180a210628adc32b109a18b285ad0b522b21a4c8ad4fdb808e05f49638fe709b60ac47ed8402a0c705f407782d50239416e831905aa53f1fe44249248a4fb0e4c0c35195809e460a8c9c2591f76115c8ab50e182fa4a7a86dc5f121af0b540ec50d18576434286ac5eb080143462f481c8a19f182c01580e9093a49a2866c4730c89432e1518326a16b09647dd870f2169431e0c99280a18b183402b80e704c601c4861d27103d143062289156a0c709648318fbaa16b45140ac9156a0cb18643195033a066423279ac2591f763cd479985f103b23f4488281ff228a09647dd82d520b6418e0aa9156a077189c0f95033829e455a809c5fb03b1403e01e84390392484c951500b85460f0419345438a861472804c5bb2401401e02180789fff0e5c8d64ffb8be2075a7eec03d0bd63f6415c8fdb90021db40e4425984b244ba7ecc4df08053f562f5925523a2100a7e8c61b0be23f2e0fa81f303b246440eb4fc58bfa076242ec36704a909667e8885d220a21448ad8259204a3f2c8a9805f259a129440288070ff21e349568ff900fe0394068825b01b245648e58fc49fa717f40eb4fcb90ba4414428915b23e21184349915890bb455c7e8930520b60964812885d22b23f3c8a7803b09be01ec2309153262220143fc840307fe175c2f5847f21be3fe402188638482075a42ec85d03fa218a42ecfd1260a416c43180390bbe217492584ed1f96451242ec60710b9074e02181d29fa310cc03d42599f8a01cc7e8910500f610cc12c80150052010c02090df20b617ac0fe915908c2455c8a984df08061fdc92c927b093a037413c915a9fa309c49a3486390d2437a12cd157260a416c12c915925de44147e7914f0076137c03980150086437c2f5807b08661184201886322a53f3e022846300ed3f2e1f282270539096612c9157260a416c99e8fc5a69e453a12cc6010c0e0964882486390c61fda7e1c01d02453ef62ef862c90e700f420181c909b64d42434c04300e5126e303820303d1125624a85470935218e309806523024b9c0f44421850649ba075c3c3064d00263028849108e1fe492c9251095a108a002c005001203ac8ed9008883f136c158800c81d70024002807b086601cc0148045007e01048038fbd1ff6))) (q (q (ReplayFast.packedGroup 6 0x3b1e0b6816f03493b0e22090ce9d0f052c6de4e7d8c3e4b5272ac5ed0c6538e60b8817307e601140134c7b957a284c04f8a6098e3281c525809f147d107e77f8c5d1dca107c9e68f3698bb39e477293011c712fde9658e5482031fe43b0810107fd06a60b6816f03512d760ac8ee4962f398c0ac8e6e939b17b41b785590c72175438687070d59271e0b6816f034d24ee1b0836f0c36418c9e881f50d8a013448dc34505c9076e02681da92070164933831e91b71854341488b8c3a4caa3fac04f1fcd1ef690987fe8d770164212414582e205b4026811e823718e493940919d6a024475386bb02363ae475a80911d4e37e41b9836108aa1fd40dc81bb049e397c74380350bbe081c30387bd123618b448a8849108e027c3fc814508023ac422f8eac8feb046c75c8eb501223a9c22a87f502e205cc01383f307ea119408d8eb91d6a0244753845500ea1fd6022804300823ab472f8e25040e3f723dec16d0372233c0fe8e5e8b5f0fcc1fa846a81233ad408d8eb902e205bc048813f027a0bb418983171d0e3b342d78b5d162e22b40f587ff00ae21246e587f90fe916be2ac85530a320fd476686070a0205c40b9816f08aa009c0dc8e5f0bbe07f40f585af00ba1efc70792c903cd024675a817102e639144e387bd07e6024401381bb1d0d1ef64e687b782e205b42a58559023e40e408e40919c8a018408d8eb90c0e3ad44e384551bf20dcc0b8836102e60fcc90b8027049e397c01a85df03fa02440a78dcb08be1edc758409180c206cc0b6816f1116236c49d8903012204a409587bc938f271c75a4b5d88b6113c6e580451d592c5e0fe82031cbe010c6e549c79c8a271c02089cd829638924e3ce45029e372a3fac04500823ab43fa8e248ccf171433348ad8bba177c75680511cbd1ffe301862c88330734127411b9bf2014c2ae81710a9605cc08d8419004e0fcc756849308fe3ad41f98ead0b9e17b42a585590cc61cb476384f509ba273235dc1591b95106675a86bb1b9610642168eb08833046c34c80530bda1064219863288331aec6e58df90372397c01a81bb1d0e0d841b9824f0236014c2f681450fee1ffc0fc8ea708323ab492f870d1d8d10662a5855908c61c3420c930d09f11ffe2ae816d0a962454467891b013e118c2498920828b06ec74380650c2606e472f817102de460492c8063258a10947228ecd0a02051418b82ed1d4e07e494146bb9bf206e472f81bb1d0e0d841b9824f02da07ec48a88cf012e225a34cc17102e64bb208dc11b1d5a2c5c6e58eb508a200a400c801b00a617b46fc925708fe22b44e386390baa198c34c87210d763b1c2f387fe938f3ad475683eb0bda152c1b785591d861c243818ec709ea1ab476685e709ba497c34d85d50c12271c3fb86350ebd22b658b811b0c322d74758846711592d761b9836902e605bc30a861b0512038258bc11b1d6a3ab40218e5f0bd60104712836106e6093c6fc816d0a96156426f84f724ae11fc58b8b5d012e2b3249fc1551c4922b66e584411bf203a49318e0e880b0bd46024053915a014c756811b808a372c027811a80a737e475f88ad00a608a472f8043009a372c08dce2502aa3ad2029c54b0aba0fec24c8df91d7e120c456836106e609540298043009a372c712811b02a63a9a08dc11b1c4a0b5c73e8c5c823738941fd854b0ab23b1c27e893e80a7152c2ae83fb093237e475f84830bc622b4014836106e6095472f8b171b96014c5fb840502360b6463d8ec709ba3ad25fbcdcb1cbe120c753820517ed1016241816f0bc605b400684db080a20043b681c703f63a1c9cd8e45029e3ad258bce5f02da2c5c01480411c4a04140b681cb0f6648349e98404962b298458a809918e14f5e8e38e18a7ab055478a53d3820e2c5a73ec16d020a2c5a49fc4e318f524f63848e7c91bf0c4c95743518b1a0d42456c36106e609542ae854b1d7e37e445684971cbe08a4240893c915b37e475f836106e609542ae817102da152c0b981b9242e009c24c8ead090624fc46f809711594f460b8817303ae06e42e08026a79f0ea41e9493d82e205cc49e893f004d456e8ad8070831b04b40c64fcb8c4e3f2a9e6c2d703a94f2e04f817aa7930fe41fa851aa78f17d42f984f4a78b168c378813b0a394f0e1d2830107a61f743f653c18e3e18fc2af53bf837a06ec14353bd8ace44ba9ddc11b0d9613ea9dcc137004d0b7e26684f683b70b7c0ed53b7843e0a32366c3f307ee1242360c6c10d9a17528bec213019245f29dac46f08ce18648ee517d876a19f48be53b38ace4eb441085a8a763061c8ca8494a75f02b40c347a38aaa153c28e4351832208ce3d185a8845f08cc1a8822ea75b0e2404b817aa757132429384e6a46f48dc2af50d986fa4e52147cf7121b2080c84d41db8bf6076a145c28f06ce0a2a9d4c6d306494e9e3cf8736a74b1f34132538b89aa03ea43ad38b10e94e8e33b93a1876e166439c539f8bee075a8acc0fd22b14e762b68728a7370c4c8f446a98d5209828fdc0bf23f54e662fb81d48fa71eac3e95395842608c29c9c6530ada1caa9c7c87d243920b62b6882ca71b1ad4882459d8b3a1d129c5c81909cd4e1e1d58736a43b165490e5385870e1ad43935379903e14329bbc597076e48729bac6770e714dce15182e4a6db17d420c5367a3421c9a9b0c3d126af) (ReplayFast.packedGroup 6 0x154c2ac860b1b7e47bc96181f51bde379c17686090f16140428c83f508ba04c46e9802901aa1c246f5478b9b72186c8ee8dd70a064b0c6f386091bae017c9628809104e1b7c384869b1bd5182e307861b0c1618d617681f48c17049c307861b0ec203446dc8ddb0aa61564305930b23da375c28d82730a0a379c2528d1e8c17049c1b4836f0c15183e3b08ddb0c6a36fc74387610c6a36fc6e28ddb0aa60da41b78559131a22c4383851d065a37bc30882ff0a0e183c3b087071bde376c014804f1ba61e2c4e146358ec2371431a88ab1162263602681da91571d846ed817102de1c1c9808def1b82184445582ed131a374c3c5803d027e14044e1c70d01aa37aa4c6c17102da013c1a2811c915705bc8f446358ec218d435b87fd8e1e22c235bc05103b518d63b08dbd1bb6374c31a870d02ae373a31ac78b0ec2376c6de84df00760fac6e281b30bda37ac2f3925f0fee1ff442d87af0e0e37bc308869b26461adc3af82bf0e4218d44c68dc08f5f1d841b0836f11620b9412190628f171d846ed8433086e10a46eb41e580a607943b089c30f5e1e2c45547af9b9e1ebc6ef49c38ec2076c02689c31b9e36f40ab8dda9387270c78881591db9270e1058e2902aa3b6249dc243127619a2458c8b11b8237140fc8dce849305b40b9824890cb3a740fd8e788f7f21943df8dde8ed31da4991498d84861992458c8b1040a07fc72d48b19d1a07ec73148ab9dba0824731478b84161e2a432c8651d2a07ec73948658406082472d47bf9b8a07f46e047af840e082c6e0478b9bbe081473947898c363952124c24901651df62fb824d03ad1d860b6816f255a02441f481a48c1f05c40b9898b131a009a305c703064d10a62f6906484bb05c40b985cf0ba2009a0f2c16d02de4aca0edc243273d058e2fd92a682030dcc1b0816d02e602d405c804904a10386148829680a7014c70081010096058c03b8163020238e421991c71c32076c783849f00be058c08084631e421814211880d0f7e038473b816f037622c44828e99018a07f40f441db8202014c700804b02c6117c34c920082c7378c909810107e6014c700804b03b604c474c8de303ca471c70c805501ce038473b802f1b62058c03890c504ba3cac790861f2065076e75f91c71c32378c07380e11cee00bc783849f0882076c770842924d207ec1048e991e42186c274877c8853182c309860f1e563a64799827303ed076e6f18f070882471c70c849f1d7e039c0708e77005e081493486050c16184c7908f2b25863a62098c17102e606ec013410181c2014c700837306c204c42a5855d0922014c700816d02e6040401f80b4820305b40b78de302024acc7704101a38e38640738efb02023c1c21a805f01c239dc2a5855d0922014c700816d02e608140a981db1c6a089c02380ba83cb03840f28e768203152c2ae84911df6471c70c80e11cee014c7008101250a089c01f8de301ce113402a81db03cb07ec10482051d323c843b08ee083b717ac01e87af24a904c612881018aba05b42a58173017202cc025849081c3014c700804902da05cc75f82410165034613880e0819b07ec0384053a7ae15742a5808d092e05c40b9807f01ca03346f180531d320344250849f1e563c1c1fa861f0202480477d8461006e11fc79091cb0ff61e140518227026222ac013413182da010c9338c708203011471c845f0b86105a068c0cd1bc603942ae854b011a125c0688efb08fe2b2a068c08d06e605c41b0816d02e638e490b88e11386095c04f894080a703346f180e50aba152c0468497037638e40298efb10a211fc79584a1159503360468091019a00ac02a80e500fe15742a5808d092e04c477081e51e56128406887f90f0610a43c48efb07d611fc22689c10802028405185e70202089c79781db1c691e260b88173242d1df678a814f1ca110a6046837306c205b412b8e77040a30d4585809f17f1079642880cc8263033401580e500fe04c4214827303ca40ec1f68f068853033401580e500fe3cac3498f210ec23c1c1f684288ec34b2c30d85530ab24b6428e91dc8853128402a8f0708824c4c966825b100e07dc3c692b9019e10a4728831303e110a62a98559024e1424094852313b21d820f2c0550aa615640b792130c4209cc274903b03ee39442918f072572127c3be8509101a2f744ec81290ed504c602a880501a23cac909862104e613a481d81f71ca23c1c3be92b881a320143c580550942034412d903b1e0e110496640cd9d3204c490992b124e201fc07280551d321e2479581e51ca200ac2ae854b011a125c1b4836f25621dec3bc832b0ff24964066884d26223c1c30f8865266610a43088f2104b21c1c1919033182e11fc77d48658aba152c046849705e6078c17f8ee104b21c1c79091cb1df621947de8e7690cb152c2ac80510bfa4b742d6d2a703b20b5427c41e59d3200ac02a81e524264ac43bd87790ff249649888f070b5a460499982ed10c916b62d686070c223c84799842f08ba4dac77d521388ae3c52432c17102de04f23c4c2630c1a128443241e59d3204c60ff921303f63b8473b930127aa38d2066c1b30f1246040f481e5019a16d4098875ca4cf07f473b52638b320642909ce9904063c82070c17302de0382867c571071a1ca281cd17107a53bce229845b1de53b3611687c90fdd)) (q (ReplayFast.packedGroup 6 0x61a799c71b07923cbc0d7839702da061c164918a9e5f4a6405881ae9e57101c2484f21818e165c0c84e958af23a5278cc21d0d0d3b76163837896c33b745b04f158b4a0f2c3a24b6187020a7419783d70fd645d40d78b610e163a0477b864f1e0f1ca477fc5691df712d46c64ef7896a320a779cc4d17f615a4327872896c33a1c63e8c3b0c9e399c03587291f1a2d842b08569255a0e646c18eed8232061a76ec345065e3b7414d820d035e0e5c2c080b1030e0b54129420d87ae1fbc3e087e90f9a0e5c7768c3b1a3632dc03583a503be083c10681c104a2084434982669ddb0f5c3f591751dd30e047434edd8e360f2494c8edd035d3b9634085d49dc319bc10882669dbb08641cb816d0162462c76cc2c704ad39163298e44909f087486647878c5a1e1c4274ed38752064275fc4071d3213d275cc0c722e53ad625a8cf49d6306bc756c39d01620952753c67f219920fe1c0882d107e21ec1aa877707a93a761e1837890c701244314e998aaa124274ac1af1d1b0e5c08c80b1030d3a1e326939c9d0304647374e798ae24eb273bc66f04cd17fe20485fe9ce703f4737c40709f5399e414857123724eb2731c33f07ad396e2ea8e4703de0c9272ac25304ae086414d4e5185c207041174e478dca1bbc2ea4e45813608c271cd315035d38d60e0829f05c538a60be82e081d70a8c0754e258b024ec2004c43500110c2621c8308920711144814e198bd6403a3b4c44f0ed1246e365891a9c1f0ed49ba4b178afa2c5a458c587116138262ed87fe8c6b17a431a4e018b2a45f20c6c593031937e62cc91529bef0e1489745b3840216ca6f7c03d1fa937ae01d8fd889970fc42654217836a085a238c3ef08e136f61c48dbc9b6316646d84c178762305a439c38d10e5379e01e90d49bc701947dd4dd78ad24e126e9c61f25cd373e1c593929b9717c40ec4dc5a342494a3d7c2cf0f5d1df62fc877c82630fd40984dc180a23f4a6dfc3b722de21f42cc8db1031e1b4c093851c9b7b15bc9e54db9822e061a48dc2a30232246a6d8c3b70e6d31c61c685710f3245d40bc9159230931762b48107071a05e260bc59121b52fde1be83ce96bb15ac9d648578ade215a58bc1190d9613e24e6c2a51159270e2c385670b510486090818e931b21f439c87350a7e0bec3f0493f866a0f5a49ec593025a063a49dc3b12369237e2d492350e6d22c62929198915b0a34040802691570e5c86f82e290e715c40bd4865809e13bc9b64857813205ea3fec6e725c51ede1e593708d771214245855e861318142ee92a30062212442387f924b2100c29386ba860f0c241a983068f5f03c4352449b80ae126a3c5c7f9241221ca3bec04f20091dee01e85eb08051da610093908ec30ed4134441f82e205cc20f46c18c3e1a0a31ac2bf0391183e24e927a86d3169c3ad40d5a67607a205dc0bb1b96183c029863508660244942848f00a603541b44635a5f20242307c03f0121152e032860e86d3397c756803d0c69092601e85eb24a903560b681730a9502ee048805306d202ec06a82491d6211044018ead0c6b0344029816d02e602d4059847b044e093472f85eb0c6902ee01580bb1bf118d620091d124a90da6124806708ce024402980d506d109261fa80d504920344029817102e6024401380bb25d63ab431a8eb50d82053c72246c19d6a3ab40dc8e5f0bd602443608ea71fba3f6c71246c19d6a1edc49f463588a23ad206ac091008e3894124815301a9183e30988568c17198c05786648abb04240838a0c8493014c04882490866200c77982490122014c21988031dee1144788424984923ae220fc1b90092009a1b4c48f25090926048855d0492012c1b48049008e034472f8ead115a38943058e0f00aa01c43bd87f92412107c201460b82de4a021b4c16f01ce4a04707424981221574305805302da05cc059824923a20da2305d2850121157604880bb00a5152e12680b2883f04240e4436988f6123c9288eac849303440298227049a13b472f40bb82da05cc0148031005e3ab472f848f049a02ea0f2c5dd0801038630f868681a3014c06880e10492079475c82091cbd09263b08dca81c303840f2c09103ab01243be40e18ec2372c72f820501ab1c3c75340d180a6079406880d50ec21ff206ac1d501aa19bc068824306e60da48e380e083ab03443b0870711621bfc0ed804d0f5d0356068876101aa1ff430a86390bda0d841b781b903b6090c026801b03aa19944e686c105c90356068860b0bda3a744328f191e7207ec0ff81db04861adc7728c5d0052075477f93cd0562114479b841f0d361da2068c0d110a23c6430580d51cf208140a78bf71dc903562f6861b0486075496181f5068a2d7478c40d181a2076c02486b724ae24ea068c60b01a247bc383860f040a2c5a068c66f0c6a1e2421980d10c161d842ae855306d2152c2ac87450f1639bc7048e8100aa035428c82491cd637dc28184a501c601fc6cb86772625035674086091cde10cc30d83f508ba47740988e670a0200a406a893c8f17154c31a861b0f1210cc305855902de0814017878b07ea11748ee81310a02147446f8eed1db23b4c30480d50e123ba23c5c1710aa615640b78519027e182c102870f0c1d0926124804b08cd18d630d86348c1f391c0a78ed88c171c3c307861b0f1210cc3b080d11bb6) (q (ReplayFast.packedGroup 6 0xdfc42b52e198a2077c66651458b2a451296cc3a91e412bee5ce8e6715f527361b2836d13994b566d892cda2d6063a846cdb1211a063a964c5450aaa1262961c1bf25094ae67438c3aa3f74e848fd9262a5631ca48dc8872a38f15848e352a78e3e08741bc5295872e073c36482e2a46b059c8b787cd246a1f827ecc5991fb149a64c68266a46f31647338b26a447193c109822ca3a302c48e852138fd60f52907c39706f20b840e6927ea3db073c36482e6a25f316473c8b2686070234913425f86ae097c1814f2b8766064278cc171054a462a77fc571071a38a40bc4efb822a4eba75ac1cd00e53ac60e082e09c5346e48c248ab8f921e7216fc40705bd08ee1cb823b1c5106160c280b1246d1d060878115004d1cfe8d183d48dcf15e479545afa2e20f52277c39925290896323872483570e5c1b682cb049d014e0298b611d6a1d6c0d585af0532484c3a0873f0dfa1c0c0d6871b02de13bc375883707023fac1ea87eb22ea3a1c78c920f0dce06bc1cc82e31b8226441bc85bd0bee06bc112912f014e1262373c71b02de466c37086e70dd20a9445582e71d62157c26c8119035d3ac637386e908e61ff42048ee09157370477045afa4261d0439f86fd0e060a6c90986eb072e0e047f583d50fd645d4743871b035a05bc8d783810dd63fac1ea87eb22ea1b9c8f68f190e8622ac75881cd039e08743fe80730b5d1d0e38d86470cbe196477d473d8b764bf219ac1dd244506ae3ad8eb516c2014c3a1873d0cde0e0419a829924d23fac1ea87ef0ee63bfc314869725c2193c62c8c6b03562fea77fc3811fd60f543f591751d4e1c420a2c2e505c605141bc43358e861cf4337838124d23fac1ea87eb0fde45d43b98e871dfe18a431786970c8e0cd278ccd1b196e06ac61d433585360cd478c8eb0866b0cd41064eff87023fac1ea87eb22ea3bfc388526f808e4c5a77fc6af0d963bfc3935269854649bc192525384220de219ac3371a3506ae0ef833521c5014e029875b1d6a2d840d592129df71ca43fe8561233524fe1b6835f06e6034a0d5c6eb0dce1c0c37e893f03560a7477d515986da0d7c171506581ae009a77dc3c922a60db41af82e505c601346e091dd00e611aa753c6af0d963a9a779c5690e513ae615386ac9d4f1c94393864f0ad23222029c75b1d6a2d8433f81ab0e7a014c429d26d0cc9014e3ad8eb516c21cf402986458c6249a2029c75b1d6a2d8439e92990cfe1a0433781ab07921c6c322805310a61c424c8c2e305ca01340eb4853853a18a41c08ef70c9e1a5c8878853035e45d4740833f1de5014e1c086af0d7e1e5432780530e4a13bc43d85d50eee264471cc3a507a91e564a5894f0ba9191639e83c905460c9413e81ab0e363bdc32780531c7117fe0ae87950fe1154e19b8c6a89df252c8d78e67073223b20d5d25303560e5c2ff84ef0cbe196432383810e363ae437392330aa6464483283d50fd645d439487250ad21abc77d44ef8cbe196449f84ee8bff17fc1c0864504323a9c38d83c924f63ae431786e72466154c8c8906507aa1fac8ba871120bb1abc3658727230a15a45b74eb99d720f2438d905d24661bf48ac4eb9921a3ae42cb89e0a2b30e5c1e4871b24ce1ff41b781b905c541762a985851d72499a322c2191d4e24fc1cb84ef87921c6c0b78f15235e1c0c37387fd07e63b820d5d2530c8a06ac2dd85f50bda24fc77041aba4a6191433185c50c7613bc0d5893f0e3605b48c892a70b0a48cc37e870320ba4562953d06507020f543f59175254e3a1c8b980c71af913be49f821907921c6c0b785a51e2a464437e87031dc2456427782e70486454a82ec397023215f40c3824d05cd191610c83970c8a073c12b86c920b924fe374933e8c8b494c0d7871b079208641cb838102da46448d7893f0c8a48cc78a85850b4241941ea87e90fd645bc8ba92a70322063c86a80c70266364a322c7030dce1ba432287fc927f0e044c889d3125a3a1c8c3893e8c8b19142aa8b1722b33b848ac841aa54f3a1c5ea4eb98702278475c890ca50b0a9401345ff839e18c436485fea4e3160493881aca4f708641cb816d0b0202c48c582570596061a938c67f0d020f2438d816f0b4a466c93352538cfe1a041e4871b0e7a494a936c5f30bda1c42929c39724a649c4384863124ce15641b786ad24da0b8a938c1a924ce49a63648710a4cf0e5c8c591af054e1752929c4b513c13afe2bc8ebea46b099417c818aa4273c540d651d18b02061a8e3c08d030d46d60ea82e8a2fb1abc17451599dc201148ee846ca2a707d4144512f88e611d411250df879606b286dc04b08dd034e8d780d306f1435669080c7176d41961d483a5176d40ce0248ffaa01f34840648c9c9fd70e9c7f54b618eb62d8475a5005a3460f5a7f5c3a519393f6e15383789fb303140c84fd59faa32f40638ba69fab03140648bde9fa740e49224fbda33649fa7ddcfeb18893ce6025841a96c32d8479bc4b51a813cce2d281ac9dc347742324b6196c2191c1c0832f07ae1fac8ba87250e521abc2b48ee10cd23bee77d8e81035d3b860d7864707020cbc1eb87eb22ea1ca42b087050e4a1abc2b48f33053602ec1cb87e90f9a0d1438d8f2f01623a040c381ad1a4e313466182c90b4a0f2c1d281df06f23b843a24f2f872e191c39485690ada15846c181191e5e) (ReplayFast.packedGroup 6 0x21a7a2c08d27c937ae8b793b08bd7077c4f9908f260a01ec039903d086600a402290e50bd6072c3d9920d1bd643a2663c38d0ae24ac24f9c1df1ee91ea643d872a85e708f41bc4087841a021c17981f1035a0a8c4d489ab03e618949ef832685e7083404382f31a1a06b41518323135226ac9ef42f3841a021c653903727fa308a043c2f301b2021a11dcf4501d23efa043c3971f0a40dc17981a702da4fec0f882a30f52300c907823b06f20e5c7768cc3010e300c035896105464b9c0f98625064e49fc09c8cc70a4e3f547a447a9834e0e5c9fd81f1054605b40f98625064e1ea49078379010e27ca3d4c127034e05b40ee8fbb171e0ecc0c587a90fa2037c708925304c927ce7ea8f4513e64052907cdcd1d56082c75d4f8585e603647c24f3f9e8a039479f4f8585e607c415193d5206e0bcc9fd810103e240ec0c9813503e61724151819d02de0e5c7c2920f039a0b8c03593e6a41f49fc9f083789f0b0a8c0b7839705623e2c6e693db1f0e483c1bc927f039a013c7b38f85040e38629f0cdcd01ce38424f9c20b20350bce17982a3064a0c8c4f9917b12c2257c151839702de4a9c9f149f385e60a8c1918325020227cc8bd51d79d563a2c0ff8dcca2f70a8c1cb86f10dfa4a6c17249f385460c8c1cb816f033a04ec95382a3064a1b4c1cb87430dfa0b8c4f981b927c50bce81b93ff05e645ea82ec571071a0e5c3cb886f231221cc82e872901fa0234172864706da0952179c2f327da0bcc8eb93e0a7db1d3c9f642f385e645ee6018c9d20df01ac807c3391f050bce179906f201e4052837d00f1e8a056480c42f383260bcc60d806b1f060bde7ad81511f110bce3a782f303be3dd4871906f04160bdc875870321e10bce629867705e541f61cb82e705ca073494242f38d1245ec88882f320f94ffe81b93faa01f403c0648c4527fb077c19c90e2a7f70e5c98292ad00e6073417093f986da093a9c9c3b527253a362be8e8ca7c70a8c9f153f786f2156c04553f588421eda8bdcc031836314c62283ad22f54fce9f68c9ca7c31d3c9f053f189b2157a9f7cc9d198e333c5d381338b260edc60b813325994fb65db8d2f24f70ecc93d53e19806306c5c78c53075a49ea4f9ca0113e623bc1da859127c14fae33c8d9aa1830e348609188a7d30b2c1bc51d780d6475a9f3cb0d071a1b2c82e8c4d10f20f6462e53939a8245ee9c9917b22894f961ec8872a7bf04d49ef81aea7c74a5472353e18e6e31c444053df82de0e5c973927f004e0de4052855b0326022a973c397039a045417051d783be0ce47bb474385461bac1924419841a3cda183c7dd060d04061068d5107ce10644fe89fb041a354497383b90e86475c080837716b904068c88f1902e602ec04880270c8e02bc08051d797de33341d991d6a7a31d3c6d652e788322fbc1068d5127a21d3c6d692e7247602fc8b68d98a5cf34b420c8bef075e08346a8874f1b5a19bc9d088870f564b9a9eec219050e46fc05f866f24e2498a9e8cd2d075e33348ebc74f24f636b220cc20d02de27f44fd84190e862d746288d51072e0ef4035816f05464a9c4fe89fb199a475c6d692951c8e0c9c192867703e6188476293d11f1d4f6e1518f831d564f4419193d5a12a0c9a9e8c2a302de04d49e84743841a4f5220cc20d1aa20ef462889fd13f634b49ea806b06721d0c10c8f831d563c6420c93d9851a0a1c9ebc62103e9106610c839720ca4ab420c53d587d235429e8d305241d4e467f28f8901c64062991c4330c594bfe6d68bef24f719dc7ec9271a2d64e82106c3cd041a48d2797c3c926451d0e97081f121c5083697f8743041a06bc3ad816d072e1c6c1e4918b0592474494c4743841a06bc0b6874310f61ddc79783d68e8708340d7816d0e863cbe9c893d123222d7438d89fe8e8706bc158805300f608341c083d70fda1e4c7438f2f00d637443ad81ad0e86130c6ad4743872e05b41e491af0b4a49ec3a1865f24e23c529cfc5911c1d4bfe398875aa573049c3db420d8562014c106833f098630ba106c29b035e05b4106834505463aac3ad81ad078a1bac2d28745064a188497f420d87ae1fb43c987eb22ea0ac4029807b05360e0438a81af1fd64e7c10682111e5e01ac6e481ad06b21d6c3878705106e3e2c7c98f7505f618ac6894f2f872e4ae461791d10b023a3403680fd189a14bc0b0420d85360f5c3f59175070206bc9ea8f2f04194f561cb91d101620b5412753d3878e462a9e8c33f125946662939198a72719f49c953cd8de24f2e09d83269ddb15f477653b18b3249129d7c56d09021ca29cfc07b1f064e76035806d185d4e4e064826a96bb0a8c94a91910e3a2d728bec0fd22f94e4619f833718354e163f5921ea5c34b84696537587021c9a9b8c6f90e894db690e8bde847705b411d8378a6d7215c9d68c7ca67f2c6c7008b6684bf097c39a4b5d854646441e0871f1cb51f2e04b81650f9608ac0e082e105ce0a7c36587e11b421e5c5ae47cb82ca1f143e587e107b20a7c5ae82e50d963682758ceb104554cee3409232a6471a0433f9266a62f023404d81870b02361a91ac4b51b31436686c837d0f8e484a29ed16f018a48d429e81908e7f1cfc42b531583820b8a989c3c90d020a243128f14a5fb023412b48378796169441b52ed8e5a0b9a975c36704ad4b9e7908d98a5c7))))) (q (q (q (ReplayFast.packedGroup 6 0x15a46a38053098635aa74ec87b0eee487c83e8c229c8b021c1588c6f00a6130c63a4ccd8f4e27463c9815c929b1d3c1154949999a023c15888ab033a329c02984c3195d22ae11587d38e9e06b2115c08f04561f460ce875a8f9f0f0c9e647cb93a2274c013453d8b221b7460b8527099204bc9bc44ef82da466c2c089d284cf1b2c27742658d9615f44a4422b811e0e64043875b0f961f3c3e9853d071608ac15183b9123609945f88da30c9e15a4394886f10ee45bc3e488ab24461abc98a426584560e2c10987d304ca2f9432786770ad2099c43787288457023c11593f28a7b1f4c97f422b84261f4c1cc838b04562fc429e864f0f8a21bc9ca8729011a15a47768da284570e2c38a82130c9e19dc0f1822b10de09a439487d10a6a221470747cf810e1f2c3ad808f073233345d38ccf0716193c3e782a30772246c71a8cc310de3bca3e7cba7010e1f2c666864f07161d6c04793ef1c8a1f3c3d286af129939165d38ccf27623272132c0c504c938d62cc83b722de21f48464e2985c217ec1724b7587860c92593c399011a05f47584afb9c02350239ac2a31d390cd617183790382084411641218b26149c09042678fa61c5443e87cd03c61cd413393f30da60cd24a6d1750e5215842b48cc3129304648bb472b8ada193439548ab871603141098191031614d4093864f0bd61cac0ee93a510dd1f3e6668ccf071616641db864f0e4a21bc8b7887d2762063c6d88c9d024e1b4c99347cb9f7631623cec2e30bee264234ece35045914360358c50811f06bc3aa808e86170fa47f44231915608c2047c08f035d097e2fb91c4811f023c59380870e9e2c6c5bd864f0716084c5be8afb076a19dc1de825f04d21f3c3e89175110a3914394425f8cee1c541c58213017e08ac43e81e3273e2d049c78b7484571f147be41e3876a1f34934410387560f52047c08f035d03fe1d6887d0fb2097c3f0408fa46e0e3c7148087011e0a8c17182e5038203f407f8c931eee0e2491c40ff87720e340d391890f2e1e7443e87c90e9e03fc04b8213045503fe64a83b50cee4e7c39a93cb1919023e91b838f1c52023c10992d51a5a0eb407f871727a103fe04b838902ca1f2c07e81770f2e1e743f087c9053e4c54115408f810e48dc1c78c9323ca1d3c64a808718d60eb41c68e29011e0b9c07e93df2311023e0438c6b075a0e3438a8949129a059471493dd053e0b2c9f0918910e641749b5810301fe023c644857927b62204441917506b21f743b88729230a08543259177191a164436e812f060a0c2c0ab81e303c214343b5869d0b714f8663583ad27bf1e5c43e93daa7bb0eb40438c7111024f6e90e8c82a473084c91c8176a7971b4c9e55237810e48da9eac6eb064d4f2614f82a30fc20eb46865237a46e3332714ce29035d4e4e8c383d4a67f461c8c24e298d8a38a2952c579092138a63a78e289efb039441a4e299efa38a45be8087267d391629a87389b9f0e2c6e792a51c894e3e2d1813b033538a67be938f0d5e38a46d68e011b314e3e0438c93192a0ed404386af230a21bc43e914519054cae1d683b51a5d14f68b7853d1fb234ba993c2a3264d4b9e1ec888695f73eec57d92d524f62df296ac213012e39e43ce87c910694b3643792b18c9e1c927ddcc9524f62e72132cfbb1fb207741324e299c5239e291cc8ab04553df635780871ef944be10390ea8f531e843d44afb95f62fba7becccd164e38a489747d387660ed45f842658fa609927bbcc93012e2dea7b2cf771eca081c7be517b8aae152427b4f4781d23d1a3c8c79102c141762b5917a9f7b3ef485492391f153ef682e82030412423a0cbc197026a3ef2929c56b06fe45ee0838178810f021c36290e5a34e4a6286fc36d059a094286ac0e31f0541f69fe8d0ca0df01ac4f942f3872e0b1c179505d9ece07f47ba500f820e4eaa2e4c5c90b9e1a0a7eac6210d093efe34491109f7716641db82a3064a17ac369812725a93e161c68856883319bc9d04087810e10641df90de9ec70e348c4441988321d6a6fcc4d30dc61afc75c441987ba021a106c6dd025e3d8a090c4c9024107de3828f1482030edc2cc92cd2741021e20c83e70202021c149820d0376069c9fd816d1f0a021c1068101034e4c2c10c82931bf205b49fd83970e9e07d42e286250c42186c91d80bf0f6a4a048d6866323a206ac8c585570aa2148c90781f69bf30e5c0e791ed02fa093a5dbcbb71a4243548b641f798a62e3c60d8c4f0dba37e2080c087052608349fd819d02de06ec080874f03ee3e165ae9191125a01ac6e641f783ee01ac8078f849e930ec49c741f79836314c1d881f6841b0f9c043820d05261d3c7dd93fb1e92314c8378d2e9e933d240358f8306722edc1db93dc9f770a8c192917b0bd53d265c78c1b075e4f72106c3e7010e08641498287032608342f5c2a30645083604381010526086414393fb032606640ce80d702de46fc3a7820d1f0a3d242f58c529f0b12d46904f49876207dc2f5c06b1f063dd417a8f92841b46f41cb861d0dfa1bec341932b279217449538251059641f20fbcc45161a4e3c82e4087810e0f9c0d6820d010e17ac1f38ca703ee07c41898f491aa64fd478a4f4983ba4e4a75ac34503e117ae1068f49206e021c6538f85044e0ac41a28d0d00d627cc75a85ea9f0b08346118f4987ce) (ReplayFast.packedGroup 6 0x31bc4d5864f04be411c88781572241097e16781bf073219a42f985810c5647144e6818680a7106404a850d073205b40478087056225240d6825f0d020b941718115021e06040be81b90fbe0bbc5f8875b0b4a014c8cd807520ca078a3efc94f0a7e3aac1bc821f004d1a06043808f073205b44a486af176e1dcc5f883790422373c3ad85a509de316434086c90d7e1f7a62cc6fd1e292fc63278ec08ee71abc365877284bf06b41cc816d18de26ac4d48d0d0c9e2fc462c82e505c60454087817d04be41947f480e52039316668689ab12922edc8878ec106f209f436486bf21da1f7c17a861d04b12fc64d489ab07322fc41728115021e41949db802697e331bc327839902da25245db910f0672308a5dbc5f30cc91a7604781990d3a2e761528371037e11ec31584ef20c9074608a81d105cd264641f84ee81ff0a940df894f20ca0454173804301fd24b641d87388fcb01ac10640ff8a7e03fc7c147df9292175406989a9131e0cdc755477398de14fc6358c89074a0e042b49366883302549a6808e812b143404a841884d71d041724145837a06ec1444095811e14341cc83bb02da02541518949033a021c3a7891b0ee60b9408a810f010e023c3ef82a305c606e44a4826b0c9e009c10f8295028a396c2fb8ec08fbf0a8c3cac5c113211dce15186c90d7e1bf43328325037607bc4f98795003624b4327807300d63e3204ac0950a1a10660ce8bef0e9e10646d646978ee61a5a3ded33706011ec69d083b70b32453a3a1d28105190d061048f8285e30b8471481d6812b023c1dd850d033a1d3c5ce838b012a193c1a0811905e221bc78343418c9e0e2c1cc808f05ce0704178838b0f8a21bc11791c70e510be693893b085e345bc1788d2f17e20bf46cd42f190fa2edc1d882f926d90bbe2fb8664812b14345ce838b011e0eec38a819d010e1b2437e87091d4e21dc43d87c90ee6193c04a82cf059a0bbc33791c50d2e443c12c90472156130c92582070bbe1ef2177c36d011e021c8f591530b8a1994890910f02a241ea04ac3bb079a0e640b682b10e8625243328ebd1d823fa48878259224e0de404a8211045a081c2ef81c90f621f7c1a082ef05e21f925cec74f033a09ae043826b17392bee36e873a93e70a8c36486bf1cb5252638f92d09157149c890450da46a143473384b516cd1f4626687618af2101c27a47458b8a199220cd17f1b310be643e84190e2e0ebc0b3916f10fa498c17c80bf0fc208441464135826a009a286c0871ded0bf61d78f2085f715e48bb42f9876216646d882fd031d0a5638e8fda84d732548bf8c82847715e490a422b8a1a2d849ce40ff80d62fea047c2fb0e8e023c1a280fe83c73cfc073823a81ff1f4499580870e8a023c197826b042603fc0358c2318a6306c1be88350e2e078a07fc745010e1f4417d822b011e0cbc1cd858304d6084c382829526562524046818701fa045407f8d0d1a5e20d433b87e90f9a03943b040ff84264cac4f9837d106a1fa43f6879302b603fc0f888aa81ff077c17f82f918a63b3c76580fe91573a2474288ab21e127ce61181f100e627ca4a4c2fb073608ac2c186c50e5e191c0438745011e0a543e890d91a1a308c4a481df03e23f7a4a4cc231d6a2522135c295265632546378c6b17f60f5c03581df0cee1fa43e6826b01ca07c47ef8949a55a27ca3e8c2fb0e8e333c0438c590e8a2524653474587ce023a17dc08f068a0bea34ec4ad1b0d18ae2c083991df50bee3a287d1106e021c115819d07320a5417d8c9318a24b840358f75260a4ab498b8fde85f7021c1158745033a023c14a87d1106e0cbc158871516c201ec315869d07023fac1e787e90fd61f1c57d8213273a3dd46e487e10e0a1c3c7c98f8b05f6488c0fe8c1a95f701ec6358bfb273a27ca34ec69d1a1918ae1978c59194e300c657838b1fd60f3c3f7877303ee19bc327862b0d2d1f4611587d10e89253698292ad030d22ae17e87e08e8b4d24047469da0de308a115d397011f08ac3a3808e8aa713542af453f8aa631ba047c94d0e8a22ac722808f05461f3c29f84b51b3514fe70083b51b2635049cf83358f3e20d2047c94d1c8a084c047822b0732160c362872f0c8e1d14043829926560cd46a98d2f06fa20d419b87e90fd63aa475287c70d3a1f8219ac213011e08ac1cc85830d8a1cbc32387450e3205b438b8e5115f60df441a87e90fd621f43e38335053e0d6429f8e0e9ca3084c115808f0732160c362872f0c8e0d9417181c11ca20df476688349ca31d1457d41e38cee078c3f44e45811e253411583990b061b143978745010e0a646378e4505461e72722cc950cee154c7df494d810e1d146538ccf18b225261be9165197922ae3a281ac906b0df41ea47458eaa08aa3a1c399011a05f4728422b811e021c1158949129a0a6441a8c931aa2084c1d3837d07aa1fa43f587cd115616941e58e450dd61d0c3a281dd1ced39163e3837d073220dc69683371d4a438c7548359053e0bec17c8b27222a41d47f186e924364c5a41ac22b11560f2c2d2871b011e0e640b6883505461bac3a183790e8a18843208686906b023c1158949129a22ac72280870532193c1c582130e2a0e6441b8eb11dda099c74e808d0e5220d429c87c50f8e4e149e44eb1845622ac41b8949129a391404382990c9e0e2c1588e9d0e52)) (q (ReplayFast.packedGroup 6 0x2aca98ac3990e824b0c98a536d8c8e02ea87fc3ab2655437e1cb90dea1ef14b451a48df8b16237a85cc2a506e20a9c9f8509987324b0c17282e303721d02848c581092141ae15293889f370ea41ea4f398aca159c2b18b709dbb17d479c4b1d86fe0df41c08b1c84671634119818e85a30b4476e4f6f8e360a8c8354f659ede42447cd81fd04123d92848cf6f041608047b24f9b9ed2080c8484f6f9ede3e6c0fc82051ec93e6e87b81fb1f353dbe85c909903fe3dba869d0d321fe07f41048f7aa1ff3db41019096a1a7434c7d781fb21fd43ae9b690e321d6082c7ba536da6da3e2c1008f82a6db080c0ff910ca6d7169c0d75349873205b4942d1af250a0de299bd18707ad448e1319122a6570e049c99374a64f43d489c81fd040642dc0218f98a62f0ecc1a85315830e009c2a280faa6270cfc19b8a44a5ff4b547c4815320894b8683c8f89028e411296ad10b1f0605548214b2786fa0e0453646bd8d7a2c9a968cdbd234620d2442c69711094aae6e093992556125295cc7ab27614ac670791b31d0d4a2e2668dbea24346cc394504f8d5e448281fc38122e540be81f904f03fa40ba938c1bf004604fc19652698be61b42931c83b182d47461ce91d0a47304ec983523786f645926dcc57d073a02ac6dc4afb87622bea7ecc3b51fb13e360828f8ca46b168c95b4ea987823aa2911d16f12794856150810aa3f70dec16151e5879a06b28e6c04d049d471e6eb8d8ca36f0e04394519b8dc6134c28c518989aa03ec1b8855e8d4f188c3535157875e0edc697514f84260e0c1ac512181fa0b0a887c33305853f0e00a8fc2a1e302ac0c342b58f8e0d6415a822ca1db1a8c36850d5867640146fb50d1873e0de2846c089244d41f607b855ea0f717dc331410b870a042c742506f803a0372823c6e9256d40762bc855f090e13f27f5c3ad21a131661bc81c1053e0e140828c591bed361e1c68d869fd3011c08e4fdf8d5613541574ea785260eec1c88ea69fb703f4160422b876e08aa496c3ab1259135e26b86ac9f8b0f1c2e585d10d0605127dfc5cb0ba21a0a05ac01d002e02d26e7d16f10fa373a7ddc6b50ad204248824afb8b222bea39fc37f0e7d3b3e8c4918501fa3b3a7c6c10916dd3e161c38e869efb3a148dc8dd69eef0cec99a8df6999f3ddc9f58cce96c30f9c888410b82162d827bbc6770cea32f2766c12f1d993cfe15483269d7b3af43f44f07a2de21f434093a1017e3c1a79bc6bb09e93c1e33782909df70f149b84ef78c321752772c3c3271d3b3e357917693a327443cd44cf89a2133c1574ecd87621b749458c169d63093c2fb8eb09d970aac35e85e49d7b45bc3404eb584124432758c04303b13aa68b7887d1c6a0db46e74ea78432354c44087a51b9d3a9604a8555248d1b1e36386bd011d3a7698290429d1315c46fb4e85870a15ac08581789cef15c4085938c9ca31e643f58e449b9313346e44e45874a0f4a6a9c38d0ae21e648ba8d529b9f0edc8fd4dc98da614726c3cf8523723a1a6a9c873236e1ca2653c3b1243931be0288fc498b31e6c3eb82c0973b0a842b881051bee2d868e682c2964f1b1c2ea47a98ae20e343d488728fbf0fe41f984f48f2b012402382e08a7f0eac90e41999fc6435480a408f8cfe3b92043c6210d05014e3ef8087011e2c9c0d6816d00a60e6c38c83c7235e14fc2c18187022a0a74087819900e6078a29fc39b0b061b14397829d035a0f1c5b0836d054e1d1c94c86550cb614fc3ca4b6182fa46d2593c7df035d273605e82f093230b9402682e28fbf1d540294795850e0a342e49272833306648cd90648ee716641db818e8d3b0e6c367857b0e5d1a061db92628cd312d42618d648bd70bc402182e08a1b468c5fb422b87a645c49d840538456014c043829c8833109c236426b843e029c9b7425f8d5e455a115c3e900a748d4029825f056208ac029870f04be0ac45b0807b1f123e2c22a84b51ac9097e1f3805281ff133404ac40723c1014e04780870a1a05b41cc809500a60a8c1e0894901fe27ec4fe81ad13e617aa07fc50d012a014c04783c105460e640b6808701fe06b42f586af04be1c6c2d28379042209ac4a78dcf09dd09ae0d682a30bd609ac20c45eb84d60a8c1e0839902da0b9408a810f02fa1e540139065043e4fda12fc25f04d60e0435785eb1402040c3f59175256117ae151841987320f040b6894913e509ae1e081bb277e064c2f5425f87320f040b682a31292253c4a5825f043e27cc135425f87820a8c1bc8eab067e2fea07fc50d012a014c0478087054626a44d58399078205b44a489f305ca0b8c08a810f004e087c1e0837918463fec039920e80a70254286808f010e10640298c931a5a35441d281ad066e2fdc3f487d901fe0a7c1b6875b1b321a7414387b703ba049c18040ff812a014c6a88d2d074a021c649833717ee1fac3e38eab06fa27f44fd84190a1a0e640b6808f06f2084410f8b271fc61d0498b405388320254286808f00a606fc1b68371054e0a940d6825f1e6e03fc33485a526261a0433f883f09de17540e8906527b11a062d2836d011e0a345ce92988cd302543ad453f83322e7207fc087011e097c79b838106da0a7c29f8c6b01fe0a1c0ee875b25724f0a12fc2a706e20db40df808f010e097c3b9875b0b4a4c4c62c867f0d9226442ea425f859e) (q (ReplayFast.packedGroup 6 0x90c33540438d2a3bf201dc6631df90026004941f0e3e1c6401d907b1df900ee004803b0d2a3be201dc5f100121c7c38e81b90d223c0430a85c90ba90026a0f94110e3e1c740dc8043001217c423e8929184d0026021800901fa507c2a48557007617ec27e86951e4e11f42718c368077010c2f180090076507c1f694110e3e1c7438c871b03721bfc23e8c3d1246247c61f84010c9217543fb86910c024604792875f24e6187474b8f290dae4a0a37fc6950087002407e941f083a504438f871d037245ec02185fb0dfe137c615892710151bfe38f87190cc63c5a021c00901fa45eca0f841d28221bfc70384e31856010c23246ff81fa0d8c2a4808d08fe061c61b8107161100262a485570dfe4bdc27a80089c0f3cc40ea8e069b6f17c438f87190cc524a64919426890700dc24143fd8e3e1c6483d40098dfe507c494847d08fe010c00442d585aa380a021c5f10086075416ac8631d81010e2f8871f0e32198c701400988fe11f4a08804305aa30ac1fe900721f237fc6db8059280221340049302a1f307547718de5029a4b1c72942d5883a11a4026807280874bdc20e94110e32435c16a85f71e6205ac02184689253507c4919411184e107438f871d037211942f894268dff507c20e94111252309c8bd86ff186e38c423384dd0ec638f2494c47d08fe38dc0ea8df28dff38c4715841d28220d8c38c8371037245ec37f85fb0be238a471e846502d51bfe20e871f0e3a15442ab86ff0a3238fc2818929185a202e9f685d48dff1bfc28291c11c3e184c8f78e228dff45ec20e871f0e3a15442ab91f30a3647bc71186ff21f238cc405884d0b651bfe38f871d0c2e175449386ff09ba38f28f9c929185a175430b8464a3831c7438d85010a0a387c8f78e2300ca470421191f310160bb442686fb0b66185c71951c18e3e1c6c24e91c11c751d762fd92f705ae45ec368416b986230ac35a8c088087010c16a9341024505a60b4816b0eb950be38f871b1fab09cc7ea50d7809a435aa16cee304163792a15c3e90eb550a638791d69587140c616806b1585509e31785d4a83f156c2a4849303aa1242a08d41f28225096a128dd908ae3c0aa12c441087a3772223cde11e0a11142235211a8424842a0acf05086a3be2a08c4332822401ca0a5411a822507421984591df24844a109423a83a3aeaa10c55b0a921adc8898496a82b50446ea94090c3e37a4a0e86931bc15046a0884530372508421990070e3a1c7c1fa85d50c3e37a4a0a8dcca84310cc8045411a83a50446f0941f8866401aa0ec1b90be23bda9e6c71f0e3a0fd49e640878e3e1c6c043541ba4e6502aa0cc71d0e36189419086faa82f11546ee52d78bba114c96b4ef78e3e1c741fa8ef6a5270124120929290830fd435343fb84f21a2212cd4090bfa0fcc38f855b06ee15442a481b90d4e187c1fd8f3b0d1e09621fdd4090c3e0feca0c8f2d1d3e176402b884108b6505aa0cc68f02b23c5a2e4c71b0b91120e2418400a8271c7c38c94128d831c6c36054179e063bd478d861f2811505638f87190d1e3794a09c24305dd50462288f129cb337c40a68e58888f3c4c2238ddca81f11542258ef48873503c21c84431de9503e781844f1de11a3638f871b0c3e1a32a06c3252415502e3498ec4a8131c7c38e81b907e617f42ea54078c0a181c74854058bf24f1aa01c6510c9e2b42a00c5dd08724a8a2f3c4dd0bce1ae29ffc2cb04c14ff6303862c93a3041c4e8905c9e5f1c6c7974d538722354a343c39723164a9c34353a788e6125a93cc6f10279033601780cca22709046e05033848240ca87cc61324f1378e12d8de2839700f40e550bfa226137488350b3a17e42cc26e90b6a17722048ba90cea1370eac2c893a727093e863cc8f62907720ec9c34f959f2a13747d04f9d8aaa151c27a4f71a1363dc47ce81f91efd426e85d820503fe426a85dd0bb03f643e29fdc57909e9211642286f1261537161bd864f1b894fde09583af04654fd62bb8186a78f15cc8bb4ed9872e0db476c4513a78e198c38f8512a5a73d8c969818ea7e70a847664ebd9d7a0f5a9f8c3810c9e4d5c41a53bf8d8a4efa9f7c3cd26d54fb63178464a7c3159c9dec4b1142d4a3638b8213251a383a43acdd70d6a21d28a2c3b511bd3a063658e8092370ed48a246358732246a01cc0390c69135e1c293bc855b0ab426b436186e602ec323836104a93cd61018f34915b0514456498d876226329ddc3990e824b0c17452b586fe4f827fcc6f10a31204e2c592b50b511f7e36587df2776204c7fc84fa984b3094609813317114fae7d2844b1f5d4f9e8ca82e0a247406489190e8a7cb0e2c39353e3871205ea9f0d33502f54f7e3cc8c5ca7bb17e420d5317818a4c5a9edc58b0b1a28f292ec58d24b920b68dc882ca7a30ea449e516998e221cc1b691689e57031479553cd8c4e175276ec48f1db94f2e2968a4ea79347bc28c539388763e949c98faea78715542a384f8a77f0e6c39752b5a56a20ba9dbc36506b60b8a9d2d23d07ad4e76079811ea72f06e49cb53998b061cba168cfbd05a23aec6e682031d15454e1b682a322a53bb61cc8eeca0d71344835473582de1cd29c7c37f02f510ee9c7914b087645429cbc1bd04a14e4e21c8fa8a71f111c2299146a71b10bc3885389a2163e2410290a6a70b0e0408153718a5a) (ReplayFast.packedGroup 6 0xfd4233801b00e517ee461805312ed12a61c6879922ea4ebc43943f98bf626fc2b88667106226ec2c484a90b5226dc1fc852d1379199e1c683f30f3245d443990cf011a4ebc3238495136d18368dc90ce8bf717ec4db85ad8aea16b2300c6af01fa3bfa2fdcd87114d16b61fb83f30d9a124c3238521811a331a1fcc3f707e60fe42bc84f5254a124c3578647011a1ea201fc03f21b50c3e892850920f10c36187830c89fb16ec33340b982fa4b9405c801d044e047c26d8dee80ab0154073845900e1138e8fe83c101b1100e1c5864f0aca1ca21fec2931aa50b5e93e81ac85ab13dc99084f884b300f4201413180a200240988fca8147189438840439dbe3c4c0ac8de080130964021800928120b54271862501460b5c35b83fc8147002416a80a3008631bca0887190e360dc427e85210bf6099c2d68c471892306458590bb182d16b612c800909c6502430e8623008616b435b940a8bf70024a0486ef09c516b6784849d1e5914866168c43080e30e42568a5089fb0024a0486ed09c70b5405182590c5200249128c6e883b0e348d090ce87fb3a2c1008eaa85af3a6c1008ee285ab0ff4051c259001217f41f9871f0e3a4b74a10941b01450b467858f3b0a063c6a051c00925ba508412c940b00124b74a108eb7001217f4a04861d25ba508412c862901460b5c71392f721ae1c42051c0090bfa028c29094090c3a4b74a10825918de0ac4a0882d505a10b5e00485fd0146148496e942104b250442708ec905ab1d8c7598eab1d1616b476842d19d92176c7598e8b1da2019434d92c510b21ae212cc0a30086002412c84631e461adc75d4259a00e028e021800905a20964051941d28461adc791425980120b4402182591e121adc759425984b2002416a82d684b30964168841d28463aca20ec25905a23acc16bc0092812187ca05425985a2010c00485fd03721adc7848de51dc650749e682591e450b46021800928121074168921122261adc6f28e0305ae3b8c2718f2d1d8650b40ff8f230c363a6a271c61508d90b5e00482d5a8420ff496e42d1883a0024a048c6f0bfa0fcc38f871d0a92155c168861b24e6138c23692a109fa483c16b82d489fb502c0218f231e4a07547618dfe89c71c7c00483f30e3a17f416892732812186ca058de085a33734271805900860024a048c6f28221c6c7608e8b03aa37ec01584fd1d76502c16880710ef246046f1868889fb185476294291d85138e02180e91d8207546fd40438086180400484e3281218a427e45e3893e127470e44e380860024a04921109c6118c30a86911bd1138e2718009242221a423645c98e321c6ca1545ad84024bca271c00928424b7463785fd07e61c7c2ad83770aa215240dc86a709c5010e00494090d2a010c27ec6911d761854762404380ce0024a04921128424b741fe869109fa11b430f804289fb18542e444e3a44a0ff600485fd00a215242ab85ac85ab435c27c42d180ce0dd41bb836b05a2483a021c6950d223c92004c04300ce0024a0e82d508de47c216ac2d5001250741fe86951d750ff616a8009283a010c033941f282206e41fe8ef91d2e00c42f1847d0366015c20087f710021dfc271807103fe3b7c27e8f270d1a3c94335860d0bf51a361fa871f0e3a1c6c30f91bb0ba919ae70b8e9706ea0dac792829104c6128465945fb9df2178c1f585fb1e4a18dc3af869b1e52188c99c45fb84f21a32271c009283a010ca0f80e701d2385c9498dfe87fb1a5416ac009283a0fd4021941f28221c7c38e81b909c60ff477e8f23006211fc70182d51e5a187c2ea85fb1e6219ac74d86070406015c76092931c36039c038832b109a4b02335c3fd05aa3cb44288ec085ab0ff4004941d05a9138e0218067001250742378009283a010ca0f9411184e19ac2718f23040647c474d466b8012507402181b91d763b0410185f7279a3a2a004d41f001219ac78484e31d6519ae0048ef10cd63c14021806708d2507ca08871f0e3611f461382031d663a447ea86c18d1e3c2a335c04300123bc4033941f28221c7c38e81b90be219ac784847d0d223c2c30a85d508ce26da335d41f1b6d010e004866b283a3acc3358009283a507c38f871b09c63c2434880428cd7002433588691bb119ae300866b0d260ff438f86c11e590ff6a0f83fc8cd71804a0f8f2309c63aea300c8690d2a37822e4cf1b02b23b9a27ec71d0e321d72051cf0928263aca021c8db1e1500ee94f925e80131c7c38d804311b6010c01d941f00123aec1fe8f230e360feca178e970bc6504438d8e1723764c4443188051bfe1fe424140098086028ca17941f07fa002434a8e9b040621a46f240a38086028c38f837506d61c6c34186890c420a1a051c4211d16002410188691b99010e021803b0012507c27e8f251d8a17c41fe8f2d08fa178ca0883630a921c644318e05006e120c3fd878510d237a407480a31c3a4bbc74f81ff1dce4c040c38e3b028e395c0c992b28147127c03f8d7f0c9e028a27ec043283e0ff434a8f2c808700eca0f80430d220ff416ac6931e45010e24e871f0e3a06e42f880430baa271423e847f0e3e1c6433182d4808717c424e94110e3e1c6433186911d82218c701847f0c5e355a01dd41f0e3e1c640218ef90be200ec0218ef90e3e1c6c34888db1e01010ea0f8eaf0086138e38f87190bee)))) (q (q (ReplayFast.packedGroup 6 0x1934798468580120dc41b182e31db63c7410289aa8cf7155c2a8851900120dc41b182e30cf608146048c2d05763cf42818f0c8cf7155c2a885191dde2b0c76b45e3801239940ac8e7089db1c7c38c85ed0cc5111e19b822a857f00247558e6105763b2215ec009057e399473f82bd1c410afe77582bb057e38aa1f2c5ed0cc908a60048e611bf608a476043058282005c03a42158e120b8a0d9c1a5019b1d640d3408780123a0c15c8e3e8087015402180551dbe01d40208e3302ae3c4a02ac3e500aa1c2c06a40558bc6021c38780cd088e0f94101868510be0cbc004871300aa4ff442488472412460424d83ad0e0a3a0c6da802f039213b4150914f0fb60c140a78f1e80ab0f94043870f019a111c2f1820310be015442493fc80ab19ec10a83e5010e1c3c066885f0c0e06cc9048055107919ee043844707ca178c101891c842b021c22383e50bc6080c342871b0dae30ca02ac0870e1e033422383e50bc6080c42f871b1866181c00487130c5a211c42691810656126c33d82151cf636cc01781c909da01541c18f3490bf1a4c74f42038012080c1048e5c8d0b178c1f284470e1e021c06680090d0a39ec74f85df00ae07aa342c69307c9178e03d83e50e1e021c06686931bd10f9638783e500f637821f2c70f1d76021c0668f25001239d474b81fb088e00bc86283e5065e1c6438d875b0e321c6c60e8c31186629249c28ebd01d21fac5c58799033e21cc58344478e1e111a1fdc07b05a103360668ebb07f6115475b43fb819a3aec0048e610bbe3a2c0fe86070cde1c2c3168ec91092482401c8e27261a21341958847230221249048ebb001239842ef8e8b03fa36bc38987191b9a00bc24d8c3100aa13b40e4821307163cd2066c71b0e161c1403d83fb0199152e017925481ab00242ef85db1cfd0336004871b01aa5094344825b019a178c6ec8dc31b76371c24f81fd0a950356004871f0e36187c342825b088e03342f18df11b8636ec6e386030bbe01740fe80d48bc7178c2ef802f0412217c9fe862d0c063a8a42fc847109a4604195849b00aa38322f1c0091cba39fc7418203093649ac70440cd801239d474b8f291c2e184402e8de103f6039c0664447888e3c4c22484571df24d3c6f04447a81e4d3c168c459282d021e043870f05a2502c75d42d18e1e111c1f291f10e0a26dc168885f0bc61a4c78549b784e240da42fcf25093a3c12168c5570aa2146438c871b1ad2359c69a8d6321360b443498f050a063c4a03bc07704e24d12223c44723e210e4a0a4447a3e24d3c93284468edb315c52c80c7172517a6004837506c6093c4018820819b430c06645e78bce19e433a8cca8bcf365c33b8cba83971a6c2f485e710be1db432781ca93570aec604497786761d2a4b0c4cd09e9012e0c384f709f2012c2fc8487082d253e90f91711fb11e5600d83c10546464478c817306c21e54013422f838608ba494c929189a14a462549298a5a149c6274927803617dc08d4481802e04fa23ec927090211f47f949279fee11fc8a64923923645ac921491f854638d2486c6d3116123be33b8812804b0dec012466b86fe19aa464c3b9119123962c58e0e91b70eec14991be91930d0c86548c3876e24f2448c3e907ce42a47c582052219215642a889103f244ba45ac3b52519229e3b7872890430dd44104891a1c607f488648598246061a41fd1212741208600482508b830edc40943f580120dd41b1829304a1006e1fa85c100351fce0a9902a8f970dec3c8c33b1c891d2e9e89171279d17ee2b293f68b9f169c3e945c18962131445a44ef8b4e47921fcd05d020e1e42119c529025a08ca1fbd23d07a50fce41084d6861704bc4e840b7a7a204b4666402586760f4a010d10510f60d4c3f9401b803600844fe83870bf50086010874b1355008600d837b0bf5006e46184ef129e173c2e08025003600841fb866513fa0fcc32787cb016e20fc04d830b13550fde3aa87471356216450043f387f223bc2c084ef0b82173c1fb83f30cca1242277c8c30bf60ac41fc88ef0b82006c1ce84ef0e9e1d5450089fd07d206741ee890d24f6258410c8dcf10de3a1c4e980b103b2093a277c5fb13560cec4d583f911de0f5c3f487eb10fa45d42778891140113be38d874713fa3a1c79984ee8e97230c1fc88ef0e9628044f0917f033a2432448c53f13c121668b289e087f30fe48f3482d8742061a3d4c38f0f51202e15183c527a90fe63aa83f890030e049b347fb870e46846eb47f7a34605e23d4c2a306860b923c2c3811c711b361da88128ccf049c369851e87eb1d4c1fa45ad8526473a1fac3f50b5a199c4dd84ab136d16b636685c10b9e19941f9857507ee124c05887850b5a232425a89e68f0b224425a88e4861f0c3c88d475f8b36146a1fcc3f913f90fd63af83f4887710ec222845b08a245223bcc5a10abd10de21b84431f4d0fd63c283f507e61de43fb8fa48ef30fd41f987788d9b15d4366478588ae0fd41f987fa87f30fe4219801b00f20fe41fa83f30f0a1ea43fdc449087a3e8a3d4c3f50f521fde21a8fa88f530fcc7d2478587f20fd41f984570ef3113422091468c1b18347b1475f88661d7a3b1c82d1b791d7e00d80748ebb06d40db83588dff031c34046a78d5e3bfa346d3df10610fe633383f889cb1e6c40c84e48cd70eac1e9466787e6) (ReplayFast.packedGroup 6 0x4735860500ea021c05c86250baa1a842eb82bd2546013c423925900c61094720805f10ce0c840778e0b20ca47a205cc0091cca1c448ca81571c41021e005805d0002155c2ad80090aa21524735807500aa010c01e80350c520d8c1b880870da6146467493e70e21021e00580010012015401e803503761c7c1b183711d06189435082e3181101d600485010a06141474194191c81000602a803d006a00241b18371000246541708c090036015400580350e3a1c7c0dd803d000217e42ea91950aae1544312851900ba01d404385031859021e76b82b91c5d01d60438eee8003006c0218055001600f40dd86290e3e1c7400085f501461752000c0550086177c005805d006a18a403a8ee31e123cc430292a305762124423920924b21c440e480630002394c2128501283101d6004837106c6015417180430bbe017401e8035017205ac15e86052546013c4248847241249640e3806300ea37f472481c581de4cba03ac2bb02b201d46f640b980120dc41b1805505c6010c2ef800b006a02e40e28c5b24122084424942f25461b0205cc0350e32193c676405d807a00d4021805500120d8c1b88e711db6177c103805d1e064a8c4249209249638c48ca82e30396302201ec0350016010c02a803d1dea47c40048e711db6081c2ef871d0e323c0c70c92a30562072c42487f9241209646f3824909b61b442f986511e2d00f601a800b0086015402e80b90bbe00f476a8ef1040e4a8c424920924960564716930d1ba900f601e8eab10a21a4c773403d8bbe081c81281e503ce0c2478681e9007a177c38e87190ff2482412c8de70492072426d82b10da217cc3288f0883cf177c38e85510e32155c6ec8ded1c324a8c15888490ff2482412c8de70492136c36885f30dfa379428c8df10ca6140c6b841e5840e40942ef81e71e1a07940f4c8490ffe1bf478741e59fba38bc0f281511c99079e1038fdd204a177c70c92a3056221243fc825909b64c3497c871d0e3238f46f986d1090617cc71b41e581de01043c540b98012398400488510d2639ea02ed1f1001500d61fd80428017010c00582d100860154004805d06c60dc405c80350086015438d805d18660dc41b586fd064a30541d886af01721c64618871f03ca30740f385e917ea2edc5f841e78e3230c41c0855b03ce21ec3bb8e3883cf46143958725160e309c323909083cb1c6c61987191862010c1b18759185e0794201872317ea191c41041e58b1621bc43e86930e7102e638c871b28560fa4021805500121c6c02e8c330e3230c41b18371183a02e460482e30d961abc61580d58ad243fa05cc04300aa1c6c02e8c3307561c6461883810b4e02e407e80d503ca30541508331220a3b6c74787fb07a2176c30387e90c5a21f44258c17104a14ca0f2c04300aa1c6c02e8c330e3230c41b58371064a1bc4369909b1859035638c805500860174004800b18620e0438d8c330ae22c1c19d8e651ba23a3c2ef805703d6067c1158b8a8173010c02a80090e360174619871918620d8c1b5837105c2302415e86af0dfa0c9460a83b10b921d6460e8331100237142b8856d17ea2c1c8e88c2680bb002402e85e31cc9017600482070402397201ac2e3057e3022005c04300aa00d406a80b9261a01740058e8f02ae388a005c0b9261a035402e85e30c0e002c98e81e480170dc41b580b9261a00241b182e10dfa0c9406a805d0bc6055c0f3931d0c0e1c742a487190aae38b427b844f0ed2002c3688d150be6193471b41e785ea1bf471f405da61a178c76d8e931c62492c3d6918100ba0bd437e8f1e80bb3a4c303836b06e24a0c99981e71e06017412d842f281a385205cc0d50bc61c7c38c80b91db63a4c72787bb0f721fe4904924b1c62465477a803d0492089c5db81ed1e2d02e605c8e8f02a2390a05cc0d50bc602e4724930d029638aa0f2ce2b267a3b5205cc15102ae387c02091951c9616cc227803d10921fe40f2847b0172472c6fa40d5801239743038e65040239c49868e21267a4c7473440358086015401a80d5261a0af206ac0091cca39c406a81511c8103560048e7f1ce20dc41b182e30c52156c2a885490aae4c3427c8e2109c2339c2218711085e39aa01ac055008618a4202860f261a0af406a8711085e00d475084e11c4503562a4855706e24c3427c82bd00120d8c171862919ce4e3421c40358086181c02a85e301aa00241b8836305c61c4c38c871b08724ff46778ced1092211c90491810392071401a838b0c9e00040f481eb272a084c33b898d0f89183e2f1862903961c442178f031c324c7477a440580aa010c202862926b61c42202c05506d60dc419180430bc60354314871d0aa21c6c2ab851b0e221bec30e840508734c7421c4405a80e18b4423918124b2183c31984050d263c6a319ced70f763932307ce93080a3a422f1c20703fa3a3a202c0631c86183c72b41cb9db60aec78e416b9e1a0aec76b404380f6010c02a800906c6152438c83710aae05ac6e88dc31bba1c0c3848df105c637b415d84050c361e243198de50bde13d46ea84dd039633fa202cdf10012370c6e8836b06e2371c19281f9080905ae02180550e061c242f1816b284a115c22693311de905ae004837106c60b8c2ad85490aae1a1433d9331085213d4248816b040a07ec8f88e8e82d71c64618816b184e)) (q (ReplayFast.packedGroup 6 0xf0c3a6897b0756426c369832d064a049c48b832f00d60f5c37992b50fda25b404687930e26057c295896a819b1d4c2e181bb0032008c2e981bf09b61b44091872b02d6069430580cd07861d3436381c90ad2042c469897312f6494c2c887970bbe21f419793a9270d042e00c86b5021622340398769119d07264bc81c911e223144fa83850a4e0fe4035892e8617149c18540cd8ea61cac0b581a50c1603343dd83810d6a234c4b29253059a39423ddc7530e5605ac0d2860b12f223c44c987b98ad60e9421d40cd8f7225e447880cd13251ee63dc8eff11a51ee63dc8eff11a91ee619d878b85423eea305c4db12ce235c4d6860b0ad61ad43cd881927562694363897f059a0a8473b46c7837606fc1e1813b0de20cb20b5c72b0032008c26d81230b86174c3a986d1033e05ac36389ad11421ad403989190ed301ac7ab46c78ed2243c46286c70e9a280a363c59907520cec1bd81bb037a009411586c70fd2264c4b1878987823c1a3b4c7690e9a24443b7c3ab06c11da61d4836186c2375a0b5c19f0032008c26d81230ea605aa395c0190046136c09187530e5604240cf816b92ce23ec4bc83a90ad24fc4995860f126619348e8816a82173a143cc87eb070a0cec0858353079d1cae083810911a5182e46b8e85134117de361917688770e147bb43fd8a32146c369812725110d8643d877700490b462d09046859b0ccc19b8966849b006401181bf03720b8c17086cb023d07a60b68719074246ba0f3c64f12f1073e3f48535248107264bc833b135905ae4b686b5139103361989214817712fc2588abe8147500c531864d14d901260248361071e0dbc05d816b05c1012639583bb04320e3c05181e722ce012406680a905a1033639583bb0432079c8b381cf01463c6402481c903d219bc0669191049a12c425c8d1917a20be46c0424d8776067416641e7819a169c05183bb0e56462c10c838f052a02ec78c824d05ce17cc08d81e7039202bc2f983bb0e5a198c2e2915283cf093417385f30e5a46bc78c86390c16198c0f580b1034d046e146811b050d033605180bb019a079c12692ec83cf0eec1c780cd01461cac8c8918b0432459c86f872f0092469c2c182cc819b028c1dd872b23223c6410c80cd22ce073c02481c903d21d640298aa715da079c56c8ca7033a221c95c8a38859b4a1c9ec41e780a62bac5538aed15b2287465383fd1101033605183bb04320e3c39580cd015202bc16840cd8176028c12682e70be60eec395918b0cc6171431c915281470e3c10c824f0e563ffc05181cd0bee0eec7e888db0c7218540f340a38e560eec1c78219049e46448c582cd019a028c0fa41ab80a62b12066c72b07760e3c10c824f23160b347ff88db11161c4205dc2190e560e3c1dd80bb03560d841bc40bb8e560eec10c838f02fa02ec8b382cb06f205bc066443788764e4c22484371f4502ee05d83bb0432011c3958f1903921d3c8dd434191221da410383408ed33d9c10590a081770eec39586470176462c1678219008e3c640e4863903ce187430a87108e570e3c1b883750012000417182e10ed22084127876f1dba1c24395476f871e0dc400486cb05c51da61c7837100120b84171871f06ea1c741dd8769007a0a3414386c900bd1da61b8838f00120b8c35782e10e3e1c643848bb704521da40ce81150e3601cc9078bf9147e2ffc8bf8b808ed303f438c8769260a483a3b4cbfd1dfe2c020a2c28d028a07aa3a0c85512291cae982846e8e4740e40c747138ae6101c8ea855509ed1bce2b7809925691b5e38a85690ec91b1e1d485af1e551b063cc92528d7b45c492146a18a5216a2342c587083d19ee26a81370a39194e00e83d08c671bdc379805c8c5b14a44e1460f87024d5c1ea46058b16158c3b78dd689cf205c27345e9875600922f1c219050e46b4493824e8bbf0dfc3fb866a8baf1e648ba8ece8bab03f47d045c989f21fd427a45b388ba1c422a4c3ab09c30dec2b88f76894b1e648ba8f63232e1c9a241d33520b904860968120849708f41258378817317141a282a30b8e16ec05c4443a00a4eb221cc105067640140bb442f8c72187c02e427b8d4609ec368441f8ac616a2202c3710e320d8c00482e10da10fee2cd9362810b18ec04284788037006c8bc43d180364262190c01b27750c2600d92c285eb006c98a42d180364a1215ec01b2691096600d87408493006c35e4135803604d2100c01b13e5023e00d808e83db006c36341eb803641920f4c01b1e5d079e00d926681a7006c06941e5803624fa0e5c01b16b9072600d88ac838f006c3fe416b8036107a08dc01b023502e600d8e5a810f006c723407780364ee203ac01b23c5018e00d927e80bf006c939405d80361752013c01b004d015690085c508f1010e2b2858b114d00f602390e0806b15a443a400b808a1052000c01b0002017401e8035001606ec021862900aa1c7c38e85510aae018c388862523de21142ea851b00ea17d403b805f1dce1a3c77140778e3646ea031c01b03761c7c38e85510aae17e437e93cd24e61464031807580123b5c1038e6c80c7002402f8e651dde3b9c10485031d5637446b18077094a384a02fc009040e082c73d80751cc2370c6b18077094a382a000c00b23e2006c02e803d006a002c0dd80430c520154004871f0ab61c742a885490aae) (q (ReplayFast.packedGroup 6 0x20c4316402386c205ac1b0850d004603340dc874d088608341d281c90d8e2652286c02306c21434385874d019a0d142e5450d8e0a14322e9c6af0e551436197836106fe03341a28993125e0e941e980cd0046166c1b087eb0fda1e643c9850d099a1b2c9e3851d01fa049c0ad806b1189172e2b8832f037a06e42e58995066a0e944a9860f256a0e5c32392fc8b970cbc1d587f50cd6120c1cb82d30fd64f1c8ba88291285143692989ec841b06e4221820c86d70e9c9f8425f872e097a13ccf1504f21eda19ad3371051098e0df81b92631008e3a680cd00460cbc126839704c614344fa89510b220cdc4c9836b0da60eac19a87368a1b098c0668023065e0d840dc84438ae243fc9c286af0fd617541734263819a008c197824d072e0d84501895304c621cc3d0887b105108362b893f1041a097e0df81b905c61804170420d872e254a011c0cd06c2172c0dd85d3037e083436986fb068a09341ad83230046097c5014263812e232a12fc571019a09341cb844312a5008e011813f019a09341cb83610372097c4fa859112a206e41b080cd04be0eac126839706b606ec00c81bd003e14340598fe117ee064c3f48fc110fa1cec33782630522258a286c0971189097e1d5837f0ae2097a106c0cd00460dac0a08361037600640dc850d072e1f944c989f5140624bc36e812f20da41cc0fd807304191f9606687f50fca27da3fac3ab0fed1f964ca8931025e1f94860806b11951f960df81b901fa041c17486cb13dd1436066802306d605041b087f5003201cc28687fb132624bc3f288c48ff70eac1bf857107a61fa443e8c17126a1dd444e450d940626544a988cb074a143473c47f786fe06fc0dc85710ed245f42ef47f5819a0dac1b089f51316251c2b883a50eea22ea12fc76904be177a1b5c1bb068a0dac19444438886232a1b0c88d0fea0d8447647f591e20e0447091650e9a23ca3edc01900e606ec0df81b90f7e3ef414e829b034a4f4c6f08dc30f8b07f46e34361896623821a9c36106a63eea3ddc58d24891e262b293748edb0e942414769a67e0f4a2c1c16f0b05120e1bf84828e8307a40d7470187321c02395c0fd278d1c060df81b902320ba2379c58b0e71182e4ff84b313d1174604b8176883f14b420f45c387324fd22c1c71b079646ba10acfe51fde141c7e341e78b0620b2048c3dd07ce085404887190ba2170c33281e70e02182c5f8892e83cf17442e187190cca1c243798719057e079c76046f3857e24ca10ac09106c606fc0dc86f306920852379c0910e021c6449786f30ba2170c3328bf08e0306ec0dc8ebb1cc207f474546f38692182a353c6910e71182e0dd81b90e8102461f081bd037e02441bc4535a1423e0c0fd90e28123006400f816d0166024227cc1bd037e0e449cb936d06f10ff61de8395235d0fee19d91aa86d706ec01181bf027e2dd40a0410b837606f400f8fbf01b60a441e0810b11f90b362b984cd22ee1c0428e42c391fe182c4d8422b87524872114c189034903363ac80cc821726548bf8984819b1d4c066810b0b3608a44b8896712f213341c0822b11f60ea43a6897b1b7e4cb2115c9670ea625e41c08573033e1b1c4698965059a0e942eb92ba8453042c06687530032008c353837b067608a40cf86c7023a1d34115857322ee1abc16188f314062e744ca42c38ae645dc357833b06f6166c1b588f11326041415082c30faa1fac335436b8756133419d837b0b96152446a83d305421fac8ba93750a6a15b41fe88dd012a4802115c9ed11ce15244f742298d4e0cec1bd80cd0ea608a44f68909116e06ec0de874d279e27bc3f4894f0456256c3c489888453042c2cd922b0d4e06941fd84cd02da0cec2e885cb037606e400f80db240208a427b84f9012a117422f870b08f23d942af892511ee225c0638e128453042c2cd922b0ea61a9c0d283fb0e9a3efc2e5920106760dec0e483d30fda1e4c266816d01fa05f40bf8229080e258437e87090a3a11bc093806702b508a600f80db0ba2170c0dd81bd0372198c23c82570abe0dac14882991c223a2c762822904c61db21fdc59b0046457493c83fa8d4f042c06689a1099a15cc3a989ad0032008c3a689b10de6067c08e88d709f2041435346f3914223fc305d17f13390fe604a817d248d042e3a981bb004606fc085819f027e1d341fc860b114223fc4d289b1026649ec4bf895707824a74382832c8c17008c09f81bb06f60cec0e483d30fd245bc43e860b121627dc9d08681045636c433780bf13161b4c4fa91b11176253c4ae460b83920dec19d83d30fd221f40dd897712224fcc2c8939f11fa4e1c47c86d3078249c21fcc023027e06ec0df889b12ce23ec4bc897312f60e043a5894f026625544b2832f253907261d483ab1221042e3a9810b11e226b40b5c37f0e9a280c8b289e2821706940dd81bd037e042c0b588d711d20cec3a688f3075616449f9802511aa426c3f483c30da621f41968739273e064c337829111a105ae08580230032047406681050ae237dc3cb87a110fa21ec0b589a10e9a15cc4d288a1034a05bc4d88c171dfe433c4bf86af0c8e4e7c6c38e67078613e49e18957133224dc2ab84971f8a09148d7416b8ae24352085c1a50046006408e80cd12e2226c469896712e6042c4b2816b0e9a25ea0b5c6dd2135042e2b881bb037e) (ReplayFast.packedGroup 6 0xfbc2a0877727091dee1f883ed025a142a397c5a322b91c06035833d02c11b3e0be91cd02451af635791750f111a9e03c819a8cab1a7436791b48c67368c6d68b7d1efa341218ac313062a1e8a2eac6c310be39bc2ea460f87de0fc43b245f386f6041499a81768bcb15e477f918501fa21e47a2937a8a77195401340358a5a375c01a88790a761f9c20f45cb85064b6a263c3e7009112ee2838503210506ae0d58cea885f055c7a643fd87fa3e640fd90b687fb07e40ff8f6c87bf425c10290f4877f01346e543218fd221f41d5858b0d4e172a17ac87d0a7d042e326810a8587420c844850321090a3e35685e50a8a155424b92dc84b317cc31d8026803300642174249803218ca05cc0190171080600c87948037006400d41ed80323bda0f5c0190fbd072e00c8320838f006417a41bf803209620ddc019049106e600c8840826b006409a40cd80320802047c019011d021e00c81ec80f300640f540778032072a03ac019038d019600c808680c3006403b405d803201d2013c01900b9008e00c8026803f0184967401980ca007c0dc81bb00460064039870f1f7901961ef801f004606ec00c81bf00f20c9403282c3077e01cc8eb4079804606ec00f81b910aa1c249db80cd00ca0f7426382c280cb008c0dd801f0372215438483df00321cbc88590a121c6445403c846308c242fc2199107051e1dec03292bd25890f7e01181bb003e06e438188548587007c19f833912fd0a3e00f8023037606e485290e703f24422131c14b02ae41d212fc14b02aa3d6a0dec59b23b902463748f14803f007c13180911232232c495889d112d02460dc802301220e440de82510c8e098c1fe892f04be0234663819d119d098e131801f803e225a131c92f11ee098c48c889707520e041ea87e922de3c844924263925e008c0de81b90122097c1c8808d04a2191c1318cc7119d098e011809104be068c058892b112e12ec490425f804606f40dc9309012108261478209220207ec7da4209841207f47bf424d8d7a487a115d24522e2457a106d0bd1f3e07ec87d41c98ae2183a0d4c3a527e1042e2b6860e8047234401185a7079a06b401183cd0b4e06a43ad81c9206e0f1c1e6871b021507269f7802387d2008c0d783e9004606a43ad871b206e0f24085c8910539008e1f481a9004626b410688bb121e05b414e81a900461d3450183e9135a2314066903700320934039806b067e0f7c1eb91910fd237ac4c9402383521d34066825f0046232c0e4900d04c615a408589ef0d961c02085c1a904c615a42b6838107aa1fa443e80231196033481b82c307821f6c115810b088e260a085ce8d021622da3edc381114e224a161c1bb037a22447838557162e2422126c24d1261097e1f4829d07d222843a689b1019a093412f819f05850f7e0dd8dc70fea07e40fe8dd10e1e378212fc8a111ae097c387806b0fb5093681b81a9049a225c497891911960e048b2810a849b0f8c1ef81a3049923461f488a1096a2672131c0230c1e098c995489182da0e748d742638d5e191c448817d04c60332126c24d0199232e0cf8022917708340cf89fa915b165c063903e914f14fc085c7310216111c482489d896624921acc2a106b1226e326856d0756183a448c1bd03720e7412b488d8b3637220d4c753111a0fa438c81a9035a0a6c1e391ae911b0f7c1cf829c8e5f06ec0dc8534863b4c2c9e4407f8afe1cba02dc31d06320de2009c05b00fe004a445c2a9271522162fe90d690eb13349e2485f87424e62427c017028121161c593370e51073e1d48835039e4fc20b5c16b09ad20f61bf923e905b049c0804821a09a051c7cc4201868a0802202c71d0809092e004824a90330dec4bb481782de4f4a405c33327e520060048fd08bef15ec2fb467b8b4619ea329c0170ca51ffe2b98960838b011c0e247fd868a202a0f2c36703c90216244808486c70d8c41047fb83764f323fbc659109d1fd60048dc28fcb002473a42d3801239820bfc2d302fe003215ac38305690dce1c68ece832f0dcc0cb418582da0612100c3c104011d061d390d886df0dbc85c436586ca454a179c00905e5072e1a281ca83cb0dd40f246c785561ab2347c3a1234e198405891d125ee3952305c7550359175627d880303cd160e2b284c514a90fde1fb85a889f31c64868444387920de21edc68f0c1d0efe27c809083d31a2c9d1418386620a848fd401f8ea61c6400f839f030646bc0d483e909f1060e1ee873b078e0f0c1d184c50ea6263c0c189ff00a625d44d4837b06620f3c3f4887d0e81060e00f839f0b061d4c0c183bf0fc9060e00f839f0b061cea00fc7530032007c2ea80b3030607a41ed84430b0606b2221c6c70ea6110c4a589dd12be38044ff44438032007c2ea80b303d20f6c3fb8019003e175405981e907461d4c305844311121ddc41a87fa88871d4c221474193ba246c4af46c78032007c2ea80b303d20f6c3a9934c87b70f6c04845d5898a1fd43638741079617523a0c6c70ea61d023fdc4b312811fde259899c8feb1cec363c75307fa1b1c1ed87e583d2069a39dc75303591cae1e0832c88730dfc21c46c7837a06e41ca824f01210ff60b7871907f917563a989a913fe014c4ba837b22ca27722e5c5650c1d143633b8100888714fc4ac88e513b90d8644293a0841b008c4fd416b8f32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b943928ae70c162b941f78ab50f9e0e343bd47cf8e9a2ba21f7c321146e182c1f74795a6be469a3c3c0f502811d961d5837d22c6246a190c76515ca1d3419047658312169c0d6874f06432ba41908a7f12462b5a373c38f054631c436b432195d20c8437383b715262ad41bd83d50eca1fa2373c7870c161b9a3c4c11101291e1e1908a9315d2286c1c2881b0f122b9450d8ae90f0e1d5c57347879d4e1f3a305c4b115ad0c86574878706422b94305875315cd182e2cc81a3156a4e141c084470fd22a941e082a30f2a38d2190cae90312169c190860b15cd0c863ef8ab506424e123efc77114d2100c437917522de1b5c9d88aa48f0f2ba450d878714d20e243c48ae50fbe2b9c3ab881b8ef62ad23efc7870f9f29a4414886f10fa4ddc56b4795868a0d24552822b15691e3e0c481a68f13062481847878ee22ad41bf877ba2ca2b5a3b8c293098d1d9643e853f15ad1c960cf8a1a8e270d6c71a46e783462b9236bc7a5110236c43b986d3024e23221f7c1a115c9092612483ee8d870dfc71c46c18d961f42307c6cb0f51179637686e3004d174e10f813486a70cec1a945b78b2224b22dac5a300c2066a2d8d19d0305139641a84e50fd1158626a88ba8a833e7424943f18c9e2112010c3810aca00843c443ef80c248d2003c00707de0fc446043ef898a001c1f7452189aa04dc087937e89f71c6426686c31e6e0492272c29d1d510fc625888b287df12d44ef43eda742128434043eb88e6009a166d1750f323d8c2e99184839f166c95b4007800e073c45284af1165073e00384c3096a26e20a3c56f087500460c49324800f001c0088895096a241a008c011033e223c25a88e28023051c00887530e9a2812008c011028e0dfc3a9916513c9051e16681cf028e00441f5838122ca275a1f5d3850d821faa0a3c2cd039e1d340088007122627c47be897d028e494c293879913f21fac3c283d7132e0cbc16fc2a30f9d073e0e782cd05be1d34114884085bf15cc00882290ae205941c084bd0a824e142c887eb0bae273a166c74d059a23d4008838122ca238a166c0110702001c0cf891322ca241a114c4070bca1abc75f8f9d0c8e148492341cf800e22540e788b9033e223c2b8816500221d3446683ab0a82164445e8891099a0cdc9e2889e839f001c44a819f111e00443a688cd0756120c19f88988023073c0d08011000e22520e7c8a300231d3400841478ae20fac1f8810709ca3172086c81b20b900463ac8753000e26bc4d98901133e00442ca810d095a266a086c57107e20fbc38a81650f861e5c23d838d0ae221cc0bc808d01fa041c45b4011833e2362007c1750349001e3a980070e9a281400787ab110e4e8433a89e4801f001c3a68a05076e279479088c6800f1d343ef87590e9a0044114814707520e0400385af1139001e2d581670e2a0b34307856d07de0fc436b91750752049c0968007114e1fa48b7800f1e42233445e928b1171003e43e89d70702223408689da800f04b4095812702ce1c54166860f0ada0ea41c08897067e05440a680070b5e0642003c17d0866003c00385b50b62073c16f845f08ba3d0c7d780e50f0e028216fc3eb260a3e92166c3a90702484a0e7c3ed1fea039445e9307113d051e44b88d913660edc38a816707e20fbc0a391750dae183c4d1856d0232266c4b48387021a269c49e87ab110e4ddc4cf410d880e1ffc357817d0e4a191c95440118e9a225c38a816707e20fbc00889b3076e04343b281478f4a267c37f88a2821b23642bb856d0ad2266c4d184fb05be21bc91189a680231d340088189028e04340d2414787521c540b383f107de1f0c3b287e90f4a229c0a3818e821b1d34008856d0ad204344e591d1128a073c0a388a711421fa2086c56d0aee0ea43a68011021a1eac0c7893d024e051c45387e910fa223416f88bd1e42276a0a3c3eb07da05440a6905520a6117c7a8410d87520e043f883d48023225c38a81670b6e004400383f10b6a0fbc07e8147059a22743d287a722de1eac8ba86d70c1e1dc43f488870ada13ec1c083a90f0a1c8c0128157021a1dec3c788610dbe4e1c47a89f112fa09944fc44fb91b2268c45b899b080e025405884fb0aaa24e435786e707160892166c147112e0f340d18795020219d44714147912e052c0a3814911260f9c0a581470292224c096812b024e03f438985611302269c16689a302120d144b442cd8b360b322b0c71502ce0fc41f78381279e1fa43f5887d0f861b5c2b0856d1142223416f809511d6134445dc0a7015a008a450d16f11751c4e0a4812d024e03f438a816707e20fbc45086d70c1e15b445b8381279e1fa48b7887d0e2622ee4f889d70dfe22e2389c713111b27544e7888d270d22de4d18713133522860a4812d024e03f444087eb114e26cc4d388a11b62166c08486d3256e268a453c381279d228646c85c312d1225e38a816707e20fbc2b8838d0f861d943cb87e910de1e947b1905d1bee1c9c92280fd0d5e225c44e812d02924f3c4d193c7134d22763b9818f075226ca44bc0fd112e1dcc4be87a9132d225e0a5814702920f9c449c3eb07da44d4899845f1f3122461c6876907a6107435787eb0c8e1e6475f8f6301fa4f1c32689ce90bf141c84d484193aa12f446647df8b2e16644f547db8c9a433a3cac8d90ea223d22a0c71507e2) (ReplayFast.packedGroup 6 0x3c5409e49099212147a352c6d10d4a493498748a582da0d2c30f8df900322292471c6e90cf63c541e5871b11b618c423088a70b9a37e433183bf1ca9236e237804100c6048c97a8379059e1c4245ec13b014a19ec1ce816d0a324bec2a281870326228408a919b11aa0abc47142958dd219ec78a83cb0b420e742a1851d0a3e1edc269861f0f82061c14a9305114e013c35388da914f11bc31888d30032023c10e88a6852b0e742a181870a3a134c28f829511ce22f2484d3551e29241e09c80228e33131438c890189722402482c2af0b8e07d2480c4b1159523fe26288fd89622ac247dc4ab15610b7e1a282de91f3009454348f78a5a2b8a47ac52d15c123ce0128a9691e3162456e45438a8a150a476c0a5035923ae56d8a8f006a2b52474cab3157200d454448e78cbe196401348b7916e008a471d2a711a523762b2856315c11c662d388e30e3108fe8c9823e852b4744087862b073a05b446e80630529238e1b488e18d8a469a46ec62b23a202c42c0839d02da06fc031847511ae095c32f8659004e109c00088658926219424b48db88364b742fa929091b31bf438282e491af00249f448a180c2018c04540a5814a2282463c4c1118d21662a284d510b12356910804108d5234e3178631004d1a9e1e386a691a30cdc19d8cd8806b042401a48cf910a095a466cc6f202613d2465c7030a3d231e2598d6880ab01542af47198e320da2397d2350e5e188c46048c5a7821fda460c4cd0376179420793fa916f018c9b74719a3a202c40d68719116e230245ec5a3117923068d386610b461bf445ec67b0a3a488496448b7a3a206b438c8661016204dc91084948e331c648e885810b4605b4266855f116711d402e48a18156018244fc4d30a39226e9a28122912b134c35647c1814a1f020efc1df0601220e12782530bda42d242dca9f151a1e2e199878a904f004c3aa865c8e5707bc395481ba00a494a40ac40708cd1f7e1d091a701621984712465d80261d4c32e47c18156008a32ec81b0cb91e2626887888dbf1edc13581348cbb353419080531a020dec36f8da922ca364a32bc65d0cae009a183c3071105182e2df936889331a6c3b3881485fb08641e3816f072e0a548f6808f0c150bd63cc9168847f31bc24c4235846a08fc1bc401380260c8417a8beb0dbe1f0217ac013056a22846a78d9505ea459417e42f586fe0bd23e0c7df1b551b7e3a682b485fb1d346d542f5833e2dda126c3a90215004e009889706420ad4126874d05ea0c8444a88350fd222f48b787eb0f3239e444f889b22ea21f445993770c9e1f04338867305fa16641158db113b2496c31a869b19e61b7c359882685eb32449c287e922de0bd2126c2b5002609323e0c3810c9e22dc37fc569236d0bd637f8b9a841f31a42238b9a80270c8415a889700260bd43a6820f079a1f0442d81a4917b45bc43e889b0e724e842ca8bdc91372fb47908d9690b705bc107838110b615c486a889b075601dc681489b8ae243541c083d50fd61e649298381116e08a4000919119e64594681485b96f245945b247c1912e0ad400982f50e9a216c1c0832107aa1fac3cc87e910fa083c3e09253113522e62ca892c9137216c1c083d50fd645d48678647230a1abc3cc8f6301fa15c49c7808d0aea22dc9e1849690b70eac1d28d2a8fdf178435cc6b910b6203a3e0cb790a7e2d921edc71d2451083e0cf889507020f543f787c10fd221f48b788b90782474410c88b31e42226c6cb8c431e0e4e8403581dd04e209ac02e833f041e362c2b483da9173067c44a838107aa1fa417ec87d22de0bf4459cbed0a7e2f7244fcaf91e422d920ecc3c90e3608648e880b1073a05b444782570b7e0a5402681d8911f05b41ce80b123a20de49ff825685eb225c17a82b50e9a223c190489ba2de3c8417e8d970782373a447c88f112b0eac1d48bec904f209c407488f87020f543f487eb22de45d47438d7b1e422f4a17ac2b5033e225c3a68321111e227c1d593850e7e1fa417a8d7a911f2d7c44d8b78849b0c840cf84b5111d004e44a889707020ad41908013049a32ec8c68ba4849b004c190874d049a365c4a78bdc849b0e04126916517d9004e1c08013197645943a68cca8027067c009874d0702487c3f5879924a622cc11488b79b1645946cf48b38642130c25a8d62914f0a6c12a48a59db21a1a009c38116ca45943a68b78800f001c0094169800e05a23b5c0070ed51f8e00387e2902b001c40a45b9800e16e2407c007101d1d9e00387669147086c09a4895912e0ad41908381112a361c6bd91650e9a227a44ac32111460e043a688950fd645d47438cb51b0a253c5e948a38642067c25e8b5e912f228444b46ff99221bfc64048a18eb20ad217ec2fd27621bfc68f42fd9a560bf46cb489f9b0e361244ec105020e33ea44cc3c703350ebe1d7812b020e4b4a44bc321096a34fa29cc4650c463b8215ac81b064212d46c9421387020e9c1e787eb0e2a4fc432782131b8a14e415a4895a43e4e146654893855201e2448c62b07320d149b98653037e01e4135488f96ca399c640488d866e3f4a430c2a9117521161518c708dcf0d0c3734841816216b240dc4c506411f7e8bf8d948f9f1b4c3bdd29b11911c96414918717ed182e03a8f148643182c572875306410fbe1d591631c1d0c861908a370c16)) (q (ReplayFast.packedGroup 6 0x174e2e9873481d7228c07549338e32048a489c6751561077e19c81de86af04bc499422f8dba4de2116c383067a070c117822d011a0d5c4894939876e08ca36cc6d90d710dde1d98232840301dc1bb820083a30cfc19d8c0a81731bc41e0816d07320d1405c82a31bf224444a480270272033471481d1126f008c171821f05b524d633a8100911b0ea4446493380d60ce40af4931838608b204fc651013d24be1d2810a92570df41bd8a5a924f169c492c755035d027e1be92d106aa027a490c3ab1069247620f8a3492330f0493b4917a60a17aa48ac7631475244e7ed81e692230d14805490f866e2eb2100c345040124062588c6691af0d0c024468d85fa008a118cbf317d22ec43c58bba813f36f404f823084f709ec388464398e22bfa23cc64308f1146e28d85188c87190c1bc42f58d1a0bd23b4c171231117ce19d85f28cab0e6c32a434187ce0d02331c3850cc50b6e16d88d68d0b14943424319863247aa343c37b0d0d15761d4855c8bf3006441340498526012205cc3c1017109ee2fc827a8baf0e342eb472386fe1da21a0c3e906810dd61d48722832f0dd40cb4145878e0512100c397040100ee227803a91d70e9c1d58a8491c715941c083f691ab041496948a7884e4c1a441c4b1192d1d0e07680068da304a400340bb872e02ea2f1c69b0d7115460838cdc89eb0df443844c794f619dc56e42839bf21b2401342558e0a147a125c7050a39016e2d08efb0df20a0a00cc01900b60a4c2638551099a006402d83bb052608641c885a704964f144e383db0da2178a125c55100321d3c02d85a709ea23b42bc83bb052608641c883e7138e069c6dc91d101623ab412a824f237a4ffc12544f58b4605bc2a884cd0032016c4768579118a238c27a88a68aa3006402d8293098e131400c8755096223aa1feca7112462a3a17aca85147a032c56e40bba2ea460c17a405b8176133400c83910b4e271c1fe903b03e21bc498393c50a32069c2a8805a87fb073400c83e707d213143aa926101760e441fe92ad260a21a407f888310a916f62be894c87fb43ac38487d11201016e6dc805a8177169c05d81a707fa40ec91c81f087fb073405d801907ce0fa4262874f0eaa2374487839107fa4ab4434885511061c0c3a143fd898a00643a788dd121e43ac34489010fee234c6fc82c9001a0ff205dc01907ce0fa4262874f0eaa23744878391033a037c2de89010b02474405880bb1222244c81d81f1260e04e42ff862b11a9244e4a690ea92231c0c46987431bf20efa487ca4114ae4f2c366c6770d9916f62de8900921728ec9d18aee921312c453d48ed898a2402474d01901ce3e2245ec3b907b51d9e06180c10ecd216628f8519255e133442c45e387760a4c1c8923b117a178a471c3bb052608649ec428385060ca246dc0c917191de638d8778919f4c1443482e6916f168477d44f7808a010427b486789a622da28dc8670a3523068f8935b065122f677281a711171f040be8139111522de37a86c6914f1ed428e48a5a14e43a40fe911e90b7031442d468d914a031434648a597c603245d54697803a005c83785b487fb3d3482181ff20790f7e34b83fd07bd228645088a50d2e229c0fc8f7909ba3e02453cf7309ba3daa452c20503fe427c84b84dd2125228685988a107fa07ec7ca48a1a1fa43d426e90f28e871c243178742885f4bfc96a8159085d22562dd90008d4b1564352485b818e32fa3a1c253049e239c1b688948e3305c48fc46a9a08a442c0a490788d2f0ff47bd421d843a008c23b869684ab0eec149821902da0e443a1824f04aa061c6e5824b0f5e1aa438846d18432036c9408015049e464c12a46a58aae3f7c1bc469780461f04045468d818e330202dc13900c6016a343c387070a2d32331c2a1020a443a30bc68d083d18062a28e988bff04e416745cd80be4d922dfc3a5074e29ca2dec6890fed16ce311861708d915761d583a51775154e670917f175d151e3e8860101fd13d637688c088fb2a245598a111efa2ae2221cae314422a647be8aee881b0e041bf8a1e85fb05c42a942d19fae095a00cc01926d50b3e45b80a900450b262ae8a19020a2a4214aca7524862ac209bc71b0432110a052c0b10cc21252025c6d10e2100662d387190096169c0d680190e321ba414a89088033169c0d687190dd23c5409d80a5026e0f2c3a38127098a168438d839d02da006407e81cd117a0b2446d82d108c2229c6fc88e9262617fc1eb42c98c3e488422e8687059e0b2438842d1898a4dc438c874711ea1ba478a85a1079600640e688bd0cde237405281370e360e740b688db11c618a424a8647236e1a5c43b41cd898a02ea00cc4c50e321d1c46e86e91e2a04ec05281370796049c2d0871b073a05b42d391d111da15142a387b50a3222849aa861f0b660b446fc8687039a0db412b86391cfa006446982fd081a0cbc237806702be1e4c3f6883307ae16a42c48ab085a3187c374871b073a05b427a82d108ba118445385cd0cc611f4568885b159916ce26291d10a5a12e456644f58b7e16f4157924e85a30e740b688a50d4a1c42025c2d10dd21684266851902da1c6c2be855f1b720e743a3804b084e23b4088805d00c61f0423a84770376144c27a88cf0b6523b61ce88ed030d012e2d084cd0a3205b438d857d0abe012c9aa81111df6) (q (ReplayFast.packedGroup 6 0x1eec17a84c511ee248c2968ad485eb0ecc98b835101960bd426385c090db074c15a80450eaa1d3c44185a7034e099443686cd098a43da436cbe90a5a21b2441c5fb04ca1aaa436c6cd098a28f2407c6cd17e5146e8ec851a8f7715942b183df1246369236bc0cb018a2b6a355c5650ace2bf2352cbe1096628ea316ca6527e22b6a2fdc5650ac62f9a2ebc64f071625921efc5650ac6363a1cdc4c5096228ca15ac883008a074c3aa874f07be17ec1cd852d0a6214a447687550bf6251c1c785a7056a0bec2eb89890dae211430bc4c51415175e29685310f761e944cc86cb0af2175c3e88b228737251c2b2858d0b524fdc30b8ca1073624e42fc4617906220bc1a4838f07720a8c4228e35165517ee47685a70bf6185c294852d056a09944cc46178aca4fdc2c685650b5220bc8b782fb076e237c3b986d3024e23242628a728bf716343aa834919a22a0c2fd882f083e18b46628265199117ee8b787bb193e0ee448f439b8aca16349fb85a907363154436883087bf1314513439b95e62ca42fd8b2085f7131454241d390d601160228883101e011447788ed0eaa0e3c2d384c5150a2a0c2b281d314b200640ce82b514161a841178831108a29ca0e9c75515061594201838b10f20f643f3819d141605e435081d301fa0abe17d832083a729f430b8a84824b1aac1574045808a1d3c1cd812503a64daa14bc4b1151d01161cd8125133e01143aa85f913161594350882f10fa131414b4045824a0e6c4cf875500890a5e4728a98808b0e6c092899f07ce01120e9c19d133d0116092839b133e23b41ef89a1052e074c82d834100f64ab40f98073260a42542e385bb0b8a011433292c9012a012a0e9c85503a643aa1efc39b024a267c06c83e1073604944cf8297033a268438185a70e12418c4768689077a0f7c03d934708c2118c95686312246125429486650c7a0ad42d18ee50d4a14621efc8ed0b4e0f7c21785310a5200344d187d10569268e54584b319c9268652184b31819267e54484b319b5255e8ef88111e290e6e1cd88ef8e9e203a409c0bf0b69203e09288fe8fc712d468446fb898a291a2d9ca6510522b6a265c5b30df50e6e1cd812509951d060c9906a899723fc3aa8369033a1d0440780190fc612cc265480f8e820ed400985290fc619f425993e110251f8e2628a168e8306742bfc7411441132e50f8a0912ae2392238ca1f080628221cdc4b1073623b2207c80f0fc6132c23890c88737267c20788ef0a5a14a44d2857f073605bc4b88826881f267c1da85a7081e268429685290a620ad44d189a5898a2b524d1c4c50d822afa4d0c58b0ace204c9d984c6881f267c2d388ef0a5a14a429885f9056a103c642854718e523be1da856711dd267e2628adc933b1b2c0754411898a2bba207c4c514cd0926208840f0491266e29885a88c2f162c30b4999896232e24cbc4b116c5265610d936e93271b2c089c4d102264ca2478c4b3197d20f62c588f08e8312cc5b546bd963e305c58843f78dca3b2a092c8ed07ee13140928a7111c21d1c52c8a8509f70df48b28a7a824b13141fb88ed074e13ec35e85f9073e198429481250e8e2a4454c856311dd1af61d3892b07aa1fa443e88e50e8e2a6227dc3a711da15fc1e688e10e8e4efc32384fb0cba161c294883d0d7a29bc510837d0e8248fc04685631dda2b8a35ec5290b0e0e9c33b822f07de1af4409837d27c218d452e44fb91da15fc3a388e1073605bc2d184fb0d7a263e2588adc8d7b162c70783ef110e0df43f3841f14cd16fe3a38cf887ef26342b284c5131e29c42df8a590bf20fdc3508a7310621af407545bf8aca169c9f884030b7e21e416f87e70d420ad24c7c565074e487c9f887f10fce1a8425885f914c9262e4c58a96931b13142588ada85f71b2c17d483d8ace20f2316c4c10d0a18b46588cc51d022ca24c5c4b319ed262664d86c119310fde19b8587074a0e042b283f6930b15c49f843038c8e0c0a1f5c495244e103c1f5498392fa4faa4c0c35d270525fe1ae80fa92fb112422a84571f4d25ee027841692f325e44bd815702b23d524bdd05902a63eca4bcd13b20a205547cf494b81de49d240fc94b103e2bea12fd2e104be409c0a78f4c92ef07f4877494b8b22252a4bad2e7194d25ce096810092e3168c27d496d88ea008a4b5c18f22de1fa441a49698a4e27424b3c33b233e00923cec36d02370a9c08d475d8386306a396c38107dd19ae1d59262836f1cb43ce400782ce001a04ed2e70a7d001e2cc837f07561c5c335892d0fd619d43ae859906fe15bc1d5866b256a0dd42ef87e9013a03b48b78007032106d60da81b70fc120fe33a883e92cb19dc41f44a5871a12924b1c6e505461afc75c937313224e724b0c42708d50d661c3835892bf05b41ce813692bb049c0e7495b8b4e14de3a781ae845f14a42c583b10dba08bc29b88de92b324b433a8aca92af46cc20149558d5e03aa4a9c3e923e908be60b812f045d0b6e16d821f843e008a422c345108925460df8186929f04bc0968bb2929704bc36e919881d70e5c0b783c3068a0a8c9b9899105c64a9c94a82db00ca03aa4a3c4c51505251669184b315511a862c386a092871c6401149419cc62ff249fc7870f6d1cd61cb8734913b0e9c01243ad913a2ccc0848b6c83bf0eb40ef48a3843e24621fbc52907ed) (ReplayFast.packedGroup 6 0x21c78a4351898a0a5a1a6c675098d0c1e2598d9085e32d3c60b8b3885df305c3cf87ca85cb3d2443742dd96d212cc50f42db96862ddc60b8b7e857b474c965846a85170c1c60b4287898a09fe2588a6484cf1c4c4224233a2ea08cc41489448467100c5a142218266342a10fc55d07a9085e3b3821683ef4c2c0fa861b08d907960b988a283a7469414841cb85ba4d7208ccd29182e3692024c0490b4e06b408c82b10ee2074a08cc11911d9051623988d282330124435814503ca209c29481190092072c2b2893904661a849fb834d105e20c440e917508061c9c35781f70c6a24020fbc12d12021d3c3d48c8b121a1dea0e5c14503ca209c08c81cb03ee3a0426284bf158d07de0fb84c511b907de09685290562074c1dd839902da012449c86a127ee20bc40e81f705461d3c4a48da5019a22c43e787a883ef1d3c69841e5828a04640e582b103a61d3c13280b903ca15940fb84b1098a2a820fbd3f70a5a13142fd41e583ca158c46e8da522fe0f7a0f2c94527ee131447a41198b4e01240d681450c56072c02482b103a607942b281f7104e1a84417883110fa45d4201811906a2305c3a78ba082330eec1a4839902da0a8c4a4811883ef01243a7826503ee131451241f783ee13149ed41f7880621e43f384c51239079602486a48233033408c8653043d072e3aa85a7009206b20dfd2fb0925066e8b08682828b012481841198546246400482e2809323b415881d302321dc402485a71d29046647680490562074c0a2862b02321d0403c41198b4e0ac40e9804903960514740819b04ca000408c8eed033a0e642bc86cb02de0da42d281f70d56407433f82e90aaa0bbc6e08490833718ac132819d0d96194c13380790d561d6a0a2c5a7035e0fa42d381af00921b2c15881d30692264c1108049071e0ac40e983491326079413f88270e9e072c14381bf06da153c0a291bb238a489c04685870a52066c2d484c527c106fe0f281bf050f079436583c702de24dc172427f8d960f1c0b785a30d82044c0008079076608ea110c38f078e05bc15187a905c6264416d41e58d9620aa0e5c755053a01243a3869d0562074c4938eed0232072c27e91f706ca19520e5c1190ba9071e2bd816f12e1012602488ec836f11048a840b38a8a4d42024c2b103a6169c02480b30e9e1ff40d781930c561b7a059c0b3033a2244362875a81670d14151816f00ee0f1c0d7838f0eaa252406687a905c6264408f82ef003a3704059849480930ac40e985a700920fa40d782f50c5606dc47091d10eb6043c2d2895f037f1e1c35341b7a01a012208dcd3d0cea352a024c2b103a6169c024871b0e9e06bc17a81b70d56205c08d41b78c560e6438d83c701ae06fc145830911b209fc78a411b8562074c2d380490e9e06bc17a89570d5609ac413862b0e8e1edc09382b103a60f1c1cc816f0e360de43a78073036e1c2c38781f704fa046c6e0846b0399046e294839921a60ba407e811a836f0e640df82f0823714a437d85830d4220cc3c9815d098a4c4a024c2b103a6169c0e5819d0b0218ac3ad86c5277e238432d81b70b4e072c0ce875b0b024efc32d804911c21b1431582210562074c1e382b103a61e741cc807b0236075c19782e902fa14a40f3939101fa071c34284bf1581071e417883310fa1e4c2e0815d02c204bc0378a9c836f035c0db40498442140415881d30b4e012406b8193039606742c0862b0eb6071c9df848f255a4ed20e5c2b103a6088429485a7035e190c3b88755106245d42628471096216ca024c2b103a6169c024819d0b0218ac135875b0d8a4efc470865b036f075c0e5411b83ae06dc8ac811a8093088415881d30b4e06bc0248703071e14041e3828708da4c149ec836d11b1012615881d30442169c024419b906213142da4049835e0d241c787710a020f1c024819b050e19140f2846d260a4f641b685ea83cb1534384862f1d7207949ec4221839a209c2d382b103a60bd40d7875506920e3c2fc82210dda1bf438188cf03ea43ac93042219bf2168c1e3816f0c8a19ec110819300f2147428f85430816155c21380d306ca009c8e29160844319ec3228df9078e4f6415e836d04420794205891711a6258215ec21f27b10a2e31582bc850f476c143828a8b6b45d43cc93e10b6a11c2355c2a3127d190e34289c3132d17ee2588ad48b83291460b8a56809301241c7819d109e1e1c4e645b590e64f8c5364249899a05bc2bc877908e60922290c3e921d50ece23a85b4850f0a1c8de91bb0c3e07921bbc4c5131d0bd61e385210c5601e413585b4845f1fcc7af41d385ea074c15a8045045e0ecc1bb893d0f56221c2b287550e9e1314485422f83a6011415a82f5045e1d3c1518755069214a41c785010b82183c31a877b0d561b4c350880f228a190c41845c18e9e0a8c4768755069214a41c785010bf61a84407882f106231c443e85c10d9a4e7c57f46cd85460d2494a83b9071e05b48e892a700ca1dea2e0c6a1106245d41ab840317410d5e350882f10fa4e7a117c8ed03a6011415a82f50eaa0d243a7822f0aca1a844189175105e1f64294838f06ae1b345dd812f08062e847468aff18e20a7c0ef8b90845f2ee41178bf286af14a42fd86a10d9a20cc5dd8793147a0d5c5c8435188062e5217ac82710da074c15a80450eaa169c0d3874f04ca)))) (q (q (ReplayFast.packedGroup 6 0xea419b812b088e49141a787bc878b415c82081fd2069035e06b813487772d446af8d3319c615246ae43b5905a14721d0c6f726750e6e2f69352871f1c7438f802686ef4c4c19c8a9a8663006455b8aa706622a521b4c35b10b90d5e00c8668860f00645aa8f7d1ad50bee8b28c8485bb00646cc91c719e90ad690e88890eee2fda14bc98312fa1164226914a852b3e0c0748fe2850f039c80a4233873a018c3e0824e824b006454a812515d508b61bd83c4839b15a49f8416b8dca1b1a0b0cbbf095a2f02094c3ab09c9014e00c8052824b375c56f40498c9e29ba022c0190eba31aa021cd9b0033012400c403587ea0b1200cc4c500320a5a010c42727d900662628019006a08b447680210a5217e426b87a110f6433c248864f0b61008626280210a5214b429884d70bf2004c5708ac70f3629b426687d10fae1abc1b48663071e4f145544019898a00649de403582d6162c14a816b0b1600d4116828709b6006416e8565070e010c2d48831106645d43c987270d5e1acc35880450bf2004c47684cd0fa215e48bb85c901fa0ddc094870116060ec419988df02c21b4c036923507d9011601a822d050e05ac16e8565070e162c2d4883122ea1c9c357882f10fa010c0e680190042305c507893915ea011411986bc808b05bc4768647008a0eec00c821907220fd41bc812509821d8459d416b806a08b400c8021039a0f34183835702d6004c4768547118e158a143c2fb0ace0a1c01a822d05f6159c1ab816b002623b42668579278a129492e82b4850f162c14343578042104217dc1cd06ae0e1c116830700860bec2b2858b0b5220c48ba84c506ef006423842fb8c8e006402285a705f623b21abc22d05b90d4610c8391117a07bc47382fa860f0064010857e85f70fd417d42dd80320b7217dc2c5034d00d600c822d1e7200d42c585a910621e6426b8019132e08b400c8f39006a162c2d488330f26181450f81090e022c3a162c16f078208641c885ad06f202bc05482a9004500d611682c50042006422182950b12367401a8306858b00640108b73006a2dfa14ac567050f0fcc2d4422d8eaa07369b58019898a00640248296838f0f1c09a81ef2362224c1964019845a0ddc0e381cd0bd21fa443e83ab0a7e131400c427f81ae09aa00cc0190af618b20e3c22d04fe23b41d081c7052908b60e6833b104e161c29483770756238c4c681cd104e0ddc2c3833b06f624b413f83cd11da16cc2f487eb0faa1f1c3488287045a498214ac4ef039909fe1bb858b039a17a43f887e7083e1fa443e84c50a7e2b52094c58b0b5220bc43e916f0e2e12e40b383b709661a043b993a11b6206d406081290c1218dc20741cd898a23fc0ce839b11fe23b414a8529104e06742fc82c506ee14b417d827f099a100c0e6886f1b7e153c1fc42fb8b6228d41ef8402858b23fc47682950a52209c0ce85f90a620ddc17d8755158e29b451d8adb01fe1f449bb80fd0d5e22043ea82c514a90bee47f82950a5a1d54570429591fe0ddc4768045052a0e1c02186471082162c2b285a9106245d4201827e852b23fc3aa898c849303fc82787d0847719d456a4045847601141ab88ed04920ed417d816b002623c401a84c109660d4414a42fb86ae0bec30b43b58b1a159c27d858b0476011426b8799106216a4298816b049223b41ab83b515060c842a38a768b1b0bec1ab8a0a89f700841ab8a8484931d5412442fb84760674124429586ae12cc65c424985f609241ab85f90529092612482fb06ae0a562628a7509f62962124c2fb004223b42d382490b661d6a124c8ed06ae08ec022858d0d0a092441c86af0eee469c2f482948b1b329491b8cb885f700841ab82fa876b0d5c11d8045150600d453e4357898a17042da8377076a08ec022802106ae16342fc86f311021e648ba84d70eaa11c22e0c23b033a16d60108377076a08ec022858d0de622243bb85e911f90d5e9f083568b6700842d387948b1b19f426345638aca0084476883d144205ac26b88970f32151c418899b15910926084824886ef00841bb43518a8e32b215ac021147a2ec4476803502d62fa45f6854709822f3a11dc39b009208ea14ac2b5195200d4652423b898a242411d8923151e08ec4918351052a158c2bdc56515b5158e2fc898d0bae09fa14ac58d1c1e221c44487ab0eee17a43aa829486a308ec33b89728477263c010c02106a103862d2816f0e361ba4048823b08e6038497d40218042256a248c4910399154651d857b1751149642d855089cf12c4040908c8493158c34284c90a4a139a010c4c50b6617042e785a5049205b43a7871b11da0cec2ea85b50cba133411d8475004117562b283f10b6117062fc85b5849216cc2b2833b274a1a822d9c747131916c601a8a6684931d3c47f402182de168438d823b04923e748f080fd0d5e00821a8c04906a1160e24080728af703240628be08aa31b5c541454d8f361e4c38042c58706070c19e82c48a8b154427ec10502122d22145c6dd051512fe2b5900e846b002411a412581f20492258c0a913291286367800c86d32b6c1b48aee892308a447643ed945e12cc5e4438f9476151c1c74217a2de059c1db8681042e1f821efc86f22de21f434093a109422b521e2c5b10f210ece1ae8186871f245451843698f2e45bc43e83ec86cb0f1419640878dfa) (ReplayFast.packedGroup 6 0x48cc3a3869d0cd21614260838106e9163635287130516107a1e4c3c90b3914de1899342860b4b2c1898433060a06da1c4c7cb01750cc602980ba84cf248c29641e78b2e14b205dc1af04ce16340f386550e9e124431087cf0ee21e7c1a48e0f11020fa405d41e783ce1ea42c687cf1d121e5c43e87d6855f1a6c31b86db0fdd079e0d78267034e16343a78347092218843aa852907d20abc4408e0f0f3e235c32a81050c1a191c01a81e6855f1e6405d8e890ca9099e13385290eaa099c29487630c59099e316864f0b1a099c1578655066206ba1aac53f0a590cc6307860c855f18b4327858d071214dc248852d105221bc43b887d0f9248741aa89310af5099e2c6862d0f520abc296874f0922099c3e742af855e1ea4316858d0f220cc41d287250a521d8e3a38762855f1ea41578745874a0ec43a287908ec712443c892190a590abe3d4858d0c5a0abc24887470a5215c49f8874f0f210abe316858d055e249429442af8c9e20a43b1860d10de1de407e810710fa1bb460b82ae8c1f03f4083860f0dd904a61e681288fe714c426b81c30c091be62cc822a808b01143a046218b2a14b22a5c2c10a96056a13ec39902da3dbc37c88b726ca188413e81f28fcf44242829074836f1f9c0db87f31f5120fe8ff9200907b42b4854483ba2561a4c89840d3871e034a41cd1270d2244a213ec27d26c9161e2e08eff0b0d20ce2b384b50a511aa625a85668133089c04c8c7b012e2d422a2cff11f92053c7a042638d52098c8138151208513f62a284fd1659026604c8c7a90633d840a58f52905f20bc4189061029e3da2418c15102b23d62417d067216e05347b6482d866e0cec3a0482b873a43c23c5c29904bd1d767be878b0eb91b3690581e28137041c32940998132026c008467d9c1e1e7a32dc7170e2a12ca29dc65b0a7516ce32285b30d9a3df433e47db896a151a326c51304ad00ce1c687db0065001e0f480068067166438b856f0c9a0e3441f8032901f203c8a186952281203e3488693227d0a9e1cb82a70d7e0b8a3f8c65f0fe11fce3f3843f1f5d1fc620492a88fcf06dc22a843d1f5506de22c8457036d07f68a081fd21f512ee25d91368fc30d6c97547db8b324ac236cc3ab10751aae26684d5024516d609a8f3f00450bee33184710d56202c30d42e5994e1bea133c2e5105100ce0b2864d0065083e10782670ea616d458e82fa8b6b099c3a98c8f033e2e7c461916f0fd22502133c0530c59083e107801104ce1c8439883cd033e1d6a133c20f00220eac1e6826717362894085909b172e1b743158b95068a0a745c0807300d60cfc7c14267879a19749c287e922de230a107c381075616d410786d904ce0f5236cc38122ca2e62133c34505461fa413387ea841f0e0436c820e8b6b0f342da865d0db30e0484d91650dba319a2dac3ab0b6a48741e6865d273e16449c387390da619bc62b834507860a8c19383cd053a4e143f5884506be064c14645b587020eac8b1454d87020eac2c8833f0906107449687230db2426a05bc527016d0e56082854d1ec500462da801116260e5458f8753163a459458c401180222bc40d085b4802316d40088b130fb61d4458f47db941245fc58c40b78676042405b43958e9a16d2051c64322fe135a03fc6470c5a028c3278529072a01fa3ebc52d194e1d163a784908ca316ec3a2422f8ca208bc0ac81571e9519467ae908502aa40a20cdd1f70335028e05187570ef2194431647cf8eaa14a23e5c19d0cfe1ea4095874f092224d429641e78a5219343bc415d8fd61fb48ba879302ba03f48e881e70ef23ba4294469787863b9434b889a8ecb153c19984d68e871d942964191825a1752019c38d0fb61834663886f006645bc0da818f0e860642183c4c1060e0fe23e3c35d27f11b6631b869b0bc21b6200cc0191f191ef600c8cce8c67006431941ab803206aa3ddc01922ad1ede00c88be8f530064553479f80322a023cec019174d1e5600c8b7a8f23006455b4787803235f23bcc019159d14ce00c85328ecf006464e475d80322d023a0c01919ad1c9e00c8d1a8e27006468946fb8032343237bc0191a591bce00c8d2e8ddb006456f46e58032360a36bc01917c91b3e00c8d268d9b00646a346c78032330a35ec0191b411ac600c8da28d57006464646a5803235ba350c0191b4d1a7600c8bca8d0b00645ea467f803228e233ec0191aa119a600c8d368cc70064630465580322a52329c01919f9191600c8cde8c870064682462d803229aa30dc01918d5185e00c8c928c0b006464145fb803231f22fcc019191117ae00c8c0e8bd3006460145d780322fea2eac019171d174600c8c1a8b9f006461145c1803231422dac019163516ce00c8b4a8b6300645aa45a980322cd22d3c01916dd163600c8a1c8b1700646294589803231322c3c019161915fe00c8c3a8af700645294567803236622b2c01916cd158e00c8d8c8a9f0064690454780323502298c019188914b600c8ad88a53006457544fb803232da277c0191979139600c8bde89af006467a44c580322fba260c0191ae912e600c8d88896700646d6449180322bb2238c0191929107e00c8d76882300646b2440f8032356a201c01915890fe600c8cea87eb006465743f3803231d21f6c3890ba10f7e1db8599059a22043d28db1031e1b4c4ae434f8b32)) (q (ReplayFast.packedGroup 6 0x36e42be816d026e021c2968213022201e40da86df099e3cdc0ec4213817647440dac4ab0ef106ae1e9817b8fd221f41aa4129856a14b202ec655017e1e4419d837b00ba1244310892d0cea14b202ec0bf035a04a40bd862d017e1e4432a80bb067606ac35786b50dda0fc42b6877904fe14b4257809300ba39ba0d5c64f017e1e4432a833b266e496a0bdc62d0f3e14b405f87910caa0cec27a87e910fa246c248821302531d1c29440bf87120ee405d819d0cfe19541a3817b0afa1d541f485290e9e1244133879f1d5221bc7c287790a5a19d48b68101017e049c096826b104e1bc41938861025105ee1f48389068e02ec0ce867f0e9e1d542488599024a21bc43e8ea90cf905961cc89508253017416b4045838204a42ea80530bd6011415b82bb0bae0e443a787550666162c2e0927b0ba20fa42f483b90432373c128886f044904a60ce81290bd60ae415d87550b0d04a60ce8330808b17ac113812906660112094c5eb05760acc094874f0b1504a62ea81670bd60e0c2cc88b507d217a42f58383065e1d5475492cd0b8103b62bc8571071a1e648ba84a502f6433c2aa8302812703b404983a081db1d6407640b5816a3fa2076c40301da0f3c02981ab020a1d5426083071ec6399c6c3860d0f2e0fcc20786470e9e21f420f81290516329c2084129800203b40d38875058a1a949cf83f481db04a4076819d08061a743a7841f22fe1042094c1a301db024c0768d391a6a2ab4334819f177903b6049874d0cd103060f28fc28127024c0608ac9096a35a2061c37f0a6d03063a6835681330eac01287e910fa0cec1e68599103236c42e783748127183c04980990c82463a04cc09306ae17341d583d50fd221f43f591651ace024c0b78001079a15c439280990cba305c9cf828b195a464486a8ce481331e641ab82cd18ba3582049c0990126167453080c3158e1f7c1e7837f0181030e04983810183459455f40938c1e024c5e68381069d024e04983cf0c1e1cc42cc917f24f610546b383810db640fc19f858d125a0a2c05f83750db219bc09386d3236247c428f40938c1e0dfc8b28bc907560dfc1ea87eb22ea1e640b287170fd206d443e916f22ca1664769818f1b624e846b380c3018219cc33888731ec6433c8c2809301da192c24c409987561c5c1ab80990b0a04a41e7837f0e7e0f544da83bb178e1fa43f5859924f645bc43e85b122ea1ce439b9173031e1dd42d7938f02f219cc33880c30182357404980ed042e433c3b5869f0c9616e2094c58501321cc41d583571cc61fa48b7887d06922f1c2cc927b0b1a1be40c78db119560a2c09386d3039e35643a981291aba1dbc67143498b0a0d5c04c83ab06921d4c1fc458581320d5c55e8a2f049a161204cc3ab06ae026455e810b0b0902660c483ab06ae067c1e7873f07760262398ca4906ae30a48bf916517160dfc2e647258756359c4c28c728e270dfc08146db870245943208447179119060cf83568c1f1d4c1ab4099875605d439f85b101310d5e1ab8402855f0cdc1d5838109c2120c20e87230db20abc49645cf824e1b4c0e7865c8b9b067c1e743bb8f321fac2e68753081d02661d5837f02ea4b8c9c7840f178e02641dd85af07a90eee97185cd0fd61ddc2e788890775173e2ca8d56877735749c383bb18ba35622e6d3851ab90eee6ae840f0e6205d41e69175059a461432e86af0dba0a2c07583ba8b63103c1e785710ea635722d7c7eb0f320f3c97185af0e92357a2d7c7eb0f320f3c971837f22ca355a2ced219157d163619f83cd0cba0edc49e916f0fd20f5a2c2c753158d14de097833712d10dde1bb8a468a370cf419c8cd28137026c19f833d0c89026e2e7833b0bd5006600c809b0b51026604c8b14882f19042e64349882e0ea408584ad1acd04a60b680b9068a01dc0948348882f06241e6873a882b32c45d18a77115a32b21fccbcd02162f1a1e7c5b1079e1d4c5ab43cf87f20f3c5ac8a1315ee45fc5a943cf8b620f3c3a88b4487f316c41e781a116890f3e1e78b590e42463c8b28b52879f1d342d8434fa2ca2f221a4c74d041e31da182c3a9070216bc9e8428b8516341c38983050eae3452182c28b1a0e1c4c18281a316750c161458d070e260c143a88d16860b0c145da85710516341c54e893b1a223c8449187a519321e6475393ad18c90c161458d0703421c4a145c28b1a2a1c4c3a68d1707021672145c7530e25044e189811303e907c620b94050829044e14581f102264b2c18981dd065e10643138625036e0c142d18519099a0f9c1a4819f069e0e8655684b51a690d3e1a783a116b22d4c345921c87430d3c1bf84831ada45946b0434f874a0eac68b4349882219a420f923703550c16093832f027a03dc28c85850b361a7420f87130f7649143d387dd06020a841fc8349069e19a2145c07b23a64b2c97441f182260c4c0f885a1106e146c07b813c83e3044c2d08313074207d2089d1db25960c4c0ee8127065e0c1429b846d03e21634808819f060a4b2c29b846d03e20c4c0ee8127065e183c1458d7315922d640d08d39074a0dfc1e787e90fd61f643cc830110ae0a846af8cef02821c2c08989691ad90a2e0d0828b0cb9183e68b860f0ea63452307c19f16760e341f38d070b3b459468841f1a59614dc23683050626049c19793d723de07c43a6874f1e2a) (q (ReplayFast.packedGroup 6 0xaec26d8193017a4b1c0f1819f005d0bfe01582b5a58e3f32002d34f000900de8639002800b00149568fcc800b428c00282b5214e00dc23f82c509be4c1481642c58576208c16240058a020ad43c08501000a0bfc85342b5a14e0ad412790a4856b4804853861921520ad498e90a285ff1414917905e803f007c17f92de86230c4497a42c385860d3c89a850922790d3e28284ba869b044402781248693068c017434380e60442198c33106922f0a198c6d70ea62f9c198834317d10d263ac86d686871d3436b4331870245945ed430f8fd23e6a183c6c71236158a181c749005d0bde1b38eb106d10bd61cf86571ca90b8e5ad810b16d10b562b982d485af1a1c8d54071886601c2162c43307fd0b062198400857710cc29942b98866109215bc4330845024e2288092856b113c04942b3895e024a14bc4c301250a2e2268092850f112c049427f88ae024a13ec52b012509a6222809284cf11040494251887e024a127c43d012508ee21a8092845f116c049422788b2024a112c4550125085e1a2896282430f0c2da40e181c20482109c75300b907f61bd896683cf0cfc19d83371809016e3a6805a83cb14942a840918892024a02dc7d300b6168437484cd0a3202449aa816f005e079404a929883cb133428c861f03ca06ec27893c083cb4d5401787d12531016e0f3802f0fa61d1c0f2805b1dca20b4109405b8e9e06bc3e983cb0122079c0f286e9032607f410b832f105a13fc02d83270d2e172c1d9421783ce00bc3a381e504270f5c3f59175096a0b720fec6e90a85079e017874f0fb507963a6805c83c314bc04941df8dc6227a0ecc30f0a0a140c83f41c1a0ee0c3c283911c837b11e42af40c7a60a03bc03c846f009e008c0de80bd1f8615dc0cf929b036e166c0638710837b4c14077846f009e008c0de84f30e2200547f3819f036d06f69829225086201e20dbc0ef027a1bc494d40c78d9205cc213851105060e3c23b855e818b031446d8b82818b03140638c00836b293433a8a56835708ec571406d80da024a0cbc8670dea1a8c3d18475120d060e0c1883882bb144428a86ba824b0574092418d9f161a4c7c741838d261a54896417b8c4e06f20b4c2871f050576070822e80ff01fc7a38fc082a3307c2568c20829b0d342638679150904de0fe90bc825304b449a4125845e0486410814b029e3d3a08ac2f702b2053483c4111852e11bc049410f896e024a070c14902a205347a840d580621774229915a817f0d8c62c82508177014c25a84d6810f00442eb8663072a185a03fc0e701ca3d02037c06f012501e623681b70125018e234805f886e024a02ec053005f017c3c8805d017600bc1cc816d0c6a0d14376807f0e363dbc3a387fd0a5209f42b48079022a043c94d80630ba618b41b5879e80f300bc05d805d0c6a1bb41a2805f00fe1d1c13e83210a4e14a42b486eb02da0e647b7879105464dcc71486af0d7e105c9ba8f1510de01e433f407f80be1e44248802f0176017431a86ed035a01fc35786c501aa14a203fc05f0f22124403f879f005e017407587430c5901fe017805d068a0a8c05d839902da0f044a480cd132200bc02e834501760e6415182e3001207941e8405f8176067433f805f104e1d3c248802f00ba1bc405c88c90f3e049c28640798ad21c54264812d0b26059c8b7881d0f86063428584a30a59017e05d819d0cfe04b42c98501005e01741a183990c6a1bb43a78491076e1dcc09087a50f561b4c8ba88870ef64dcc357802f01761d54294805d0c6a1bb42b48e0f27ca1e7c3b8862c80bb017403c832080bb017429480bb005e0994376856900be1d3c3c883811bf21ea43a2871b066e021c1e580910cde14b40d4862d00fe1e7c255887126c21de43f486470c56223c3e682110436204c13440878f52017c3a7879100ba14a41c0867f03ce223203fc52d005e02ec17a81b480f31ea4017874500ba14a405d83890f2201e41c083370dda0f4c3f591751dd21de47408093095e14b203cc52700ba14a42b487a90f2206a43168079125e1de203cc7a901761e4419b805d0a520e040978745016205741e9405f8922017c02e8529017600bc3d4819d0cfe01e4376856927621e948ba80870c5a0e2c9f287290d5e01fa043c0bb033a19fc017877104ce1e7a03cc26502660c8202fc4910f2205ec02e85290f221e143d4405d8f521d1c3aa849100be0174316405f8f220cdc1d8812880bb00bc36291a70ef212ac296402f817e1e4432a833b06f600bc24883ab07a600bc24880bf02f61e42017c02f00ba1fac8ba87470249017605f87911cc615ea017c0bf035a02fc3c8802f09220eac32a833b06f606aa017c0bb00ba02fc3c886550e8e14a403c879f113a1fac8ba802f23a2017a017c0bf0f22195402e80790f3e22743f687930fd645d43ea87e90e8e14a4017805f9f0a1de2017c79f07961d1c29480e10642017c38d86e10dd600ba02fc0bb01c20c841ce83cb02fa03f43cf87470a521c6c6dc857d017e1e4432a833b06f605b478a873d261e00bc02f829f06da0b040e0829b049d017e78a83cb0e364a9c1bc805f032e0d92017c0fd0fb202fc3c883a70e2a02ec1ce82270caa0cec1bd816d0f6e1ea413082a1030604bc1bc81df05821acc180815b0422152c0f0802f1fd605a43d64079817601741ce85a50e36) (ReplayFast.packedGroup 6 0x2b3435793c7002616442db86d90c6e18242f142d984262a32149c74d005d09f61d4896a84f7288c52b81b506c109e613c833f14ad09e6241802f15c60e041e987e90fd645bc166832104f24f442708a3d133a2a6213cc33514dd032e55080cb14e5079e56580cb14f1066634280190e4d021e3ce80190ecd00d613d8110803300643a781988033066400c8755106500660cc83e90332067401780bb023e0d1c00c81e70b1500660cc8087003221d4413802f033a038c6c380bb1d121e5c43e8571023e18343238035068e1644707802f023e17a40f3c06b067a3a747c140bf89f64e7c25c40358722067407183c302de08641498035017e0cf42bf40878332079c01780190eaa0674071805d1b0e17ec43a882707d20d1c08f8eff0d5e198c01780870bae09f4035833d1cde4c147c141e7833a038c0ecce67005d066603a81ae827712d4021401980ea0062052c6b10212190a00cc019035d026e2c883ab22c64e1a00cc19d01c605bc3a78755014a04ec1a384ff003200bc05d8f7d0d51006602e8019005e1af46c38e671ec61b942fc879706a221f404d40a580ba1d3c0ce87550c660064071802f0026029435e8d871cce18347b186e50bf2191c3cb803510fa4e7c36340a5833a038c01780bb070a3df482e85270f361e4c38085c081370c1c3584075833e017403a408f80ca0cb203ac1e700ea4aac0ce819f005e0a7400184b50fe501d60ec819f03ce16040ce816d073a02c48e8809b05b2125424980a50cbe19642ad875b0796016c4ab8075104e066478a82390536023c38c827907b6050216cc1e703b247446378407244203cc0f380b1073a067c2c0819d02da1a3c72a875b090a1c6c2d2855e83b3067c14b802e833300bc0ec8193260a06641a5870f06260bb20ecc1d90e0a07020ecd10905b241d20e0c1d903810bb6235939118de101c7de892885b3141488542d3a6260dda160c05b0eb5079e0cf9299005d006e0f3801a82b31ecc90684bd24a1047e0ac80e28183007400a84cd0d56047c1cc80c0857b15d49a5401f8c22007a0aac12f02a90aee2b483f08573166c15bc5190e0601e215acd811b7e2f42134c2271e2108be62092531615082e1bd874a83ff10c48ed8324838b41a47b081fb20e1070e2cd930b063a1d7a0dec1bd160a0ce459c41bd867e0cdc581417196e204140afccff020e2cda0acc1050175055613e806d02bd038e01784b50ac903568bf8530819f12d427240a1814202ec01740a1924a0284067875d0dee1e5419983850616417435087970f42016c43e887b0966329c16e40cf8d7a169c36786531d121e5c43e874f0c66329c2b140a18b6620b405086bd0b4e1b3c32983a509c1028605087410eda16a2050c3530dee1ee43ca409382e241f2041c47307c901f610c83c1232224ca038c5790a8101a60e1800280b320b437d83330c89015e199833d0ba100ee2cd8ff8806f04ac692403182fa0492016c817034900ae3da81248037146c6098333180d00160a78fc6800700147b3800320be053c8534003a14e00147b3800321460b4c72f815502b240b4850802b1f9a11fc00d402b81de011c0e2802301064bd418892be803700147b390a70006428c04993b5000a3d9c85381592142000c8518093005a42a40188501058a137438690ae800700b485480051ece429c01d8003000a3d9c07480e7006e3f32001c02d21521174852801b000a3d9c02c90a702aa056481690a101de044c847861300562034001877f09b60bfc038402b800a3d9c02c82b70572127c280931f2005000e0028f67214e0564850802b21620c5c0aa902d01de01644038809101a1e34412877f057601c4280800302864c7c0c49003093e033a015d0a7000a3d9c0aa902d12060c7c281802b10123f3441292c709b60aea00dc02d215217bc0028f67214e006c02b845d214a05540ac902d2142013c20d84db0e0e42c418f85031012209415d4057800a3d9c01d90a6803700b485480051ece429c00d803b84d2481c852401b88f600b485480051ece11742058407214a038c84781ff2142006c38390b0803700147b390a7063e05540358069100a40b43c1894b258e05d47e6801b00fa0282016c0050c5200b40718fbc805b03540de803b0416211c4269181005a015a105c0d5037a00147b390a7045e00ec203862905a6397c99185db0bb242bc855846d02ba121424588431ba620f20dec6070c06423c8f790b0805b00147b390a7045e101c016802b056a40b202bc32b01aa00ec02b908f01c700147b390a702b2044c8504057800a3d9c853822f080e015c0aa849b266601c4816825b05da252c0be86cc81ab00ec23d80051ece429c11790a306ae082c01885dd24924724160403b800a3d9c853822f0c520d3c851846b00620d5c105924900764cf44248847215e40b43fc918125ae136c0de908f00ae4ccc06a82ed23d24b1c0c98fcd01c6400a0dec0051ece429c1aa82d31cbe0c4c9cd82d9243647643d785a3078e3f0c006851102fe06040de420b800a3d9c853822f0c523ef410582bd21410d5e31480051ece429c117846b0c0610c4858434f800a3d9c853834f0efa0554816434f800a3d9c85390af0bb60d3c1aac15921410d3e0028f67214e08bc3148113211e3ef402b86072646211c4259181104a4ccc0aa82ed205a013c90d91e90a02))))) (q (q (q (ReplayFast.packedGroup 6 0x32401d839d0432067c3f8804504ae19642f28859084e239c8f481de80d7006406a80c9014200ec017819f01c6050c32e806b021e0374097894f175a2ee45dd833b10be3e62035c12d01ba047c09988c3076e45bc3f4806b11f22a6a035c06b18262064602411f821e047c0358c111032309208fca9910322aea087c10f023e28f451682ef1451047e0358b89170a0bbc5c8410f945601ac5c340e38e9a006206ec01b1eb9035601d802f0695033e2d5855e819300641ce80bf8aee2532055d1df0e2102960a88a46814700c403f81e709562932050c753003100ee00c8753003200ec1ce93f511160064017865d007647440cf80a1003200bc01d91d103ce067c32e84ab156229345478a33067a082a050c4bd096a35fc5e883051a75017e14b810f03cd00ee00c816d04320f041ce83db033e15dc01d811701560134020804f04ae49a402f870f022101f62f681ec80bf013c02083c100be12040db871100fa225430c81be80fb0864473807c80bf00541e08219065213fc37780a100be01f61cd81d28077006403e92970146067c05280bf09d64cc401d929a817f0064384819f0ffe4a6a052c019033e06dc38884f3068501f600c80a302da08641e0839d07b600bc0cf832906461bbc381837100fa0294978834318de13ac05dc019073a15dc0b680bf04ad029605888e707d5028e051870f0685017e90182eb00bd028e00c80a3005e0e7410c819f18de02ec20d85f5014902ee00c84eb014605b42bb80bb017f16ac28940bb803208641ce8c6f005e067c052d2f104ad028e00c816d04320f041ce83db0162028c12b88e70dde02ec052840709d600042d586ba817701f494b83710e5502d63fa87c51bc1029600c80b10aee1504386834281470064058839d0aee05b4004816318de08fc7ce807c8143086447380db0c3a0a42043c219238646b202ec019073a15dc0b6859b0d562334326402f8346006600c802e80b31c3c09240578e1e014e001853503f208147ba404598de0efc0884043893a127c88884212029006600c81ad00ea06bc00cc74f008a069c00c83e707d202ec08f804300ae410a021c04501c6014c05d8043104e01640d38019124a0174744879710fa399c17d811f0c1a191c6c38087016a16b405f4087808601140d3801900a60fa41f380bb01c6047c4138059124a017477f86af057e399c17d860d0c8e02841f083dd014601140d380190086014c071882701760164492805d1cce0bec08f860d0c8e02841f484e70d121ef406e8b61203e0ccc3b280c9010d028e2d6821909ce011c4a1405d8966131440580190ded01663c7804580b2010c0224059833a033a021c05d0032014c0218059014622243bb83d70fb5028e02182c100a6017400c805b014603f42fb80d50276029206ac4d70212158a051c05d00a6006402182c10146035409d854f09ae151c15083a503fa1abc872413b8a7e0b9206ac05b0275010e02980a300ba168c00c805b00861d541de819d01c6047c05084cd01aa061c0b384b31dfe361c35781810971061e02e801900a6067405084cd023e038c3aa85671dfe361c357878703031d8414b4167899a1d54653891b0e661bdc3b383e90da63bfc6c382190a321abc0cc8761107d035602e819d0176038c3aa88810f323a2435440a380ba006402d80a30eaa0674071811f017603540ec83ed0966159c4ba86f681ab11c430b861b0c0a25d474440a38582017403a892480bb033c021c16700b6014c0518189034e06b402d805d0eaa0e4c1f383e900a612d4021927b09de0354754833d10de3e0c2de82dc82cf016c09d805322fe135c0c093b10f4e1f7409581010cde1e948bf8189035a016c3dd87550cb60f741f4816706660a8418081dd0f7a159c144821106b1060602d86f322fe153a022c0450eaa004c1f383e9033a060494d842e830304b41f4805d1eb501163a78755002604b41f4818100a6011419e8643126a135a022c04510d2000a0c0c19d268204fc3aa8013025a254a02ec3e903460c0c035805d0302067424081910286019c0c3817d068e10ba0c8c5eb1252162494b81092089061e0c0857d030d06061f38067024a05f40c8806705fe060408a818786060e4c0ce929b030d06464a981a3060601ac3aa8013033a0642181c1a300d606742ea805b01aa162a002c0e9000a3f92073c0e71ff90bfe033842e8113022404091d485db3e2c13f911e85b309fc12780911f450a4e5c68dbf189109a6134827f044a377a134c2691bb5079e01781e7155e0a4c3a88ad285270b64546821315a20bb454f81e7155e00bc1498a310b320d2450a813306420f7c1d78acc85db0b6454681e7155e0d2450a82930dce28c20f3c02f05fe0b64546821315a20e041498a31088e2a7c151834505da45bc71a86810782079a176c2d9151a084c568829314620e0418742d985da2b4416c8757005d0b661768ad1052628c4557837b05b20c0c569859912b10c0e176830315a10bb601782ed05ff1d3456942ed870e0a4c518802f05da2abc1a9809915990bb61498a31005e0bb419081a3142a0f7c7be8acc85db0a4c5188599076e00bc09688d503462852149c2ed05262b4a176c02f0ea60bb216ccaaf06760b62176c02f03422abc0cf8a1505da0cfc52542ed95a215c42a483ab06fe22a4017841d0bbe120c39185e101fa) (ReplayFast.packedGroup 6 0x7e283801e834f434c0e285071f72440c0fd90dc8067079c52a8a07144600cc52b406d80da069a005c111001601e20e7c5c72401061e24a9207030d070e1f480b1053903c611b80f124dd06fe3d593d0837301fc0d2414ba272052c84340e581ca3ff20cec27f033a08942838f60836f013424b41b19f5a093c7d941af849e3e620b3c5710ade35fa0b0c0a100fb017c0b381af00fa12ac25e8adb146609340178160835f01d4031816782c201f425584bd15b6285c25487eb1cc6059a03ec1af02c2018c0f384b51afe2f4403e802f16b501f67338c7900fa360493d8ea7196506be0f384b51afe0e040d78bd107523e6c3f487eb22de21f48ba893d0026021c0718d81056a4e8426686911de635e20d7c3cd01c605840f384b51afe0e046c083ab270a1fa43f5887d00ea45d43cc81e7096a35fc5ad90cf0d221ce42c8801301c241746bc416782ce12ac25e8a4c835b1a9c344417194421b74507400d801a01d494d40a3814629320afc61523ed04260af82b1021205c20d5c04d0c3e066a0d3c06f1499068e39a81a48343102424a419f833e0684903827f22a906860cf92071f69067e11382251f610676112827f1f7106661bf892c8323089413f88308317125c2398682803f1a6c00f4189855a219c09e40918d26446200ac35b05ed002e903800b085600042668087201225ec00a400ba462104c00585bb240201e2044c0910111061e97c817b85b205ec7d2823b1f51061662486dd183106061598297149905ee133828b228d05ce2a98a8882cf079c25a8c348123089412780912291047e25a8bc080ab295c51f921914990056042811f04d2005402a4163809a05cc8d4416182c2079c25a8d3a82c312f447d4151896a2f8209dcfed01d23e42044c089228e09448a5408984760a1c8a8401981120062097c2bd0031047e16a8018822f05ec00c409981320062063c0c70031043e3f8801881c30b3400c40dd839e006206ac5c30031034e3ff8018819f4f1c00c40c9a7ea006205fc87f003102ee9478018814b475400c40878b360062042c573003101fe2cf801880fb1d4400c40638342006202fc759003101762d58018809f15dc00c404d8aea0062022c3c9003100ee33a91290d2625da018c2211a9500ae05f8018803700642bb816d033e08641ce802f005601344a6801b27ea1f0401883c107b607bc15480d306f2476c000863100f100c61a581430061006e00c8577073a2534015802f00360d2c00c839d043205b418681ef033e4bc41c7800902da08641e0839d07b6095c47384ed0bea044200dc019033e013494d8577073a2534015802f043205b4027801b07820f6c0f7803b06361c643e0808704e20174022825680bb00642bb816d24da009c31d821d022e1364067403b86e200241c783270e0600ec1ce85f500be095a027c019033e013494d839d005e1974015821902da476c161862503ea0c6c76b8edb0a0a3922026c01900560e7402693f500321f0444584d50385013600c8063005608643e0808704e2013409182cf0ea60172026c01902da067c1ce802f0056018c2bb894d0f82021c137859b010a08640148117009a013c12b807f04da13e42ab871d0386147428c9269062601f4388407f8032086412b86470b360214428923304e2096c1b8890505560c6418681ef05ea239c9348711105e18a40d8807f014a12f425a81d11a7502960f3827b0956028e19f8ab080ff151403f81e708fe12ac84090210da228ca043c39d0432021c08b84a0810b189437881f480c700ac26a80ef00c607d4378806b8032166c28e40638032166c31286270a45017e97881248077476c031402b8032032406a80a30aee20ac8e8802b021e01ac050803b005e006c05d8dcb00be006438493c7073a15dc0708125105647449fa805b0b3608640cf816d0c6218bc1c7841b08ce14442af8185010a25e414883a3014a1a447b840a58032166c05283d70fd245bc149818b094e063a05dc019003615dc092882b23a2166c0b6811100f207c428b8511084e1c449ee81bb0a264f0440740a38032035405185570e3a1c7c00088d3018e02ea051c0190076067c8f4801900d6166c01d839d043205b40ef826106f2028c05dc01901aa0324035859b0a3a1c0c050802f073a08640cf92f101ba04441a6804501760b42051c01900d6166c0ef802b00b6035406480a1007600bc1ce8219033e1aac07984cd25e2013402784a104ae006c13b80dd24d201fc051820d114206aa015c01900d6166c06a80c900760e7410c819f02da00ac8f481df04c2047c1bc8275025e03cc26684a0825f00642cd857702da48142af411f803200ec0cf80c901aa01ac01591e90b36028410c857702da155c2ad871f001200043af851d03724a048d2922d0fe202ec091410f803201ac02d80a1007600bc0cf810f178a2fcc2ae811f23a2042c5ec411f803201ac02d819f0142043c017803b046236e410c92f101ba0172087c019021e01ac050803b005e067c8e8801b025e047c02d855d07020f4c3f487eb10fa45d490e8ee917a1043e00c80a1033e0374087812f947612f45eb410f80320374017819f00d600ec02d811f0aba043a08fc1611459043e1c0916502162f4206ec019005e067c978806b0b36032401d857702da037400088650aaa0ae48f4935b0a39037600c806b0b36)) (q (ReplayFast.packedGroup 6 0xcbc169833f067a4274092813502e501be01f803d001a01e4317817b0bde017c14e80fb0536234c3fb8ec70e3e09dc11b829f102a03c4058903301420144022806f14222ae45598e770e1e1c241738a8880df10348d5405181c600f4006803f00f2205402f804d15762b8c19f862f00a2057c0c5806f053a02c440d8a2080df00fc01e800d00f2038c028815f0c5e01340c5805f15760cfc40a870f1f06442c217814f258e41d2028c03d001a00fc03c862f11a6038c02f8abb067e2054571817b081617bc3fb8051053a29bc0348a9904260aec577404581c62b7402f8ab1007a003401f881515aa028c40d8a1700ea28cc2cc8e630fd245bc43e93d10ee64e1c333865c807f017c01f8297001a00f403780bf01c606c4387804501460cfc33a8aba808b06bc7cb403f807a003403c4009801231bc78c8dc0807b4d3c03d800d08ca3f3c95680a508e6234c03d403b9196197426581c0805b006406d401580064e243f382051f0e14147ad40139f0e140c7c9400d80260034204803d00b200b40268015004e03ec23984970c7a4d642038341053a074402684970c8e0344204838f00764c2c186817f022500ee9ac8194802b004c0069359007a016401686271eca057405080130c4e188c30f800d08164d6401e8059005a013400a934b004600ec0ca8f65016a094c3f0829b034a071c78c834a807706541ce8e54802b00349ac8013007a016401686271eca02d42058699080e194400a8075073a032401d802301e6017435d403b803a086c2588fc304664bd413a80de802b1944009803d00b200349ac8627016a102c34c84270b8a101c0168015003a136401f40159eca02d42058023034a102403f86bb01ee03cc07c870b26320d2c1e1808e801b004c01e8059005a029424a847508e6191c048861f0c46109c3138111001a21541f4829b201a4c140228661048e47449be87110d5e49a406682e1053e0a941848141002a00ec057902f037a0cfc77f8d48815f055c0a58693026d00ee1e2932702920cfc08d908a802b197408b81bd0a4e041c1e2400d814a044424a855b0aaa495c1f3819b114a038c01d84db01421c2c32887c7015e00541a591bf065a00348e884db0a4e0eb42f39048815f1f1c98293188077029408883e701c6495c24a85550ab6066c05780a10e161d846d28d8f007620f2057c0a502220f9c0719257092a15542ad819b0c8e1c8432887c702220f9c197870b0ec21c84982865d23a24c64057419b865e191c0268073053a0a6c982865d09ee08e43308247008a47440d283c706f20a7c05782b10546045c0cd819d15c612d46c8419d9d9a2cfc68589870a99066e6d28ecd1a51045e32e811703360f5c3f487eb10fa1e6492982da833735547668d0e822f042408b90cf142212d45a3411790de21e443e83d918ba0bc2084c3d7230e1bfa057c0af078a149c084860d1b4a33fc6a48d8f0d0e4592084cb6316622d2416b8b72815f0b2427e83d70fd645d425a8109219e1bfc5b14091802600f4052849500b200b429d88e704b202942398495009a038c770819b01224c2c18a86f110a5024602f829d0a02044423d88a5068600a40208091058a137c26e904a81230a74048911680b311740a280a4807f06e435d403d802600f401680af00b24ab40888487081200fc14e81d1009a065408b91db0c4e40ec3fd84e902620bf4353928104d606920cac29d1f790166956805882bb0f8c7de4059807a00b41a0403d80be004c22e8619085a02bc016804d0c6207b4013847322c218f4323863901a20a740ae811723b640ec271855f051a144401e805882bb10b402b40af80260134057815d0c32239c8b088d282bb4ab408880af815202bc009804d26b2102422e84870262476c0ae80b5816a080c3f281fb1d2d05769ac802d091e004c22e804d015e02a420484870262476c7b280b11022057403f92b3030505760268013015e02a49ac840908ba121c09891df004600b424791db04121efc413855f01ee1a540d34131810e10641c7868c805b004c026800902ba102c6e0802d090e02a409880870d1904c60ae802d2226123c009813123ba064630f8182805b05746e08013081203ec213802c81f7013401388e7274d00b60ae8013026200b4205935923ba204434c88851b82474463782c7081601340c880b32696008c1f380fb034a065411a8182832337044428c6f0816101c00486b7090a0bcc11e8191003a13640b1c05d02c506468e8802303220ee40d14191809a097c07b814300fe157a0aec013026221a40884131809a186422e85f1004e11cc8b081d5014900b6434815d0012004c0268111026210242058c6f1b8243ac43181db26960594184802d0535061e121824109290576434811102621482028c0270fee075a009c051002601ec0884051802610a40c34013a6624d540e2804d002605742fe805118de4a844318eed07d6125c31183e9085625b433d81a482bb004c9ac91f121a6089413f8fb726b21a440cf4013a6b247c435b8f650c8e0344869842b04fe4d641128de102ba200c242804d0a1e4c6c330801282bb0574215401384fe08946f0804d033a004c0438865032107169ac81c505d9074e1c78409000107460e88003040a081c7c541d180063ad47c1417b88ce05ea073c0e71e99044e12f8113085d071611282271f11) (q (ReplayFast.packedGroup 6 0x83a008d21914661be431a8aa08013024c05183cd001201240d2400981460244495803f001229941fd8a5a8013017404980a3007e004449092190fd228cc43e8dbf2742134c00481b480930244049803f01460f34024829901be0534344901f04262c9c0f283ab22ca2b540e68a6480930244051803f0022084c05c8b27009219d490c88b9066e2972048c0910146024c01f8011079a0694763801b00ee37e40048a23036a0be45224091813a028c049803f079a02dc0d28ec70162053405a862b01220be405740b78126028c01f814d016e02be0578a32816f028c2cc87b103d206644968a0b07021f7c0f240b5816a16640f4892d06f629c205aca3314520dec45c409d8146024c01f801106760cdc05a80b7029a1a2404e80bf017a28a205fc0df01460cdc04e80bd14660cc4513859503c2084c1f790230702079205ec32f0202049c4609306816f000405183cd034a3b1c00d9191262502d6051833706760cfc04983cd034a3b1c05880b50122006c03b82d2816b18ac521409180ba00fc0498011029a027406f810f009a02440cb88a701f5027651580cb0f61024609385ff0121024e03a80a3007e0eac049809d015f1a2c29f409d95aa120c50b40938022028c19d833701262a8416f8a8e8127028401f80a30a7e22043cc833706760cfc03a801101260b7c521404995aa2b6c5508a650ad206a201fc01115c6028457780a306a62a646fc800914ad004619080a3002202742c880af02da02d409980bd00922a8401f8a6515aa02dc03b8a8e817b04a419040b5814628cc29f88890eee398c51140af802202a699280a2813b00441908a3d01464f448b787e91cc6295a047c2b315b90126190814d01524e82008c16f0642028c03a80a1011e02740248a171442286450f92190cea207c1a98011015e283a024c16f06fe026c5718aef0886041c05a807700921832047c8eb029a02ec05e808f016902f61bf85910e720fbc4408a8327be29f205dca171442282c50f858f0e5902760b7809d142e288450c8a1f02e248641a98011015f01dc506409d815e02d436e8aa1013a024a05acae301862aaa057c16f06fe02bc08191650fd62b6c9ef8ad4815f2b8c57784431036041c3068077067e193c5ff40a9837e221a051c0a300be0acc55840a380be028455c80af0642038c55d80a914ea19dc9cf80b5110228b43cc8075142208a405140a98152017c0508ab9017605bc03a8a1104522acc23e810700ee18343278a5e8177017c0718abb145a244c05ac0af0642017c0718973157502be054805f01c62aec05a8a2d156219d40578009148d02d6054805f00ea028416f887508f902be02e84d30dea0ed2054c05f0152038c55d40a980be2a6c55885950cea0ec405087391572220444387ab276228b4054807501da2842054cab10b2a0ec433a8739110e1eac9d88a2d11021e6455c8ab318ba01d450840a398ba2aca049ca0f154631745544091945624d4550408f81c6288413c8aee811301d451d408787324e02042c35b0191020602e889880ff01340c5407d810a1722037c3f7042d018604281ea80b701348b04057810a0dca02ac055076e0ea455d4055945a0eac51e40538676243a028c37f0756459439f8d188063038c050805f00ea0cc401893d122de1eac3f4888702320e0410f401f809e0592005d31b00360a6a002c00b00b60954050807d0e0a021c02f92b70496135402981110816077c2138409004e0154011822326de03ec2ac855700ae01d406f800504e20a0412f92f50d5500160058255014201f4043824b09aa014c088840b03be109c204802700b6017c38292b700aa03ec98d800b04aa028403e80870496135402981110816077c2138409004e016c02f8705256e015407d870b001a014409d80051f263dd47c4801f1eb5015e0d292750d4e1e2a02ac023044622ec76e81a5035a4332029c00b04aa028403e87050f46013422f92ad0925002e387800b00f24c74044400b801606040e7800c80171c3c03d800a80a30154523403f825a09f201ec481027e02ec049403b8a1e477a00ac10d097d003601e800d007e01e40bd85ef00be18bc01d8051008a069401e800d007e01e402f817b0bde18bc026803b00a21c3c07d80a901c6234c3fb8689081620540b7807f078e231400a865d00c2232a00ac07911a61c7c28084d901ee03e411b801480a301e40bd829d1b82015a01dc03d001a00fc03c88d308e61c7c0bd840b00be0134387803b0cba021c46582fd056e0364028802303ee0a74060842e8077003402f803f007a01e40bd80090e1e18bc469840b007647bc0f981f704ba2004028829d2712004c0018205052a05a406b928080a300fc01e81f7001a01e431791ef00be05ec2f7870f081603ec02280a90242069201dc00d00be00fc01e807902f61c3c46980e300a21fdc3448273002b01e40bd8015007608046374051853a370400a4045816203ea021c29d03810026037803d001a00fc03c862f008a014433a80e302f60134387808f22224424344815f0316127c021901500a602041428009242d023e006805f007e00f403c817b00de1c3c02280510cea102c40a833f085e045405e812700ea0404516406f807a003401f807911a61c7c317804501c605ec20585ef102a017c14d829d0fee03ec05482772066091476380f100de) (ReplayFast.packedGroup 6 0x1bc4631821f0fd21fb443e8793005645bc0ad80130112011c01b401380260cc2015c8d11b62014a014c97f0191008e08883cd004601048e8829d04c5002e2038789117602944598ea4800b00a41e68003000a1c1400880090cba002c1a5802b005a02b42478342805b03248ed8980805705f49828215102200cc0c64029865e000c00280110c8e0d147408016803700840c2401787ae1fa48b783cd0cba02849e880310027042405b40118012000c05080e3079a004c00b80110e16001475f801b0c560d0c014812f003d00a61cc804f25e202c42438dc100d20ba200dc3cd0cba00341eb87e922de006c337861f00fe02c463185b727a22e4200dc3cd0016060a00bc0e3237a060c407870b0e0a3afc15681c30166125475c86ad0816048c1ae80c880270024001832f0022025c2e391dc8023002405080110162043c022812f092a188c00f84070095004600480110812068408880ad00e500461e680110c3e0a740c14011809e009c02d847308be102c0db80a702624772004d2e900f1001e00781b300060f3438787030e120264318862f000e147c32e8043038202c48e880450536006c15382cb00a2061a003c0030e06118422e93b5012e01ac2b080588007026402783cd01420024001878901de03d407b91d10052044403c84090022050c00380650026005a003c16d009e1c7c00340138cca004a00bc16d0e221014036808503fd004e385816b053a064401340118222102403c80f7002e007405080e30272145c2138131002211cc00980270e160622014c3cd2682000a009c71110a60a0c4078c6311a2087c3f4804700a5001e239802e8007002409f813d00264ba445d80a101c64d640d58495014a00b42ad847308ea008c982802b10d2001c01491d106b60d7c001866d0c162edc14680b9001a20ec0518039202e02bc80d4013822201e420c840b0a22074c0b1802280131c3c38486310c5e0024203845d08c6102c00980a900c203dc022829d1ff604f40438123085d004e004862f0c620e3c384870300260ab40a2803c802718bc318838f0286001c32e800908c61174381870f263e015404a808f25e2004c0a9809c800f0a6c003829c801300242c193b4801318bc318838f0e121c0c050804f00ba062447388d3001211cc04688ba80bb1c24381805b0312234a028c6b7051d00060288000807b017401e40b981ca000205bc151000102d60aa8000815f0564000403580ba00d2054c05d056d028e0628000813f0fb4000409d81ce000204cc2970001025e02e81de812b05a40004093852a0002048c05d21d9023e4748000811b017417e4089a5b20002041c05d1189020602e876880f71cfc00040718eea0002036c05d091901a602e836e80c301748cd405f9b0e000202ac1e3000101267338000808f01746df403f812e0002019c0e9000100be02e855e804312d400040199bf21972007c001001e06cc017811e801f00040d9802f001e006407184b51a890066000802f24f645fc651400f836600bc0b08001096a003c610800d1bf2006c66d92ab053a01a4636400f8002038c25a8d450002197405084b5001e04b408086911842003438e83f7000e34f414e860b1155003e000865d02661f8a003c16d0041000602f8001000e23ec0f3400781420f34003800f0031001e019800103ce001c774887b0eee011c7318a4e806700040f380071dd221ec3bb803f0066027c3618e630002079c36584ab14ca03ac522403f807e00040f380071dd221ec3bb8e63148500fe00081e7000e3ba443c83d91d1200ce03a803e800f011c57080491552038c5778007143e18d454b808906f60262003c0491552038c57783ab008e2b8400081e702ea051c04f8a9714da1b2c0758a3b00660cfc0034049808e2b8400081e7074a01242068a1f0ade051c3618a970fd21fac365887d0f3205e407e80cf0642305c0718aee809301d451d812b01c62bbc19b804715c20f342cc813306ea19741bd8265152d011e00081e70032494c3d0887b1dd21e643f5837f01c6040c5774019803200fe00081e7143e3ba443d87771cc6281a00cc0e30032011c1d5803e808f00040f384ab15b500665778019007f000408581e680330f3400c4021a322006a00cc07500a9004631f86828013125404180a48003038c050800100220024577801900ea08a45104019811e0006008807501460f3400c800101420eac008816f001200844578adb142e26145328549151e0094550919100f60a6c036814d0d123e3a012c3cd0d860abc3f5859101c21972010c0a30a7e22243bb9385143e0dfc8b240198142028c1d58011001201d4203803f0a7e008444480190eee011c0128061152d011e051838122c900fe56d8229142d008600480a3014200442038075075614fc90c888111121e648ba87770042191c01f8e6f01a61d84038804709a20474167820e807f1abc365925b11e5008600480a3080e004403a8ebf092a016c300870b03761c2404680950042031c07e8321010202ec1bf8176802302a405183cd00aa004456e8a3d0b2e00fc05180090b2e08ac31a8aaa807f2a6402e80a300120f3401288190fd219748b79245031e2aac09386f1256d004600480a3002200fc1be921914660264547403f807e006c0a680b506760ff4514403f9256289404c8a5a8023028c746801104ca)))) (q (q (ReplayFast.packedGroup 4 0x261cb80eb108a1b2c6c740018006018c003800107560dfc03d810313821fa43f5887d0f32494c6bc80a110ea059c6bf865d087643fc0e4859101361b542f086490e72182435c400187560dfc03d800102060cdc33587eb103619743cc91751af2015c0508d7e800f018c03a80050142001c0718d9d19f2017c1cb8d8100123494037800d189100261d28785066e120c3f587ed1b221e4c11480e1016a1972003d0d50ae2001a002c0050016002410984390b7d002e01f800a80130024005c0e3190d0026024800781c63672002c3ab014200140038071106a15c42b581670fd633dc6c787990d96027c7398098800f0eac0028c8518be4e1410787eb01c21e649298c7e800b17cc270803f1909000e0b081b3001e001c04c8003001200440028013090a123c204845f001602840b6804f003e005c213809703a6009c01d80350c7a1c4406a808b0396037c13a81150125005e00e864701c605b402783cd0cba47748ed91df0b8e0ca400684d9005e005c00d8e58803f121424784090816117c00580a102da013c098801f012202aa009c0030012001400880a1009e0f3400992f10162122445d865101023b82009c11100ce002c05080a50aaa11d400f8023005203f40098ee10a72171c2dd804a8027191c05080e3084e025c03588e70da6) (ReplayFast.packedGroup 3 0x1ba002c075165e001c005807507ee0012003c07501c62dac0318b3d066e457c3f487eb10fa1f5460b865d000e2cbc1508b2f06f60024005cb6306a602845b4400984920262003cdf9000b00345854001800601d4031837f000e00040508009000a1c4c3f5879924a6002c6918d8f066e19ac32e86c10131002e38987eb01da0dfc08187eb0f32494c68e822f066e19ac00c800c800b0014005854912de335419b8025103633c2005c0a1009a0dfc0b78d2319ee0cdc3358105103619741168d8f099a1abc041807d0e5d002600280a1000e0dfc08187eb0f32494c004800b0a92363c1fb800d188d002e67b80ed19e1)) (q (ReplayFast.packedGroup 2 0x140508d3d1a863df466d8df9001a3082002c0050dfa1f42002c7d101fe03743858709018d0006010800300ea000400280e316d60eac05082e2800b01d4031816f01c62dac1d580070786001410982df16d219741c093850b22026c3f483ef0da621f459289110e7201dc0c9866f053a2c2c146800d06be) (q (ReplayFast.packedGroup 1 0x197400380e3014235146a1838d0452012469e8c6d0a7a3df400a8d0912aa336a003c06300ea001c5a34005968e0014003cd3b00be02846a14005968e) (ReplayFast.packedGroup 0 0x400180210132018c03a8b47000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32494 : (runProg 6 (evenMask 217) (s32494,get4 s32494 0) p32494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h67 h72 h76 h80 h84 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7082,(R u1 Z3 1)⟩,⟨Z998,Z4708,Z998,Z998⟩,⟨Z1735,(R (R Z5332 u84 84) u103 103),Z1735,Z1735⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3882,Z7343,(R u65 Z221 65)⟩,⟨Z1191,(R Z4821 u72 72),Z1191,Z1191⟩,⟨(R u40 Z1940 40),(R Z5482 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2831,Z6394,Z2831,Z2831⟩⟩,⟨⟨Z466,Z4211,Z7618,Z466⟩,⟨Z1381,(R Z5073 u84 84),Z1381,Z1381⟩,⟨Z2189,Z5638,Z2189,Z2189⟩,⟨(R u124 Z3082 124),Z6556,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4471,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1504 29),(R Z5193 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R Z5795 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3372,Z6815,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7118,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R Z4767 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1787,(R (R Z5365 u84 84) u103 103),Z1787,Z1787⟩,⟨(R u113 Z2614 113),Z6180,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,(R Z4006 u72 72),(R Z7501 u24 24),Z269⟩,⟨(R u29 Z1255 29),(R (R Z4841 u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z1987 40),Z5531,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u113 Z2921 113),Z6440,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4278 u84 84),(R (R Z7668 u24 24) u108 108),(R Z508 u76 76)⟩,⟨Z1406,Z5103,Z1406,Z1406⟩,⟨(R Z2240 u108 108),(R Z5682 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3158,Z6654,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z813 80),Z4526,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),Z5221,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z5845,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3458,Z6836,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R Z7220 u108 108),(R u65 Z63 65)⟩,⟨Z1133,(R (R Z4785 u72 72) u84 84),Z1133,Z1133⟩,⟨(R u40 Z1825 40),(R (R Z5390 u84 84) u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2720 113),Z6240,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z302,(R Z4031 u72 72),Z7520,Z302⟩,⟨Z1328,(R Z4861 u72 72),Z1328,Z1328⟩,⟨(R u40 Z2048 40),(R Z5565 u103 103),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2979,(R Z6476 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R Z4338 u103 103),Z7719,(R (R Z562 u67 67) u76 76)⟩,⟨(R Z1435 u60 60),Z5133,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2312 45),(R Z5727 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3244 128),Z6720,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z883,(R Z4589 u103 103),Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5260 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z5974,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,Z6890,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3850,Z7309,(R u1 Z102 1)⟩,⟨Z1165,(R Z4803 u72 72),Z1165,Z1165⟩,⟨Z1854,Z5438,Z1854,Z1854⟩,⟨Z2780,(R Z6356 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),(R Z4158 u103 103),Z7562,(R (R Z352 u67 67) u103 103)⟩,⟨Z1354,(R Z4887 u72 72),Z1354,Z1354⟩,⟨Z2152,Z5607,Z2152,Z2152⟩,⟨(R u124 Z3026 124),Z6514,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4404,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1487 93),Z5160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z5761 u103 103),Z2329,Z2329⟩,⟨Z3319,Z6773,Z3319,Z3319⟩⟩,⟨⟨Z953,(R Z4632 u103 103),Z953,Z953⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5290 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2527 49),Z6008,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,Z6960,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z7086,(R u1 Z8 1)⟩,⟨Z1005,(R Z4753 u72 72),Z1005,Z1005⟩,⟨Z1750,(R Z5342 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6114,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,Z7351,(R u65 Z233 65)⟩,⟨Z1196,(R Z4827 u72 72),Z1196,Z1196⟩,⟨Z1960,Z5489,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6403 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4226,(R Z7634 u24 24),(R u12 Z475 12)⟩,⟨Z1385,(R Z5079 u84 84),Z1385,Z1385⟩,⟨Z2209,(R Z5655 u103 103),Z2209,Z2209⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6584,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z724,Z4486,Z724,Z724⟩,⟨(R u29 Z1508 29),(R Z5197 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z5810,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3382,(R (R Z6822 u24 24) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7177,Z35⟩,⟨Z1114,(R Z4771 u72 72),Z1114,Z1114⟩,⟨(R Z1812 u103 103),(R (R Z5374 u84 84) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6190,Z2628,Z2628⟩⟩,⟨⟨Z283,(R Z4013 u72 72),(R Z7506 u24 24),Z283⟩,⟨(R u93 Z1292 93),(R Z4847 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2032 40),Z5540,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2934 113),(R Z6451 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4292 u84 84),(R Z7674 u24 24),(R u12 Z513 12)⟩,⟨Z1410,Z5113,Z1410,Z1410⟩,⟨(R u12 Z2249 12),Z5691,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3182 u64 64),Z6668,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4534,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1556 29),Z5233,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5856,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3464,(R Z6849 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R Z7234 u24 24),(R u65 Z67 65)⟩,⟨Z1137,(R (R Z4789 u72 72) u84 84),Z1137,Z1137⟩,⟨(R u40 Z1829 40),(R (R Z5396 u84 84) u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 Z2736 56),Z6252,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z310,(R Z4044 u72 72),Z7527,Z310⟩,⟨Z1336,(R Z4867 u72 72),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5575,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R Z6484 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4349,Z7735,(R u12 Z568 12)⟩,⟨(R u124 Z1452 124),Z5141,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z5736,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3293 128),(R Z6741 u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z907,Z4594,Z907,Z907⟩,⟨(R u93 Z1594 93),(R Z5269 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),(R Z5981 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z6921,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3861,Z7314,(R u12 Z155 12)⟩,⟨(R Z1172 u24 24),(R Z4807 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1867 u104 104),Z5448,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2784 u120 120),Z6364,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u40 Z366 40),Z4166,(R (R Z7571 u24 24) u108 108),(R u40 Z366 40)⟩,⟨Z1358,(R Z4893 u72 72),Z1358,Z1358⟩,⟨Z2170,Z5611,Z2170,Z2170⟩,⟨(R u124 Z3031 124),Z6522,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4427,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5170 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R Z5767 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3326,Z6795,Z3326,Z3326⟩⟩,⟨⟨Z959,(R Z4646 u103 103),Z959,Z959⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5297,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2531 49),Z6016,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3614,(R Z6977 u24 24),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,Z7092,(R u1 Z16 1)⟩,⟨Z1042,(R Z4757 u72 72),Z1042,Z1042⟩,⟨Z1756,(R Z5351 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R Z6124 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,(R Z3980 u72 72),Z7490,Z255⟩,⟨Z1200,(R Z4831 u72 72),Z1200,Z1200⟩,⟨(R Z1971 u104 104),Z5498,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 (R u40 Z2843 40) 56),Z6416,(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩,⟨⟨Z492,Z4250,(R Z7639 u24 24),Z492⟩,⟨Z1392,Z5090,Z1392,Z1392⟩,⟨Z2230,(R Z5664 u103 103),Z2230,Z2230⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6630 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4496,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5207 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R Z5822 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3433,(R Z6826 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7205,(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),(R Z4775 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5380 u84 84),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u124 Z2668 124),(R Z6208 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z293,(R (R Z4018 u72 72) u103 103),(R Z7510 u24 24),Z293⟩,⟨Z1307,(R (R Z4851 u72 72) u103 103),Z1307,Z1307⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5549,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z2953,(R Z6458 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z524,(R Z4310 u84 84),(R Z7682 u24 24),Z524⟩,⟨Z1414,Z5120,Z1414,Z1414⟩,⟨(R u12 Z2260 12),Z5707,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3211,Z6680,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5246,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z5935,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3493,(R Z6864 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7244,(R u65 Z71 65)⟩,⟨Z1143,(R (R Z4793 u72 72) u84 84),Z1143,Z1143⟩,⟨Z1833,(R Z5410 u84 84),Z1833,Z1833⟩,⟨(R u56 Z2750 56),Z6274,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z323,Z4134,Z7536,Z323⟩,⟨Z1344,(R Z4874 u72 72),Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z5586,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R Z6488 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z575 12),Z4362,(R Z7776 u108 108),(R u12 Z575 12)⟩,⟨(R u29 Z1470 29),Z5148,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z5745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3300 128),(R Z6757 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z929,Z4602,Z929,Z929⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5277 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z5988,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,Z6949,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z164,Z3874,Z7326,Z164⟩,⟨Z1180,(R Z4813 u72 72),Z1180,Z1180⟩,⟨Z1894,Z5464,Z1894,Z1894⟩,⟨(R u56 Z2789 56),(R Z6376 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4182,(R Z7576 u24 24),(R u65 Z440 65)⟩,⟨Z1367,Z5058,Z1367,Z1367⟩,⟨Z2181,(R Z5625 u103 103),Z2181,Z2181⟩,⟨(R u124 Z3035 124),Z6536,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5176,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z5777,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,Z6801,Z3333,Z3333⟩⟩,⟨⟨(R (R Z983 u67 67) u84 84),Z4671,(R (R Z983 u67 67) u84 84),(R (R Z983 u67 67) u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5306,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6024,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,(R Z6985 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R (R Z7111 u24 24) u108 108),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z4761 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,(R (R Z5355 u84 84) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2604 113),Z6150,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,(R (R Z3987 u72 72) u84 84),Z7495,Z262⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4837 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1975,Z5522,Z1975,Z1975⟩,⟨Z2893,Z6430,Z2893,Z2893⟩⟩,⟨⟨Z504,(R Z4270 u84 84),(R Z7648 u24 24),Z504⟩,⟨Z1400,(R Z5094 u103 103),Z1400,Z1400⟩,⟨(R Z2236 u108 108),(R Z5672 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6638 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z759 80),Z4518,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R Z5214 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),(R Z5830 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,(R Z6832 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,Z7211,(R u1 Z43 1)⟩,⟨Z1125,(R Z4779 u72 72),Z1125,Z1125⟩,⟨Z1821,(R Z5384 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6218,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4023 u72 72),Z7516,(R Z297 u72 72)⟩,⟨Z1321,(R Z4857 u72 72),Z1321,Z1321⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5559 u103 103),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R Z2970 u60 60),(R Z6470 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z554,Z4327,(R Z7712 u108 108),Z554⟩,⟨(R u12 Z1421 12),Z5127,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2301 45),Z5716,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3235 u64 64),Z6694,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4559 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5256,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z5958,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z6872,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R Z7274 u108 108),(R u1 Z92 1)⟩,⟨Z1147,(R Z4799 u72 72),Z1147,Z1147⟩,⟨(R u40 Z1837 40),Z5426,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2770,Z6288,Z2770,Z2770⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),Z4147,Z7552,(R (R Z347 u67 67) u72 72)⟩,⟨Z1349,(R (R Z4878 u72 72) u103 103),Z1349,Z1349⟩,⟨Z2133,Z5597,Z2133,Z2133⟩,⟨Z3016,(R Z6506 u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z585 12),(R Z4390 u103 103),Z7835,(R u12 Z585 12)⟩,⟨(R u29 Z1483 29),Z5156,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z5754,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6765,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4625 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5284,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z5996,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z6955,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3878,(R (R Z7336 u24 24) u108 108),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1184,(R Z4817 u72 72),Z1184,Z1184⟩,⟨(R Z1920 u103 103),(R Z5473 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2797 56),Z6386,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4198,Z7583,(R u65 Z452 65)⟩,⟨Z1374,Z5067,Z1374,Z1374⟩,⟨(R Z2185 u108 108),(R Z5631 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,Z6548,Z3044,Z3044⟩⟩,⟨⟨(R Z694 u16 16),Z4462,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z5182,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R Z5789 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z6808,Z3351,Z3351⟩⟩,⟨⟨Z991,Z4691,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5319 u84 84) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6054 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,Z7029,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7083 u24 24),(R u1 Z4 1)⟩,⟨Z999,Z4730,Z999,Z999⟩,⟨Z1736,(R Z5335 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6084,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,Z7344,(R u65 Z226 65)⟩,⟨Z1193,(R Z4824 u72 72),Z1193,Z1193⟩,⟨Z1943,(R Z5483 u103 103),Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u120 120),Z6396,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z470 12),Z4214,Z7621,(R u12 Z470 12)⟩,⟨Z1382,(R Z5076 u84 84),Z1382,Z1382⟩,⟨Z2197,Z5642,Z2197,Z2197⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6576 u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4478,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1505 29),(R Z5194 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z5797,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3373,(R Z6818 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7154 u108 108),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),(R (R Z4768 u72 72) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1788,(R Z5368 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z6184,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,(R Z4007 u72 72),(R Z7502 u24 24),Z270⟩,⟨(R u93 Z1281 93),(R Z4842 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1990,(R Z5534 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2927 113),Z6444,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4280 u84 84),(R (R Z7669 u24 24) u108 108),(R Z509 u76 76)⟩,⟨Z1407,Z5105,Z1407,Z1407⟩,⟨Z2241,(R Z5685 u103 103),Z2241,Z2241⟩,⟨(R Z3179 u64 64),Z6656,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4527,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,Z5225,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z5846,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,Z6839,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R Z7227 u24 24),(R u65 Z64 65)⟩,⟨Z1134,(R (R Z4786 u72 72) u84 84),Z1134,Z1134⟩,⟨Z1826,(R (R Z5391 u84 84) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2726 113),Z6244,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z305,(R Z4032 u72 72),Z7522,Z305⟩,⟨Z1330,(R Z4862 u72 72),Z1330,Z1330⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5567,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u124 Z2984 124),(R Z6478 u24 24),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4342,Z7723,(R (R Z563 u67 67) u76 76)⟩,⟨Z1440,Z5136,Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z5730 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3246 128),(R Z6724 u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z894,(R Z4590 u103 103),Z894,Z894⟩,⟨(R u93 Z1591 93),Z5261,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z5976,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3524,Z6903,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,Z7310,(R u1 Z103 1)⟩,⟨Z1167,(R Z4804 u72 72),Z1167,Z1167⟩,⟨Z1860,Z5441,Z1860,Z1860⟩,⟨(R Z2781 u120 120),Z6358,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z354,(R Z4159 u103 103),(R Z7567 u24 24),Z354⟩,⟨Z1355,(R Z4888 u72 72),Z1355,Z1355⟩,⟨Z2156,Z5608,Z2156,Z2156⟩,⟨(R u124 Z3028 124),Z6516,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨(R u93 Z1488 93),(R Z5165 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R Z5762 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,Z6777,Z3320,Z3320⟩⟩,⟨⟨Z954,(R Z4642 u103 103),Z954,Z954⟩,⟨(R u80 Z1649 80),(R Z5291 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2528 49),Z6010,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R Z6971 u24 24),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R Z7088 u108 108),(R u1 Z11 1)⟩,⟨Z1009,(R Z4754 u72 72),Z1009,Z1009⟩,⟨Z1751,(R Z5343 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6116,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3935,(R Z7379 u108 108),Z244⟩,⟨Z1197,(R Z4828 u72 72),Z1197,Z1197⟩,⟨Z1967,Z5493,Z1967,Z1967⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6404 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4230,(R (R Z7636 u24 24) u108 108),Z478⟩,⟨Z1386,(R (R Z5080 u84 84) u103 103),Z1386,Z1386⟩,⟨Z2211,Z5656,Z2211,Z2211⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6588,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4490,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5198 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),(R Z5817 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3384,(R Z6823 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R Z7181 u108 108),(R u1 Z36 1)⟩,⟨(R Z1116 u24 24),(R Z4772 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5375 u84 84),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u56 Z2647 56),Z6192,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z290,(R Z4014 u72 72),(R Z7507 u24 24),Z290⟩,⟨(R u93 Z1293 93),(R Z4848 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5542,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u113 Z2939 113),(R Z6452 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4294 u84 84),(R Z7675 u24 24),(R u12 Z518 12)⟩,⟨Z1411,Z5114,Z1411,Z1411⟩,⟨(R u12 Z2251 12),Z5697,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3183,Z6674,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4536,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1557 29),Z5234,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5862,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3465,Z6850,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,(R Z7235 u24 24),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z4790 u72 72) u84 84),Z1139,Z1139⟩,⟨(R u40 Z1830 40),(R Z5397 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u56 Z2745 56),Z6256,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z320,(R Z4046 u72 72),Z7529,Z320⟩,⟨Z1341,(R (R Z4868 u72 72) u103 103),Z1341,Z1341⟩,⟨Z2107,Z5576,Z2107,Z2107⟩,⟨(R u124 Z2988 124),(R Z6485 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4350,(R Z7748 u108 108),(R u12 Z569 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5143,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2317 109),Z5737,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3294 128),Z6748,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z908,Z4595,Z908,Z908⟩,⟨(R u93 Z1595 93),Z5272,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),(R Z5982 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,Z6946,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3866,Z7316,(R u12 Z158 12)⟩,⟨(R Z1173 u24 24),(R Z4808 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1868 u108 108),Z5449,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2785,Z6366,Z2785,Z2785⟩⟩,⟨⟨Z406,Z4167,(R Z7572 u24 24),Z406⟩,⟨Z1359,(R Z4896 u72 72),Z1359,Z1359⟩,⟨Z2171,Z5612,Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z6524,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4430,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5171 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z5769,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3327,Z6796,Z3327,Z3327⟩⟩,⟨⟨Z960,(R Z4647 u103 103),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5301,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6018,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3615,(R Z6978 u24 24),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7093,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z4758 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,(R Z5352 u84 84),Z1759,Z1759⟩,⟨(R u49 Z2591 49),Z6128,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z258,(R Z3982 u72 72),Z7491,Z258⟩,⟨Z1229,(R Z4832 u72 72),Z1229,Z1229⟩,⟨(R Z1972 u104 104),Z5501,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 (R u40 Z2846 40) 56),(R Z6424 u108 108),(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩,⟨⟨Z495,Z4251,(R Z7640 u24 24),Z495⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨Z2232,Z5667,Z2232,Z2232⟩,⟨Z3105,(R Z6632 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z755 80),Z4506,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1529 93),Z5208,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R Z5823 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,(R Z6827 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7206,(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),(R (R Z4776 u72 72) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,(R Z5381 u84 84),Z1818,Z1818⟩,⟨(R (R Z2677 u84 84) u120 120),Z6212,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4019 u72 72) u103 103),Z7512,(R Z294 u72 72)⟩,⟨Z1309,(R Z4852 u72 72),Z1309,Z1309⟩,⟨(R u40 Z2039 40),(R Z5551 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2964,(R Z6460 u24 24),Z2964,Z2964⟩⟩,⟨⟨Z531,Z4318,(R Z7690 u108 108),Z531⟩,⟨(R u12 Z1416 12),Z5121,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2263 u60 60),Z5708,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3232 u64 64),Z6682,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4551,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5247,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z5938,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3495,(R Z6865 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3827,(R Z7250 u108 108),Z87⟩,⟨Z1144,(R (R Z4794 u72 72) u84 84),Z1144,Z1144⟩,⟨Z1834,(R Z5411 u84 84),Z1834,Z1834⟩,⟨Z2754,Z6276,Z2754,Z2754⟩⟩,⟨⟨Z324,Z4138,(R Z7546 u108 108),Z324⟩,⟨Z1345,(R Z4875 u72 72),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5587,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6494,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),Z4366,Z7789,(R u12 Z579 12)⟩,⟨(R u29 Z1473 29),(R Z5149 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z5746,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6758,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4604,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5279,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z5990,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z6950,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z3875,Z7330,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1181,(R Z4814 u72 72),Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R Z5465 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2792 56),Z6378,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,Z7578,(R u65 Z441 65)⟩,⟨Z1368,Z5059,Z1368,Z1368⟩,⟨Z2182,(R Z5626 u103 103),Z2182,Z2182⟩,⟨Z3037,(R Z6542 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4446,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5177,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z5778,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z6803,Z3335,Z3335⟩⟩,⟨⟨(R (R Z985 u67 67) u84 84),Z4676,(R (R Z985 u67 67) u84 84),(R (R Z985 u67 67) u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6036,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,(R Z6994 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7112 u24 24),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z4762 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5358 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2605 113),Z6152,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,(R Z3998 u72 72),Z7496,Z263⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4838 u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z1976 u104 104),Z5525,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,(R Z4274 u84 84),(R (R Z7653 u24 24) u108 108),Z505⟩,⟨Z1401,Z5097,Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z5675,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6640 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,Z4519,Z776,Z776⟩,⟨(R u93 Z1533 93),Z5216,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z5831 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,Z6833,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,Z7213,(R u1 Z44 1)⟩,⟨Z1127,(R Z4782 u72 72),Z1127,Z1127⟩,⟨Z1822,(R Z5385 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z6220,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,(R Z4026 u72 72),Z7517,Z298⟩,⟨Z1322,(R Z4858 u72 72),Z1322,Z1322⟩,⟨(R u40 Z2045 40),(R Z5560 u103 103),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u124 Z2973 124),(R Z6472 u24 24),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z557,Z4330,(R Z7714 u108 108),Z557⟩,⟨(R u12 Z1425 12),Z5128,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2302 45),(R Z5717 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3237,Z6696,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5257,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z5960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,Z6876,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,Z7285,(R u1 Z99 1)⟩,⟨Z1148,(R Z4800 u72 72),Z1148,Z1148⟩,⟨Z1838,Z5433,Z1838,Z1838⟩,⟨Z2777,Z6350,Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),Z4150,Z7553,(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨Z1350,(R (R Z4881 u72 72) u103 103),Z1350,Z1350⟩,⟨Z2136,(R Z5600 u103 103),Z2136,Z2136⟩,⟨Z3017,(R Z6508 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4394,Z7844,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5157 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z5756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z6767 u24 24),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z934,(R Z4627 u103 103),Z934,Z934⟩,⟨(R u80 Z1640 80),(R Z5285 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2524 49),(R Z6002 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,Z6956,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z3879,(R Z7338 u24 24),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1186,(R (R Z4818 u72 72) u103 103),Z1186,Z1186⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨Z2802,Z6388,Z2802,Z2802⟩⟩,⟨⟨Z455,Z4202,Z7584,Z455⟩,⟨Z1375,Z5068,Z1375,Z1375⟩,⟨(R Z2186 u108 108),Z5632,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,Z6550,Z3051,Z3051⟩⟩,⟨⟨(R Z695 u16 16),Z4466,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5185,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z5790 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,(R Z6811 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z992,Z4702,Z992,Z992⟩,⟨Z1712,(R Z5322 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6056 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,Z7039,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7084,(R u1 Z5 1)⟩,⟨Z1003,Z4731,Z1003,Z1003⟩,⟨Z1737,(R Z5340 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6088,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7346 u108 108),(R u65 Z227 65)⟩,⟨Z1194,(R Z4825 u72 72),Z1194,Z1194⟩,⟨Z1956,(R Z5486 u103 103),Z1956,Z1956⟩,⟨(R Z2835 u120 120),(R Z6401 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4222 u103 103),Z7625,(R u12 Z471 12)⟩,⟨Z1383,(R Z5077 u84 84),Z1383,Z1383⟩,⟨Z2198,Z5646,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6580,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4482 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1506 29),(R Z5195 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z5806,Z2382,Z2382⟩,⟨Z3375,(R Z6819 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7165,(R u65 Z32 65)⟩,⟨Z1091,(R Z4769 u72 72),Z1091,Z1091⟩,⟨Z1789,(R Z5372 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6186 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,(R Z4011 u72 72),(R Z7503 u24 24),Z281⟩,⟨(R u93 Z1286 93),(R Z4843 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R Z6449 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4282 u84 84) u103 103),(R (R Z7671 u24 24) u108 108),(R Z511 u76 76)⟩,⟨Z1408,(R Z5107 u103 103),Z1408,Z1408⟩,⟨Z2243,(R Z5686 u103 103),Z2243,Z2243⟩,⟨(R Z3180 u64 64),Z6660,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4530,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),Z5229,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z5852,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3462,(R Z6841 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R (R Z7231 u24 24) u108 108),(R u65 Z65 65)⟩,⟨Z1135,(R (R Z4787 u72 72) u84 84),Z1135,Z1135⟩,⟨Z1827,(R (R Z5392 u84 84) u103 103),Z1827,Z1827⟩,⟨Z2731,(R Z6246 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z308,(R Z4042 u72 72),(R Z7524 u108 108),Z308⟩,⟨Z1333,(R Z4863 u72 72),Z1333,Z1333⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5570,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u124 Z2985 124),(R Z6480 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z564 u67 67),Z4343,Z7725,(R Z564 u67 67)⟩,⟨(R u124 Z1443 124),Z5138,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),(R Z5731 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,(R Z6736 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z905,(R Z4592 u103 103),Z905,Z905⟩,⟨(R u93 Z1592 93),Z5267,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z5978,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z6918,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,Z7311,(R u1 Z104 1)⟩,⟨(R Z1169 u24 24),(R (R Z4805 u72 72) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5444,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2782 u120 120),Z6360,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4160 u103 103),(R Z7568 u24 24),(R u40 Z357 40)⟩,⟨Z1356,(R Z4889 u72 72),Z1356,Z1356⟩,⟨Z2158,(R Z5609 u103 103),Z2158,Z2158⟩,⟨(R u124 Z3029 124),Z6518,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4422,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5166 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z5763 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3321,Z6793,Z3321,Z3321⟩⟩,⟨⟨Z957,(R Z4643 u103 103),Z957,Z957⟩,⟨(R u128 Z1650 128),Z5293,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2529 49),Z6012,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3596,(R (R Z6975 u24 24) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7089,(R u1 Z12 1)⟩,⟨(R Z1010 u24 24),(R Z4755 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1754,(R (R Z5344 u84 84) u103 103),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,(R Z3978 u72 72),Z7390,Z247⟩,⟨Z1198,(R Z4829 u72 72),Z1198,Z1198⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨(R Z2839 u103 103),Z6406,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z484,Z4236,(R Z7637 u24 24),Z484⟩,⟨Z1388,(R Z5083 u84 84),Z1388,Z1388⟩,⟨Z2212,Z5658,Z2212,Z2212⟩,⟨(R u124 Z3093 124),Z6592,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4492,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),(R Z5818 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3385,(R Z6824 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7203 u24 24),(R u1 Z37 1)⟩,⟨(R Z1117 u24 24),(R Z4773 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5376 u84 84),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2652 u60 60),Z6196,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z291,(R Z4016 u72 72),(R Z7508 u24 24),Z291⟩,⟨(R u93 Z1299 93),(R Z4849 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2034 40),(R Z5543 u103 103),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2942,(R Z6454 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z519 12),(R Z4296 u84 84),(R Z7678 u24 24),(R u12 Z519 12)⟩,⟨Z1412,Z5116,Z1412,Z1412⟩,⟨(R u12 Z2255 12),Z5700,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 Z3195 128),Z6676,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4546,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),Z5235,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z5868,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z6852,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R Z7241 u108 108),(R u65 Z69 65)⟩,⟨Z1140,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1140,Z1140⟩,⟨(R u40 Z1831 40),(R Z5398 u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 Z2748 56),Z6260,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z321,(R Z4047 u72 72),(R Z7532 u108 108),Z321⟩,⟨Z1342,(R Z4869 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z5579,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,(R Z6486 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z573 12),Z4351,(R Z7749 u108 108),(R u12 Z573 12)⟩,⟨(R u29 Z1468 29),Z5146,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5738,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6752 u24 24),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z926,Z4596,Z926,Z926⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z5984 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R Z6947 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3868,Z7318,(R u12 Z159 12)⟩,⟨Z1175,(R Z4811 u72 72),Z1175,Z1175⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5456 u103 103),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2786 u120 120),Z6368,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4170,(R Z7573 u24 24),(R u1 Z408 1)⟩,⟨Z1360,(R Z4897 u72 72),Z1360,Z1360⟩,⟨Z2179,Z5615,Z2179,Z2179⟩,⟨(R u124 Z3033 124),Z6526,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4434,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5172,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z5773,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,(R Z6799 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z962,Z4666,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5302,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6020,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3616,(R Z6979 u24 24),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R Z7107 u24 24),(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),(R Z4759 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1760,(R Z5353 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2602 113),(R Z6144 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z259,(R Z3983 u72 72),Z7492,Z259⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4833 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1973 u104 104),Z5502,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 (R u40 Z2852 40) 56),Z6426,(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩,⟨⟨Z502,(R Z4254 u84 84),(R Z7641 u24 24),Z502⟩,⟨Z1395,Z5092,Z1395,Z1395⟩,⟨Z2233,Z5670,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6634 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z756 80),Z4510,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1530 93),Z5210,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2396 45),(R Z5826 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3437,Z6829,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R Z7208 u108 108),(R u1 Z41 1)⟩,⟨Z1122,(R Z4777 u72 72),Z1122,Z1122⟩,⟨(R u40 Z1819 40),(R (R Z5382 u84 84) u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2681,Z6214,Z2681,Z2681⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4020 u72 72) u103 103),Z7513,(R Z295 u72 72)⟩,⟨Z1316,(R Z4853 u72 72),Z1316,Z1316⟩,⟨(R u56 (R u40 Z2040 40) 56),Z5553,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨Z2965,(R (R Z6466 u24 24) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z550,Z4322,(R Z7698 u108 108),Z550⟩,⟨Z1418,Z5122,Z1418,Z1418⟩,⟨(R u45 Z2297 45),(R Z5709 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3233 u64 64),Z6684,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4553,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5248,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),Z5946,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,Z6869,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R Z7258 u108 108),(R u1 Z89 1)⟩,⟨Z1145,(R (R Z4797 u72 72) u84 84),Z1145,Z1145⟩,⟨(R u40 Z1835 40),Z5419,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2768,Z6278,Z2768,Z2768⟩⟩,⟨⟨Z325,Z4142,(R Z7548 u108 108),Z325⟩,⟨Z1347,(R (R Z4876 u72 72) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z5590 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,Z6496,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z580 12),Z4370,(R Z7818 u108 108),(R u12 Z580 12)⟩,⟨(R u29 Z1474 29),Z5152,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z5752,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6760,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4619,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5280,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z5992,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R Z6952 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3876,(R Z7332 u24 24),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1182,(R Z4815 u72 72),Z1182,Z1182⟩,⟨(R u109 Z1906 109),Z5468,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2795 56),Z6380,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4187,(R Z7581 u108 108),(R u65 Z446 65)⟩,⟨Z1369,Z5061,Z1369,Z1369⟩,⟨(R Z2183 u108 108),(R Z5627 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3041,(R Z6544 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨(R u93 Z1497 93),Z5178,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z5781,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R Z6806 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R (R Z986 u67 67) u84 84),Z4686,(R (R Z986 u67 67) u84 84),(R (R Z986 u67 67) u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5317 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6040,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R Z7002 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7113 u24 24),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z4763 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R Z5363 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6156,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,(R Z4002 u72 72),Z7497,Z265⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4839 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u40 Z1983 40),Z5527,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2901 49),Z6434,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4275 u84 84),(R Z7658 u24 24),(R Z506 u76 76)⟩,⟨Z1403,Z5100,Z1403,Z1403⟩,⟨(R Z2238 u108 108),(R Z5680 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6644 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4522 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),Z5217,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),(R Z5837 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,Z6834,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R Z7215 u24 24),(R u1 Z45 1)⟩,⟨Z1128,(R Z4783 u72 72),Z1128,Z1128⟩,⟨(R u40 Z1823 40),(R Z5388 u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2714 113),Z6224,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4027 u72 72),Z7518,(R Z299 u72 72)⟩,⟨Z1323,(R Z4859 u72 72),Z1323,Z1323⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z5561 u103 103),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u124 Z2975 124),(R Z6473 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z4334,(R Z7716 u108 108),(R (R Z559 u67 67) u76 76)⟩,⟨(R u12 Z1427 12),(R Z5130 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2304 45),(R Z5725 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u128 Z3242 128),Z6704,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5258,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z5962,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,Z7307,(R u1 Z100 1)⟩,⟨Z1160,(R Z4801 u72 72),Z1160,Z1160⟩,⟨Z1847,Z5434,Z1847,Z1847⟩,⟨Z2778,Z6352,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),Z4154,Z7555,(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨Z1352,(R (R Z4882 u72 72) u103 103),Z1352,Z1352⟩,⟨Z2150,Z5601,Z2150,Z2150⟩,⟨Z3018,Z6510,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4398,Z7846,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5158,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z5759,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z6768,Z3317,Z3317⟩⟩,⟨⟨Z936,(R Z4630 u103 103),Z936,Z936⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5286 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2525 49),(R Z6004 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z6957,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3880,(R Z7339 u24 24),Z194⟩,⟨Z1187,(R Z4819 u72 72),Z1187,Z1187⟩,⟨(R u40 Z1936 40),Z5476,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2807,Z6390,Z2807,Z2807⟩⟩,⟨⟨Z459,Z4206,Z7585,Z459⟩,⟨Z1376,Z5071,Z1376,Z1376⟩,⟨Z2187,Z5633,Z2187,Z2187⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6552,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4467,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),Z5186,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z5791 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3357,Z6812,Z3357,Z3357⟩⟩,⟨⟨Z993,Z4704,Z993,Z993⟩,⟨Z1730,(R Z5325 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2558 113),Z6060,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3637,(R Z7041 u24 24),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7085,(R u1 Z7 1)⟩,⟨Z1004,(R (R Z4752 u72 72) u84 84),Z1004,Z1004⟩,⟨Z1749,(R Z5341 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6092,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7347,(R u65 Z232 65)⟩,⟨Z1195,(R Z4826 u72 72),Z1195,Z1195⟩,⟨Z1957,(R Z5487 u103 103),Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6402 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4223 u103 103),(R Z7633 u24 24),(R u12 Z472 12)⟩,⟨Z1384,(R Z5078 u84 84),Z1384,Z1384⟩,⟨Z2199,Z5653,Z2199,Z2199⟩,⟨(R u124 Z3087 124),Z6582,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z722,Z4485,Z722,Z722⟩,⟨(R u29 Z1507 29),(R Z5196 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z5809,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3380,(R Z6820 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3733,(R Z7176 u24 24),(R (R u65 Z34 65) u67 67)⟩,⟨Z1095,(R Z4770 u72 72),Z1095,Z1095⟩,⟨Z1799,(R Z5373 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R Z6188 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,(R Z4012 u72 72),(R (R Z7505 u24 24) u108 108),Z282⟩,⟨(R u93 Z1287 93),(R Z4844 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1997,Z5537,Z1997,Z1997⟩,⟨(R u113 Z2933 113),(R Z6450 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,(R Z4288 u84 84),(R Z7673 u24 24),Z512⟩,⟨Z1409,Z5110,Z1409,Z1409⟩,⟨(R u12 Z2246 12),Z5688,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3181 u64 64),Z6664,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4531,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),Z5230,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z5855,Z2435,Z2435⟩,⟨Z3463,Z6842,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7233 u24 24),(R u65 Z66 65)⟩,⟨Z1136,(R (R Z4788 u72 72) u84 84),Z1136,Z1136⟩,⟨Z1828,(R (R Z5395 u84 84) u103 103),Z1828,Z1828⟩,⟨Z2734,Z6250,Z2734,Z2734⟩⟩,⟨⟨Z309,(R Z4043 u72 72),Z7525,Z309⟩,⟨Z1335,(R Z4866 u72 72),Z1335,Z1335⟩,⟨(R u40 Z2052 40),Z5572,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u124 Z2986 124),(R Z6482 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4346,(R Z7734 u108 108),(R u12 Z567 12)⟩,⟨(R u124 Z1446 124),(R Z5140 u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z5733,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6737,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z906,Z4593,Z906,Z906⟩,⟨(R u93 Z1593 93),Z5268,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z5980,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R Z6920 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3857,(R Z7313 u108 108),Z141⟩,⟨(R Z1170 u24 24),(R Z4806 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5446 u103 103),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2783 u120 120),Z6362,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u40 Z360 40),Z4162,(R Z7569 u24 24),(R u40 Z360 40)⟩,⟨Z1357,(R Z4892 u72 72),Z1357,Z1357⟩,⟨Z2159,Z5610,Z2159,Z2159⟩,⟨(R u124 Z3030 124),Z6520,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4426,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5167 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z5766 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,(R Z6794 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z958,(R Z4644 u103 103),Z958,Z958⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5296,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2530 49),Z6014,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,(R Z6976 u24 24),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,Z7091,(R u1 Z14 1)⟩,⟨(R Z1014 u24 24),(R Z4756 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1755,(R Z5347 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2589 49),(R Z6122 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z249,(R Z3979 u72 72),(R Z7489 u24 24),Z249⟩,⟨Z1199,(R (R Z4830 u72 72) u103 103),Z1199,Z1199⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨(R u56 Z2841 56),Z6408,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z491,Z4246,(R Z7638 u24 24),Z491⟩,⟨Z1391,(R Z5086 u84 84),Z1391,Z1391⟩,⟨Z2229,Z5661,Z2229,Z2229⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6596,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4494,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5203 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R Z5821 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3412,(R Z6825 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,Z7204,(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),(R Z4774 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1815 u67 67),(R Z5377 u84 84),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u124 Z2662 124),Z6200,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z292,(R (R Z4017 u72 72) u103 103),(R Z7509 u24 24),Z292⟩,⟨Z1304,(R Z4850 u72 72),Z1304,Z1304⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5546,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z2946,(R Z6456 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z522 12),(R Z4306 u84 84),(R Z7680 u24 24),(R u12 Z522 12)⟩,⟨Z1413,(R Z5119 u103 103),Z1413,Z1413⟩,⟨(R u12 Z2257 12),Z5701,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3209,Z6678,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4547,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),Z5236,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),(R Z5906 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3489,(R Z6863 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7242,(R u65 Z70 65)⟩,⟨Z1142,(R (R Z4792 u72 72) u84 84),Z1142,Z1142⟩,⟨Z1832,(R Z5403 u84 84),Z1832,Z1832⟩,⟨(R u56 Z2749 56),(R Z6268 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z322,(R Z4126 u84 84),Z7535,Z322⟩,⟨Z1343,(R Z4871 u72 72),Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5580,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R Z6487 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z574 12),Z4352,Z7761,(R u12 Z574 12)⟩,⟨(R u29 Z1469 29),Z5147,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z5741,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6753,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z927,Z4599,Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),Z5276,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2516 113),Z5986,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3538,Z6948,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3873,(R Z7320 u24 24),(R u12 Z161 12)⟩,⟨Z1179,(R Z4812 u72 72),Z1179,Z1179⟩,⟨(R (R Z1870 u104 104) u108 108),Z5459,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2787,(R Z6374 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R Z7574 u24 24),(R u65 Z434 65)⟩,⟨Z1364,(R Z4903 u72 72),Z1364,Z1364⟩,⟨Z2180,Z5616,Z2180,Z2180⟩,⟨(R u124 Z3034 124),Z6528,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4437 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5173,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z5774,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3331,Z6800,Z3331,Z3331⟩⟩,⟨⟨Z980,Z4670,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5305,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6022,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,(R Z6980 u24 24),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7108 u24 24),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z4760 u72 72) u103 103),Z1065,Z1065⟩,⟨Z1761,(R Z5354 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z6148,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,(R (R Z3986 u72 72) u84 84),(R Z7494 u108 108),Z261⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4836 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z1974 u104 104),(R Z5513 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6428,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z503,(R Z4262 u84 84),(R Z7646 u24 24),Z503⟩,⟨Z1396,Z5093,Z1396,Z1396⟩,⟨Z2235,Z5671,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6636 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z757 80),Z4511,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),Z5213,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R Z5827 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3451,Z6830,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7209,(R u1 Z42 1)⟩,⟨Z1124,(R Z4778 u72 72),Z1124,Z1124⟩,⟨Z1820,(R Z5383 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2682 49),Z6216,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4022 u72 72),(R Z7515 u108 108),(R Z296 u72 72)⟩,⟨Z1318,(R Z4854 u72 72),Z1318,Z1318⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5554,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R Z2967 u60 60),(R (R Z6468 u24 24) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z551,Z4326,Z7703,Z551⟩,⟨(R u12 Z1419 12),Z5125,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2298 45),Z5712,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3234 u64 64),Z6690,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5253,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2502 49),Z5956,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3498,Z6870,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7272 u108 108),(R u1 Z91 1)⟩,⟨Z1146,(R (R Z4798 u72 72) u84 84),Z1146,Z1146⟩,⟨(R u40 Z1836 40),(R Z5423 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2769,Z6280,Z2769,Z2769⟩⟩,⟨⟨Z340,Z4146,(R Z7550 u108 108),Z340⟩,⟨Z1348,(R (R Z4877 u72 72) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z5593,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3012,Z6500,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z581 12),Z4378,(R Z7825 u108 108),(R u12 Z581 12)⟩,⟨(R u29 Z1477 29),Z5155,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z5753 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3306 128),Z6761,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4623 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5283,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z5994,Z2522,Z2522⟩,⟨Z3566,Z6953,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3877,(R Z7334 u24 24),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1183,(R Z4816 u72 72),Z1183,Z1183⟩,⟨(R u109 Z1917 109),Z5472,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2796 56),Z6382,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4190 u84 84),Z7582,(R u65 Z447 65)⟩,⟨Z1370,Z5063,Z1370,Z1370⟩,⟨(R Z2184 u108 108),(R Z5630 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,Z6546,Z3042,Z3042⟩⟩,⟨⟨(R Z692 u16 16),Z4452,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),Z5181,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z5782,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,Z6807,Z3339,Z3339⟩⟩,⟨⟨(R Z988 u67 67),Z4690,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5318 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6046,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,(R Z7017 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7114 u24 24),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z4766 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1786,(R Z5364 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2613 113),Z6172,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,(R Z4003 u72 72),Z7498,Z267⟩,⟨Z1254,(R Z4840 u72 72),Z1254,Z1254⟩,⟨(R u40 Z1984 40),Z5530,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u49 Z2908 49),Z6436,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4277 u84 84),(R (R Z7667 u24 24) u108 108),(R Z507 u76 76)⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨(R Z2239 u108 108),(R Z5681 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6648 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4523 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),Z5220,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z5842,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,Z6835,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,Z7216,(R u65 Z62 65)⟩,⟨Z1132,(R (R Z4784 u72 72) u84 84),Z1132,Z1132⟩,⟨(R u40 Z1824 40),(R Z5389 u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2719 113),Z6228,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R Z4029 u72 72),Z7519,Z300⟩,⟨Z1327,(R (R Z4860 u72 72) u103 103),Z1327,Z1327⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5564 u103 103),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u124 Z2976 124),(R Z6474 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4336,Z7718,(R (R Z560 u67 67) u76 76)⟩,⟨(R u12 Z1430 12),Z5131,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2305 45),(R Z5726 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u128 Z3243 128),(R Z6719 u24 24),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5259,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z5966,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R Z6889 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,(R Z7308 u24 24),(R u1 Z101 1)⟩,⟨Z1161,(R Z4802 u72 72),Z1161,Z1161⟩,⟨Z1848,(R Z5435 u103 103),Z1848,Z1848⟩,⟨Z2779,(R Z6354 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),Z4156,Z7559,(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨Z1353,(R Z4884 u72 72),Z1353,Z1353⟩,⟨Z2151,Z5603,Z2151,Z2151⟩,⟨(R Z3023 u60 60),Z6512,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4402,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1486 93),Z5159,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z5760,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z6772 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z941,(R Z4631 u103 103),Z941,Z941⟩,⟨(R u80 Z1646 80),(R Z5287 u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2526 49),Z6006,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3585,(R Z6959 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R Z7341 u24 24),(R u1 Z195 1)⟩,⟨Z1190,(R Z4820 u72 72),Z1190,Z1190⟩,⟨(R u40 Z1937 40),(R Z5481 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2828,Z6392,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z460 12),Z4210,(R Z7612 u108 108),(R u12 Z460 12)⟩,⟨Z1380,Z5072,Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z5636,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),Z6554,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4470,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1503 29),Z5192,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R Z5794 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z6813,Z3359,Z3359⟩⟩,⟨⟨Z997,Z4706,Z997,Z997⟩,⟨Z1734,(R Z5326 u84 84),Z1734,Z1734⟩,⟨Z2574,Z6080,Z2574,Z2574⟩,⟨Z3639,Z7054,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32494 ok32494)
