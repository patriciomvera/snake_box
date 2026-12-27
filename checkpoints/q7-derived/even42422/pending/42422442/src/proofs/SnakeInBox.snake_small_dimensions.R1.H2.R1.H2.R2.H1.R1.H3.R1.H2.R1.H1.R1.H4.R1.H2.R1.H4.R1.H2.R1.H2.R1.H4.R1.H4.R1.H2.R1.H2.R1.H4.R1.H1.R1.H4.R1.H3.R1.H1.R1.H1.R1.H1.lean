import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s38998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 118760409858116) (lf 57349)) (node (lf 1062952877763674276) (lf 900827139401121836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 7084333443002902364200) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 107762542051396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11342520453) (lf 3391797) (lf 1062957271447371844) (lf 11342520453)) (node (lf 11437512784544503480342) (lf 1117002671837872200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269451923604) (lf 7527172397661583638574) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16175194287) (lf 17180983304) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 3260777) (lf 12147925139) (lf 12147925139)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 9150666030031676768320) (lf 1827027) (lf 1827027)) (node (lf 16443547829) (lf 9002749776382260445198) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894341157) (lf 14362001443) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931077) (lf 136353804124246) (lf 13758931077) (lf 13758931077)) (node (lf 1925283) (lf 882790748511567884) (lf 1925283) (lf 1925283)) (node (lf 136905641107641) (lf 8560181045397803286550) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 3293443) (lf 127557845188696) (lf 1335443)) (node (lf 130853629149326) (lf 878307492130979886) (lf 130853629149326) (lf 130853629149326)) (node (lf 16040681671) (lf 8265042157312772997160) (lf 16040681671) (lf 16040681671)) (node (lf 16040943787) (lf 140754334302278) (lf 16040943787) (lf 16040943787))) (node (node (lf 1207006482449645572) (lf 3506497) (lf 1153049061244076102) (lf 1207006482449645572)) (node (lf 136901614297269) (lf 1144026463994478659) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441649815) (lf 8264961099116549947444) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662171728) (lf 1153030365385375752) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 117659421818926) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 9150548943038434689100) (lf 16980386013) (lf 16980386013)) (node (lf 113039213253971786519593014) (lf 8707601874500905631764) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8412490009117514285188) (lf 16913031292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 6715389548831227346974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 85222217793558) (lf 15638241477) (lf 15638241477)) (node (lf 2089211) (lf 118758262374436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 891820490707484740) (lf 11074084997)) (node (lf 64324987412517) (lf 963877534721294388) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 9371954888128416448552) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1215997190170861574) (lf 3539273) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 499739) (lf 1117024659922944112) (lf 499739) (lf 499739)) (node (lf 66526963769417) (lf 9150449851752004452406) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443662547) (lf 12349177868) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 175926223028284) (lf 105565330604086) (lf 175926223028284) (lf 175926223028284)) (node (lf 14967038111) (lf 9372063014101892137072) (lf 14967038111) (lf 14967038111)) (node (lf 140204310192311) (lf 972858889278717972) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 128104447385737) (lf 918821190502998046) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 7379517371482252951582) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 138004547862566) (lf 7449927719) (lf 7449927719)) (node (lf 9335178535360133824700) (lf 9002902910864219226148) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 1098997068683182168) (lf 4764852231)) (node (lf 134702322458773) (lf 1135007172595253302) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564352149) (lf 8855401020266358947884) (lf 14564352149) (lf 14564352149)) (node (lf 9298240007368015970476) (lf 82472499068936) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171597) (lf 3318163) (lf 1171597) (lf 1171597)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 9298239977124063477814) (lf 778333) (lf 778333)) (node (lf 13724936103172250566708) (lf 1153030365653811212) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 8191210140077751713934) (lf 13087653934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 139650862661696) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 1130512367248523272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1693419988264484952) (lf 107762206408726) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15772016811) (lf 810740302842593320) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 9298077834343338311710) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820872) (lf 16846258284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9408965512754617893054) (lf 130854232637478) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 141303419248833) (lf 13288210502) (lf 1106053)) (node (lf 1062952877763625100) (lf 1008900885470511148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 7084369471799921393704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 1044942876092203076) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900812293645844612) (lf 3424567) (lf 8707836088069808390212) (lf 900812293645844612)) (node (lf 135802505339063) (lf 963882481382768716) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 9150503890549486485550) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718439) (lf 972878683709308936) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080563219) (lf 3457387) (lf 2080563219) (lf 2080563219)) (node (lf 16980091053) (lf 112161729380396) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 9298077857433082495048) (lf 1728715) (lf 1728715)) (node (lf 66528440377431) (lf 107761669537806) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88255274414894044026257412) (lf 15033172003) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504451858498) (lf 136354475212896) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 1130533258238197772) (lf 1876069) (lf 1876069)) (node (lf 136904835801273) (lf 8560262110191096102934) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 872488965) (lf 3482023) (lf 129757942218856) (lf 872488965)) (node (lf 1466419) (lf 963865983540813870) (lf 1466419) (lf 1466419)) (node (lf 14966907023) (lf 9371846801737359360040) (lf 14966907023) (lf 14966907023)) (node (lf 62129722712141) (lf 138004279394384) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13758472331) (lf 3195205) (lf 140751984590928) (lf 13758472331)) (node (lf 106115288703145) (lf 1117010366271782998) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571270) (lf 8265060178308352278580) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419363565) (lf 1107960283043332104) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386419851410) (lf 3408249) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114341567) (lf 138550143057966) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 9150666036628746534988) (lf 1826911) (lf 1826911)) (node (lf 136905775538359) (lf 9932767252) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30239321546759) (lf 756694358199435294) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259987013) (lf 9297933719155262193694) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1130538756467507222) (lf 15906676901) (lf 15906676901)) (node (lf 14020088513050675347548) (lf 134151425392676) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 140750643200068) (lf 13221601413)) (node (lf 11363716799950764785700) (lf 1135006073083625524) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1513271053890756684) (lf 7527082324569524437036) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057823949) (lf 1071986461069115419) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480967) (lf 3211601) (lf 10671480967) (lf 10671480967)) (node (lf 1007679) (lf 1144046259834699888) (lf 1007679) (lf 1007679)) (node (lf 12691900407449987498056) (lf 7896125297933001785398) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9224480056519836713138) (lf 118756651761676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 123157516910646) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1269883) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968232630) (lf 8707836061681529323540) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127554691563656) (lf 1080953531370700830) (lf 127554691563656) (lf 127554691563656)) (node (lf 57729796874249) (lf 9297978755151535980574) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 2056376) (lf 16040927463) (lf 16040927463)) (node (lf 14093884496544902398014) (lf 9076897052742051069988) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 1108013064030961768) (lf 9597689991)) (node (lf 9002839869819446395028) (lf 1080969474624847936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482329) (lf 9298167914032467279916) (lf 16443482329) (lf 16443482329)) (node (lf 62129856929839) (lf 90169080578056) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 138549069316126) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 7527172407557188288576) (lf 761883) (lf 761883)) (node (lf 16980549875) (lf 8707836057283482812428) (lf 16980549875) (lf 16980549875))) (node (node (lf 1843393) (lf 12215148598) (lf 1843393) (lf 1843393)) (node (lf 11953940561512800755778) (lf 131954818023496) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 106994141370981130044981282) (lf 1130522262853320712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554777) (lf 127553416003606) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11068532865973856059428) (lf 900827139132686376) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262138234951729288) (lf 9150548917749667250206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 16846323828) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304359002305) (lf 13154844740) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1597573) (lf 9482770506746634698944) (lf 135253218738246) (lf 1597573)) (node (lf 61026049810447) (lf 1116987276527599660) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 9150404808059149271080) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579047833768) (lf 138001997496390) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624254603) (lf 3473723) (lf 972886377069412422) (lf 13624254603)) (node (lf 855785096552530070) (lf 1080976071694614604) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 103367511432038939215151126) (lf 8855401021365870575662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762366017710) (lf 882780299124572168) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 3408241) (lf 5838725143) (lf 5838725143)) (node (lf 4362592303) (lf 136350985551916) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 8855446071655795523656) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 7305793436785970806798) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517145063557) (lf 16107462768) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 138554572243056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 10403037198) (lf 7047258149) (lf 7047258149)) (node (lf 9187586568371679461560) (lf 882795691481808932) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 130857722298476) (lf 1409392645)) (node (lf 12282405043) (lf 1116988376039227438) (lf 12282405043) (lf 12282405043)) (node (lf 122059348295822) (lf 9298077839840896450600) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722466349) (lf 17181139024) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 3342661) (lf 1153049062452035672) (lf 112711552835717)) (node (lf 864792845495992488) (lf 1144031964036055126) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061472918) (lf 8855446060660679245876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011731837160) (lf 1153040260990173192) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675913) (lf 3187075) (lf 1543675913) (lf 1543675913)) (node (lf 12819226783) (lf 109963242962996) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 9372062994310682837068) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440087) (lf 101165002522644) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1384489) (lf 878297595452440606) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 7527055295275178770462) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 1130512369127571492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 114852565098911132447113276) (lf 140749837729828) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 1071965575314260038) (lf 7231862348606289805445)) (node (lf 99517816152213) (lf 900819985864613942) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761491) (lf 7527136367765052981292) (lf 1761491) (lf 1761491)) (node (lf 132507057627309) (lf 140754334695542) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302671) (lf 3408215) (lf 1302671) (lf 1302671)) (node (lf 1564861) (lf 92369580261406) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 9298077847537477845046) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867061) (lf 891813890684928012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777399830) (lf 100066497421366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 139650191573046) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457315920) (lf 1130480481410842632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2039929) (lf 7231862349700968775702) (lf 2039929) (lf 2039929))) (node (node (lf 3154485291) (lf 1116979577060089886) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 8855301933377975222302) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 16845946950) (lf 16040911047) (lf 16040911047)) (node (lf 141304358953183) (lf 15570108454) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 140753864425588) (lf 13355835527)) (node (lf 65424633258023) (lf 1144021520621748288) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449493) (lf 8264952088618760306734) (lf 16443449493) (lf 16443449493)) (node (lf 140203907735787) (lf 891787497707978760) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 105564391079976) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 7896125303430559924288) (lf 778267) (lf 778267)) (node (lf 16980582645) (lf 6051207674188580175886) (lf 16980582645) (lf 16980582645))) (node (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 117661435084876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876163) (lf 140754333794312) (lf 1876163) (lf 1876163)) (node (lf 141303956299961) (lf 891813891356016662) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11068532865973856010252) (lf 1116985077504344104) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7181279307) (lf 9150593953745941037086) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915945) (lf 2097307) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304358904033) (lf 15570763880) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 15838576720) (lf 1597575)) (node (lf 11142328850567594852390) (lf 810743601377476654) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 990904631520952460) (lf 8855301938875533361192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 140750776565830) (lf 7453250302387237781643)) (node (lf 1107989974287310998) (lf 1117004870861127756) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 9298239972726016966702) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913489) (lf 891787498379329544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 3195253) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 9372026963314640552008) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260727) (lf 82473304375316) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905692565637) (lf 16643981379) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 139654889193596) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 16845537300) (lf 7852564517) (lf 7852564517)) (node (lf 1024123) (lf 12349374500) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 17181818990) (lf 4630683653)) (node (lf 16308953267) (lf 819754099167117364) (lf 16308953267) (lf 16308953267)) (node (lf 1071978770662473870) (lf 9150548923247225389096) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 110016382146554406048989228) (lf 1130538760896692312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448981879698046982) (lf 3260743) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1116998273120764072) (lf 1080987068958376032) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510288983) (lf 9372026952319524274228) (lf 6510288983) (lf 6510288983)) (node (lf 140753663525096) (lf 738667307253137420) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 153933104447496) (lf 3416479) (lf 153933104447496) (lf 153933104447496)) (node (lf 1581121) (lf 131953475846196) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 9150666047623862812768) (lf 1843423) (lf 1843423)) (node (lf 140204310421687) (lf 8560172037099036901396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57727112224777) (lf 878307491057238046) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 7084360459103108497438) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 2056230) (lf 7047274567) (lf 7047274567)) (node (lf 9445872513900345131228) (lf 9076680879959936892964) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 129754720993360) (lf 2617319431)) (node (lf 134702859493557) (lf 963877534855512118) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 7896125292435443646508) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 828743704423596040) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480967) (lf 3211609) (lf 10671480967) (lf 10671480967)) (node (lf 2056381) (lf 100066161770526) (lf 2056381) (lf 2056381)) (node (lf 16711950553) (lf 8855446061760190873654) (lf 16711950553) (lf 16711950553)) (node (lf 112434676557187077582389300) (lf 8707745985290935238668) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12819095703) (lf 11275624488) (lf 12819095703) (lf 12819095703)) (node (lf 581699) (lf 123158187999296) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 16845438984) (lf 141302345474265) (lf 141302345474265)) (node (lf 66528306077785) (lf 9076536757075279380502) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745468587) (lf 1144001175226966046) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 9371846796239801221150) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 16846094424) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445881521099734106334) (lf 16509747238) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4899282953) (lf 3408175) (lf 8707755023276515573828) (lf 4899282953)) (node (lf 11437260579116744491030) (lf 963880284506996808) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269854691524) (lf 8855256906177794457646) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175194343) (lf 108860778528776) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 131952670539816) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 9371864829330008408128) (lf 1810643) (lf 1810643)) (node (lf 16712114357) (lf 7231862345302922264590) (lf 16712114357) (lf 16712114357))) (node (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 15369576645) (lf 138552156323916) (lf 15369576645) (lf 15369576645)) (node (lf 1892547) (lf 85221546704908) (lf 1892547) (lf 1892547)) (node (lf 141303956283625) (lf 1062950677196406806) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 130304812884133) (lf 819749701120606252) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 9372026940224896368670) (lf 1925323) (lf 1925323)) (node (lf 132506789388457) (lf 138004548485228) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304224751841) (lf 16510287990) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 90117) (lf 141303956250849) (lf 127556503011396) (lf 90117)) (node (lf 1062944631225090188) (lf 918828892922937388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 8855220874082240544808) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 138001863278660) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13490004101) (lf 3424565) (lf 1107993268392165444) (lf 13490004101)) (node (lf 101717107957911) (lf 1135017068199903304) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854576788) (lf 8855337970971087274030) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114718443) (lf 882806691161735176) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147925125) (lf 3309929) (lf 12147925125) (lf 12147925125)) (node (lf 16980123837) (lf 100067101294636) (lf 16980123837) (lf 16980123837)) (node (lf 1827019) (lf 9372026958916594040896) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513076) (lf 9076536752677232869390) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88255274414894044227608610) (lf 14362632278) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369543813) (lf 138552827412566) (lf 15369543813) (lf 15369543813)) (node (lf 1990851) (lf 891797947766325260) (lf 1990851) (lf 1990851)) (node (lf 141303956185305) (lf 972859988790345750) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597587) (lf 3326211) (lf 129756868477016) (lf 1597587)) (node (lf 1071961176664260750) (lf 900815593925050414) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13624729743) (lf 8855337967672552390696) (lf 13624729743) (lf 13624729743)) (node (lf 9224444023324234301610) (lf 118757658394704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 1153051260267364422) (lf 9887797121270128132100)) (node (lf 106115288719529) (lf 1144026468625399884) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415255) (lf 8855301945472603127860) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662138960) (lf 972852292208951304) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782145159) (lf 3277175) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 123156980039726) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 9298122895628379537484) (lf 1810637) (lf 1810637)) (node (lf 113038991888536552793096246) (lf 9932423188) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526037914533249156) (lf 17046986878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 7527046288075924013086) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 10403102742) (lf 15638241445) (lf 15638241445)) (node (lf 2056435) (lf 127554355527716) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 107764488208452) (lf 13221568645)) (node (lf 64324987412501) (lf 1008905283517022260) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716473473078755400) (lf 9150666016837537234984) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480971) (lf 3391821) (lf 10671480971) (lf 10671480971)) (node (lf 1007677) (lf 1135039058432458864) (lf 1007677) (lf 1007677)) (node (lf 6510288969) (lf 7527172402059630149686) (lf 6510288969) (lf 6510288969)) (node (lf 16577880275) (lf 107761535320076) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 3359103) (lf 253979) (lf 253979)) (node (lf 21475369022) (lf 109963377180726) (lf 21475369022) (lf 21475369022)) (node (lf 2089183) (lf 9372081028500401651824) (lf 2089183) (lf 2089183)) (node (lf 135805189939383) (lf 1062930883168305172) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 128105521160329) (lf 918841536971112478) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 7527091324072197799966) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 130852286480422) (lf 7986798663) (lf 7986798663)) (node (lf 2089087) (lf 1153030367264423972) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 1108004267937939544) (lf 2617434119)) (node (lf 6936804533563976614036) (lf 1144014371850010678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443400389) (lf 9298122878036193493036) (lf 16443400389) (lf 16443400389)) (node (lf 9298226494919463764140) (lf 828744803935240200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171593) (lf 3375457) (lf 1171593) (lf 1171593)) (node (lf 1466539) (lf 123155906297886) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 9372026953419035902006) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 972854491232206860) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1581215) (lf 12080021539) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 112163608428616) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 85221278613512) (lf 843877) (lf 843877)) (node (lf 1693419988130267224) (lf 108861718052886) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8633859947400709554314) (lf 819747502097350696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 9371864810638310735902) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487820840) (lf 15973179502) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304359002361) (lf 1062957271447273510) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138821) (lf 9482770506747171700960) (lf 118760544075846) (lf 1138821)) (node (lf 1433647) (lf 1008913530458210348) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 7379517376979811090472) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063144) (lf 140750642962500) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 3506487) (lf 1153040265016705092) (lf 1006739467)) (node (lf 135802102669463) (lf 963882476215304259) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 9298077843139431333934) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773452463) (lf 1044936277747367944) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691175955) (lf 3244397) (lf 3691175955) (lf 3691175955)) (node (lf 1135012671898681516) (lf 117659287601196) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056403) (lf 9371864833728054919240) (lf 2056403) (lf 2056403)) (node (lf 66528440377399) (lf 9530114062) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 99517413531813) (lf 15033720928) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 138553498501216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 1130534357749841932) (lf 7315726437) (lf 7315726437)) (node (lf 9445854497302812360920) (lf 1153040261929697302) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 130857453863016) (lf 1409359877)) (node (lf 3691421747) (lf 1008901984982138926) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 7896125290236420390952) (lf 16040648847) (lf 16040648847)) (node (lf 68726792478797) (lf 138004547862608) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11610988677) (lf 3227973) (lf 140753058463824) (lf 11610988677)) (node (lf 136902151184565) (lf 1117010363385823299) (lf 136902151184565) (lf 136902151184565)) (node (lf 8191327264458147414166) (lf 8855355988668131672116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363561) (lf 140746615816200) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870385950048390) (lf 3424633) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 139649654702126) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 9298239989218691383372) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672231) (lf 118757188632596) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88859811084653856798556166) (lf 774708756708950046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9371720695450234617886) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 140747891458070) (lf 16443547845) (lf 16443547845)) (node (lf 14020088513050675347516) (lf 135250937036836) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 108863999836230) (lf 11074183301)) (node (lf 11363716799950764785684) (lf 1144013272338382900) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1513271053890756680) (lf 8264952087519248678956) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507057823917) (lf 1130537662727225452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222791) (lf 3244369) (lf 11745222791) (lf 11745222791)) (node (lf 417835) (lf 1135043456478969976) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 8265060179407863906358) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 131953610063926) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600517712) (lf 138004682096667) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9150697582724241866934) (lf 1153049057888632852) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127555698237576) (lf 1080950779504255006) (lf 127555698237576) (lf 127555698237576)) (node (lf 57730333745161) (lf 9371765731446508404766) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 13154607172) (lf 16577798375) (lf 16577798375)) (node (lf 14093884496544365527102) (lf 1507366) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 140753059119208) (lf 10134560903)) (node (lf 9002857884217955877012) (lf 1080971125838446656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832836757) (lf 9150666019036560490540) (lf 14832836757) (lf 14832836757)) (node (lf 62129856897071) (lf 7305649318299359805448) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 139648580960286) (lf 2056363) (lf 2056363)) (node (lf 778323) (lf 8855337980866691924032) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 1153040261258608652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033958558) (lf 12214362166) (lf 15033958558) (lf 15033958558)) (node (lf 11953832472922519257092) (lf 136352864600136) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892581) (lf 1044920334828765192) (lf 1892581) (lf 1892581)) (node (lf 136905775554745) (lf 134150485868566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11068532857727317475340) (lf 918826688060915747) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296258696) (lf 9298122870339612098590) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 16510050422) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304358969585) (lf 13289062470) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1138823) (lf 9482770504547611443392) (lf 17181491270) (lf 1138823)) (node (lf 34637770711055) (lf 1135001675037114412) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 9371765736944066543656) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 972886381565771846) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476787339) (lf 3506491) (lf 1044943972181082182) (lf 11476787339)) (node (lf 1107989974287311026) (lf 1080976068271767619) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 103367511405016791359471638) (lf 9150593962542034059310) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1974385) (lf 7969876220142187741192) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 3457393) (lf 5838921751) (lf 5838921751)) (node (lf 4362592287) (lf 138550008840236) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 9150593976835685220424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440279127) (lf 8560181040999756775438) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 125906229469349) (lf 16107044931) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052551) (lf 139654083887216) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 16845488142) (lf 7315693637) (lf 7315693637)) (node (lf 9445854497302006923448) (lf 891802890870767652) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 135255768875116) (lf 2483134469)) (node (lf 12148170899) (lf 1135002774548742190) (lf 12148170899) (lf 12148170899)) (node (lf 130855441318030) (lf 9371864816135868874792) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792429645) (lf 17181925456) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 918828891447050372) (lf 3162439) (lf 1153051261475323992) (lf 918828891447050372)) (node (lf 1116998273120780468) (lf 1144031961552699459) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798001593970114710) (lf 9150593965840568942644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507124990184) (lf 1153049057083326472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972877333) (lf 3219847) (lf 5972877333) (lf 5972877333)) (node (lf 17114325167) (lf 112162266251316) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 9372081008709192351820) (lf 6376054815) (lf 6376054815)) (node (lf 136905775440055) (lf 972878684514615316) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 22542605918217) (lf 810737553727979550) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 8264925058224903012382) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455)) (node (lf 141304224719085) (lf 7305793448880598712356) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3490079) (lf 140750777417798) (lf 1105927)) (node (lf 134702322573477) (lf 900827140072210486) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 8855301941074556616748) (lf 1990867) (lf 1990867)) (node (lf 139104127590605) (lf 828739306377019400) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1433743) (lf 3424599) (lf 1433743) (lf 1433743)) (node (lf 1548467) (lf 94568603549726) (lf 1548467) (lf 1548467)) (node (lf 136904298930391) (lf 9371864823832450269238) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306044981) (lf 972878683977744396) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10551960982613777399822) (lf 10940039198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559289) (lf 109964048269376) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401323098192) (lf 698136016694919176) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440393833) (lf 8560027923010472411158) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3020251147) (lf 1116999920575774750) (lf 3020251147) (lf 3020251147)) (node (lf 110514274869385) (lf 7527172388865490616350) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1269840) (lf 16577781959) (lf 16577781959)) (node (lf 141304358953151) (lf 15838576678) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13355901063) (lf 3440941) (lf 891820483728162884) (lf 13355901063)) (node (lf 65424633258007) (lf 918844286085726280) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443482309) (lf 7084369475098456277038) (lf 16443482309) (lf 16443482309)) (node (lf 16175194347) (lf 74772159709192) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3195235) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 112161460944936) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 8855355995265201438784) (lf 680011) (lf 680011)) (node (lf 139104933028021) (lf 738668406764765198) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 352291) (lf 13087801408) (lf 352291) (lf 352291)) (node (lf 13758963909) (lf 123158993305676) (lf 13758963909) (lf 13758963909)) (node (lf 1876131) (lf 698139315498287116) (lf 1876131) (lf 1876131)) (node (lf 136905775456473) (lf 101165136740374) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 130303739125925) (lf 1144006675268616232) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 9371954882630858309662) (lf 1679563) (lf 1679563)) (node (lf 128108608430249) (lf 2097403) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304358904001) (lf 15839199340) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 15972810832) (lf 1204363)) (node (lf 11142328850567594852366) (lf 819750800632234030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097464460) (lf 9150449844055423057960) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 1107994370387132486) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3408193) (lf 8560262136579375169606) (lf 1155085)) (node (lf 1107989974220161174) (lf 1135019264605519939) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110881991) (lf 9372026949020989390894) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129722695761) (lf 7969885227341442498568) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 3277173) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 105564793733166) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9298276015816687157320) (lf 8389369933) (lf 8389369933)) (node (lf 69826975162455) (lf 828744804740546580) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229436549) (lf 16644595832) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 7527028273677414498334) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 138001058529300) (lf 6778560549) (lf 6778560549)) (node (lf 1040507) (lf 107763145932836) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 135256305746036) (lf 4630814725)) (node (lf 16308920467) (lf 864790095440904244) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 9371909852132142661672) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 140751984877656) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1215988393071165446) (lf 3293511) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 516157) (lf 1117015863829921888) (lf 516157) (lf 516157)) (node (lf 66526426882121) (lf 7379562420672666271798) (lf 66526426882121) (lf 66526426882121)) (node (lf 1990771) (lf 90169349013516) (lf 1990771) (lf 1990771))) (node (node (lf 153937533648916) (lf 3441021) (lf 153937533648916) (lf 153937533648916)) (node (lf 175926223028284) (lf 136351522422836) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114603743) (lf 9298240000213807661152) (lf 17114603743) (lf 17114603743)) (node (lf 135805995245751) (lf 8560181044298291658772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1333122667058069512) (lf 900806791725080606) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874309) (lf 8264952079822667284510) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 108862053597222) (lf 7047274535) (lf 7047274535)) (node (lf 9445872513900345131196) (lf 1153029267752779812) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 134152767570000) (lf 4764803079)) (node (lf 101716973625493) (lf 1008906383028650038) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 8265060173910305767468) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167116) (lf 7305577260705321746440) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222791) (lf 3277145) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 105563719991326) (lf 1564851) (lf 1564851)) (node (lf 16711885001) (lf 9150593966940080570422) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250681396) (lf 1153029266142167052) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14966579351) (lf 11544059948) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 131954281152576) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 101165472743432) (lf 15101305049) (lf 15101305049)) (node (lf 13872496543863466164312) (lf 10066640918) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11611234443) (lf 1144021518340046878) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 7896125284738862252062) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 15570526312) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445881521099734106302) (lf 2097190) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740205152082650513412) (lf 3457327) (lf 1153030369411907652) (lf 9740205152082650513412)) (node (lf 11437512784544503578662) (lf 1080973872671359048) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990910679371776148) (lf 9371765740242601426990) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507192058031) (lf 9127460872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 3178857) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 136350717116456) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 8855401031261475225664) (lf 1810635) (lf 1810635)) (node (lf 16980549861) (lf 7305649321597894688782) (lf 16980549861) (lf 16980549861))) (node (node (lf 1466531) (lf 13691543628) (lf 1466531) (lf 1466531)) (node (lf 13490495621) (lf 139651667968076) (lf 13490495621) (lf 13490495621)) (node (lf 1892515) (lf 10403020812) (lf 1892515) (lf 1892515)) (node (lf 141303956283577) (lf 1107986673470193686) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 130303739076749) (lf 864785697394393132) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 9298275992726942973982) (lf 1663115) (lf 1663115)) (node (lf 136904835899593) (lf 17181376635) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304224751809) (lf 2097336) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 90119) (lf 141303956250817) (lf 129755526299716) (lf 90119)) (node (lf 1062952877763674252) (lf 918841537910636588) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 7084360464600666636328) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 972885282054144068) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111941) (lf 3359031) (lf 140750642348100) (lf 110512261111941)) (node (lf 135802102669491) (lf 1144024267454660680) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 9298059828740921819182) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 891813890416492552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 98966046916740) (lf 3342697) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 105564659515436) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 9298276011418640646208) (lf 2056415) (lf 2056415)) (node (lf 2023543) (lf 9529769998) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 14362001475) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 139652339056726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 972862741059141644) (lf 1990819) (lf 1990819)) (node (lf 141303956185273) (lf 1062931982679932950) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 130856380121176) (lf 7158066364012550996100)) (node (lf 130854635823246) (lf 900827139535339566) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040681615) (lf 9150485872852442087464) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 138003205521488) (lf 1941613) (lf 1941613))) (node (node (lf 1207006484530044938) (lf 3547567) (lf 1044953867785797712) (lf 1207006484530044938)) (node (lf 136902151184567) (lf 1080981569252753494) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164759) (lf 9150449850652492824628) (lf 135804116164759) (lf 135804116164759)) (node (lf 1657386792527921232) (lf 1044909887320621064) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 819742003734659206) (lf 3342711) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 131953073193006) (lf 12953575599) (lf 12953575599)) (node (lf 2072797) (lf 8855446073854818779212) (lf 2072797) (lf 2072797)) (node (lf 140204444672243) (lf 107762072190996) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412526040113556504708) (lf 17046683715) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 7895981169550786134046) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 16845553686) (lf 16443613413) (lf 16443613413)) (node (lf 2056427) (lf 129753378816036) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 972885284000301124) (lf 10000375941)) (node (lf 64324987297813) (lf 1080962877555081268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 9372062974519473537064) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 3490125) (lf 11745222795) (lf 11745222795)) (node (lf 516147) (lf 1135039060579942512) (lf 516147) (lf 516147)) (node (lf 8120967257) (lf 9150485880549023481910) (lf 8120967257) (lf 8120967257)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 3383707) (lf 1302683) (lf 1302683)) (node (lf 21475369020) (lf 112162400469046) (lf 21475369020) (lf 21475369020)) (node (lf 1826975) (lf 9372081032898448162936) (lf 1826975) (lf 1826975)) (node (lf 9372063017957968363734) (lf 140747421122580) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 101166412497032) (lf 963857187447791646) (lf 101166412497032) (lf 101166412497032)) (node (lf 57730333810761) (lf 8264961087021922041886) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 1507483) (lf 7986798631) (lf 7986798631)) (node (lf 14093884496544902529118) (lf 8781695104366632828964) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764917767) (lf 3227943) (lf 140751985377368) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 900827140743299136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14161584277) (lf 8855446056262632734764) (lf 14161584277) (lf 14161584277)) (node (lf 9298240007367613317292) (lf 7305586267904576503816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1155209) (lf 3408225) (lf 1155209) (lf 1155209)) (node (lf 1466523) (lf 131951999451166) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 9298276005921082507318) (lf 761931) (lf 761931)) (node (lf 16712114419) (lf 1107962482066587660) (lf 16712114419) (lf 16712114419))) (node (node (lf 1843359) (lf 12080930868) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 117661166649416) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 137997836746760) (lf 942181) (lf 942181)) (node (lf 141303956300021) (lf 10066984982) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1417261) (lf 900812295390167080) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 8265105202209998159902) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807456308923179341512744) (lf 16846274670) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304359002353) (lf 1107993268392067110) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700928) (lf 127556637229126) (lf 1204357)) (node (lf 25841409253391) (lf 1080958479508570156) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 7896026211044618059816) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 140754334285892) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9597722763) (lf 3359035) (lf 1153049061109858372) (lf 9597722763)) (node (lf 135801968418967) (lf 963882483530252364) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 9371864819434403758126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040911023) (lf 140749837500424) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659603) (lf 3285391) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 8265105225299742343240) (lf 1728667) (lf 1728667)) (node (lf 69827109511271) (lf 118756785979406) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 95119098552453) (lf 15033172035) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 139653010145376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1130538755796418572) (lf 7852597349) (lf 7852597349)) (node (lf 9445854497302812360888) (lf 1153049058022850582) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 134155988795496) (lf 2483101701)) (node (lf 7717969971) (lf 1080959579020197934) (lf 7717969971) (lf 7717969971)) (node (lf 16040845455) (lf 8855355982071061905448) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930637) (lf 138004682096720) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472325) (lf 3260741) (lf 140753326932048) (lf 13758472325)) (node (lf 136901614280873) (lf 1117010368419266646) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571222) (lf 9150503893848021368884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419347177) (lf 8560262102494514708488) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870386419851398) (lf 3449251) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292319) (lf 100067638165556) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 9372026965513663807564) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672215) (lf 127553281785876) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88859811120682653817520134) (lf 878296495940796446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 6715398556030482104350) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 11007123492) (lf 16443547813) (lf 16443547813)) (node (lf 14020088513050675216444) (lf 17181212708) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 972886383511928902) (lf 13221666949)) (node (lf 101716973740197) (lf 864791194952532022) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078755400) (lf 8855256905078282829868) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091597) (lf 1130537662861443182) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171591) (lf 3342673) (lf 1171591) (lf 1171591)) (node (lf 417819) (lf 1144050655733727352) (lf 417819) (lf 417819)) (node (lf 14564384969) (lf 8855355989767643299894) (lf 14564384969) (lf 14564384969)) (node (lf 66528306159669) (lf 135249326424076) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10551816850382935736334) (lf 3506559) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559225) (lf 136351656640566) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348696) (lf 138005084799003) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957162926262) (lf 738672804811276310) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1044936279962452104) (lf 1080971123556745246) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485877828) (lf 7527136360068471586846) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 16845930564) (lf 15638257863) (lf 15638257863)) (node (lf 115457101795695841518534718) (lf 655398) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 140753327554668) (lf 13355786375)) (node (lf 9002857885867424645268) (lf 1135012670153392192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449541) (lf 9372026947921477763116) (lf 16443449541) (lf 16443449541)) (node (lf 69826572574767) (lf 8560027915313891016712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 2056347) (lf 95668786282536) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 9150485886046581620800) (lf 778315) (lf 778315)) (node (lf 16443662517) (lf 1153049057351761932) (lf 16443662517) (lf 16443662517))) (node (node (lf 1335331) (lf 13087719478) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 138551887888456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1130531058946473992) (lf 1925349) (lf 1925349)) (node (lf 141303956300009) (lf 135249997512726) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11068532865973856059404) (lf 918841537642201128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296242312) (lf 9371909846634584522782) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404841) (lf 16846340214) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304358969569) (lf 1507408) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1204359) (lf 9482761497348356702400) (lf 14496235600) (lf 1204359)) (node (lf 61026049777679) (lf 1135014320024813612) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 7527136365566029725736) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1130522267014070342) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3522875) (lf 1062958370958999622) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 1080976073842098252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 9371954891426951331886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946281) (lf 8560172030501967134728) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 9150666034429723279432) (lf 1810525) (lf 1810525)) (node (lf 66528440148023) (lf 972855590743834638) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 138555109113976) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 85222083575828) (lf 7315693605) (lf 7315693605)) (node (lf 9445854496202495295672) (lf 1044925280483065892) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 17181802604) (lf 4630618117)) (node (lf 16308936883) (lf 1135014320159031342) (lf 16308936883) (lf 16308936883)) (node (lf 130856783528078) (lf 8265105207707556298792) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792429613) (lf 1044953871208480856) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 3211591) (lf 1153051262549065832) (lf 1171471)) (node (lf 1116994424628740264) (lf 1144031966183538774) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1777753) (lf 9298167918430513791028) (lf 1777753) (lf 1777753)) (node (lf 140753663541484) (lf 1153051256106614792) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5972877321) (lf 3375485) (lf 5972877321) (lf 5972877321)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 9150593984532266614870) (lf 8523603999) (lf 8523603999)) (node (lf 136905775308983) (lf 140749837598740) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727112241189) (lf 819744752982736926) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 8855220868584682405918) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 1130538757407031332) (lf 7449944167) (lf 7449944167)) (node (lf 141304224719037) (lf 7969876235535350530084) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 118759604551760) (lf 1006706695)) (node (lf 103916265447589) (lf 963870386754863158) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 7527172396562072010796) (lf 1728659) (lf 1728659)) (node (lf 139104127590573) (lf 7305550239107557474312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 3490135) (lf 10671480971) (lf 10671480971)) (node (lf 1548459) (lf 95668115193886) (lf 1548459) (lf 1548459)) (node (lf 136903762043081) (lf 8265105215404137693238) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329300533) (lf 7305793435686459179020) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86441664369572064459407374) (lf 10603749406) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 112163071557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321433) (lf 1130493675550572552) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393817) (lf 8781388851895389683734) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7181017131) (lf 1134996726899245086) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906183) (lf 8855337962174994251806) (lf 128107668906183) (lf 128107668906183)) (node (lf 1108016365787996358) (lf 2056272) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 141304358887647) (lf 15972810790) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 891795199122014343) (lf 3457325) (lf 7969885260326791331908) (lf 891795199122014343)) (node (lf 65425170161703) (lf 918844288233209928) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832672917) (lf 7379517380278345973806) (lf 14832672917) (lf 14832672917)) (node (lf 132507192090799) (lf 12349145096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 3260771) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 117659019165736) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 9150503900445091135552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114405) (lf 90169483231246) (lf 16712114405) (lf 16712114405))) (node (node (lf 417827) (lf 13423108168) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 131955086458956) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1130484879725854732) (lf 1925351) (lf 1925351)) (node (lf 136905775456441) (lf 972878684648833046) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 130303739125901) (lf 783720904101576748) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 9150666011339979096094) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 138001998348358) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304358772929) (lf 15973417070) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 16375513168) (lf 1335435)) (node (lf 104465350082702) (lf 878301994572759086) (lf 104465350082702) (lf 104465350082702)) (node (lf 8707854107422429315212) (lf 7527172394363048755240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 140750777180230) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217674757) (lf 3440961) (lf 8707836089169320017990) (lf 42334217674757)) (node (lf 106115288719541) (lf 1135019269370642508) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 9298276001523035996206) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992464) (lf 8560181037701221892104) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488007) (lf 3309941) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 109962840309806) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 9372062992111659581512) (lf 1843421) (lf 1843421)) (node (lf 69826975162423) (lf 675621313334919188) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6641602578041397330052) (lf 16912769148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 8264898036627138740254) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1130533258775068692) (lf 15906709733) (lf 15906709733)) (node (lf 1007723) (lf 108862657576996) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 17181868148) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 900818892459933748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 8855446054063609479208) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 140754334449752) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215997189164187654) (lf 3342663) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499763) (lf 1135030262339436640) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 7896071254737473241142) (lf 5973401673) (lf 5973401673)) (node (lf 7986913395) (lf 7231862344203410636812) (lf 7986913395) (lf 7986913395))) (node (node (lf 153937533648904) (lf 3473789) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 138550545711156) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827031) (lf 9372063005305799114848) (lf 1827031) (lf 1827031)) (node (lf 140204310323415) (lf 8707754996888236507156) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101716168319113) (lf 900827138461597726) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 8855247890182446678046) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 118757658394662) (lf 7986864231) (lf 7986864231)) (node (lf 9445872513900345000124) (lf 7969885242734605287460) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 17181376592) (lf 1543626759)) (node (lf 134702591025317) (lf 1080963977066709046) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564352197) (lf 9150503889449974857772) (lf 14564352197) (lf 14564352197)) (node (lf 9298240007368016167084) (lf 666607517010395144) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745353871) (lf 3359067) (lf 11745353871) (lf 11745353871)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 136904298930377) (lf 9371954895824997842998) (lf 136904298930377) (lf 136904298930377)) (node (lf 13724918087124272316468) (lf 8560181039900245147660) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12819095695) (lf 13087637548) (lf 12819095695) (lf 12819095695)) (node (lf 680003) (lf 136352327729216) (lf 680003) (lf 680003)) (node (lf 17248821469) (lf 882790748243132424) (lf 17248821469) (lf 17248821469)) (node (lf 1693419988264583272) (lf 891795194289373206) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15772000427) (lf 774711505823563816) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 8855355976573503766558) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 16846225512) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099733975230) (lf 108863999754278) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11342520455) (lf 3277107) (lf 972885277557784644) (lf 11342520455)) (node (lf 11437512784544503578646) (lf 1080973874818842696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269854691476) (lf 8855301942174068244526) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114734831) (lf 118756383326216) (lf 17114734831) (lf 17114734831))) (node (node (lf 3556941843) (lf 3211625) (lf 3556941843) (lf 3556941843)) (node (lf 8389107757) (lf 139649252048936) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 9150548936441364922432) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 8560027918612425900046) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351717) (lf 13690830915) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 123159664394326) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 16845471756) (lf 1990891) (lf 1990891)) (node (lf 136905641238745) (lf 140749837615126) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 130304812884109) (lf 878307491996762156) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 9372080983420424912926) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 891820488761327684) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304224686305) (lf 108864805060676) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141303956119745) (lf 17181474884) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 963864889196724268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 8264952085320225423400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 1130522266879852612) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490266249) (lf 3408183) (lf 8560262135479863541828) (lf 13490266249)) (node (lf 105015777091735) (lf 1144024269602144328) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 8265060175009817395246) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040943791) (lf 101164197216264) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 109962706092076) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 9150503904843137646664) (lf 1826971) (lf 1826971)) (node (lf 69827109511283) (lf 12349194254) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88255274414891845003001860) (lf 14362894422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130531059214909452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956054201) (lf 140747555340310) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1089541) (lf 3449251) (lf 17181638744) (lf 1089541)) (node (lf 1071961176664260750) (lf 918841538044854318) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040845511) (lf 9298059825442386935848) (lf 16040845511) (lf 16040845511)) (node (lf 68727060930667) (lf 127553751547984) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11610988683) (lf 3178821) (lf 1062968266563715152) (lf 11610988683)) (node (lf 136901614297257) (lf 1080981565829988419) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116066455) (lf 7527172400960118521908) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107241) (lf 1062924286098538504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963857191810515078) (lf 3375481) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 136351119769646) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 9298167931624653324364) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538391) (lf 108861583835156) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30239724216359) (lf 17047249022) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 8855211861385427648542) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 891797948437413910) (lf 15906676933) (lf 15906676933)) (node (lf 2072701) (lf 130852890460196) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 1044942878038360132) (lf 11074117765)) (node (lf 11363464594523139899412) (lf 1116991674574110772) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1513271052884082760) (lf 9150368781461153497132) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104396091621) (lf 140754334580840) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171595) (lf 3178833) (lf 1171595) (lf 1171595)) (node (lf 516123) (lf 1144046257687216240) (lf 516123) (lf 516123)) (node (lf 8120901705) (lf 9371846809433940754486) (lf 8120901705) (lf 8120901705)) (node (lf 16309182643) (lf 9395896332) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 3408255) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 117659958689846) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 2056219) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968363702) (lf 8560262109091584475156) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127555698237604) (lf 1008895937332641822) (lf 127555698237604) (lf 127555698237604)) (node (lf 48933703852041) (lf 9150404802561591132190) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1507451) (lf 6912794663) (lf 6912794663)) (node (lf 14093884496544902529086) (lf 9076843009546522525732) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 1099005864776204392) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 918841539252813888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832836805) (lf 9150593961442522431532) (lf 14832836805) (lf 14832836805)) (node (lf 1957999) (lf 675614716265152520) (lf 1957999) (lf 1957999))) (node (node (lf 9530605704) (lf 3440993) (lf 9530605704) (lf 9530605704)) (node (lf 2056371) (lf 136350046027806) (lf 2056371) (lf 2056371)) (node (lf 1007709) (lf 9372080996614564446262) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 140746884251660) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15101075615) (lf 12080144436) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 843811) (lf 972862740790706184) (lf 843811) (lf 843811)) (node (lf 136905775554793) (lf 118757322850326) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 59926403915789) (lf 900812289283219496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 8855401012569777553438) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751456828358694338600) (lf 16375832692) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002337) (lf 1098987168514752550) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1335429) (lf 9482770506747171569856) (lf 129755660517446) (lf 1335429)) (node (lf 61026049810471) (lf 1080971124496269356) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 8264961092519480180776) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150634525732254580904) (lf 108862053679174) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 3391803) (lf 1153051260133146692) (lf 11476770955)) (node (lf 135802505322647) (lf 1008918473160097827) (lf 135802505322647) (lf 135802505322647)) (node (lf 103366625961301253300994070) (lf 8265105211006091182126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114718383) (lf 7305793433487435923464) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691241495) (lf 3375473) (lf 3691241495) (lf 3691241495)) (node (lf 4362592311) (lf 131952938975276) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 9150548940839411433544) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 17181032462) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125905692598437) (lf 15033983072) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 136355548954736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 85221680922638) (lf 7047258181) (lf 7047258181)) (node (lf 9445854497302812229816) (lf 11006165028) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 17181769832) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 1080971124630487086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130856783528134) (lf 9150503887250951602216) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930605) (lf 17180524571) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758734477) (lf 3293509) (lf 140753998102608) (lf 13758734477)) (node (lf 136902151184553) (lf 1135024764781297750) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076770979996205891734) (lf 8265105214304626065460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153054011731837160) (lf 8707836055084459556872) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7896026205551422750854) (lf 3506553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 105565196386356) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 9298276018015710412876) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672183) (lf 17181081620) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88859811120685952352403462) (lf 783715955963707422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7379481342685233922078) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 16845668388) (lf 15369543845) (lf 15369543845)) (node (lf 14020088513050138345532) (lf 1098979475154960420) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 1044943977549987910) (lf 13221798021)) (node (lf 101716973740181) (lf 900819991971561526) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 9371765739143089799212) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 1130538762373087342) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745353871) (lf 3359063) (lf 11745353871) (lf 11745353871)) (node (lf 94905178124558540946620442) (lf 1144052854756982908) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16711885015) (lf 9150503894947532996662) (lf 16711885015) (lf 16711885015)) (node (lf 68727329415221) (lf 17181016076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960965571011592206) (lf 3539327) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197728441) (lf 138550679928886) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348688) (lf 138005219033115) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372058511608756486326) (lf 90170020102166) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400875) (lf 1116982328389730334) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 7896071241543333707806) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 13288824902) (lf 16577847527) (lf 16577847527)) (node (lf 141304358953199) (lf 14496235558) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 1108019661100728436) (lf 10134610055)) (node (lf 1499191) (lf 1144019869408149568) (lf 1499191) (lf 1499191)) (node (lf 14564237461) (lf 9372080991117006307372) (lf 14564237461) (lf 14564237461)) (node (lf 69826438324271) (lf 9127116808) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 3539297) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150015983770) (lf 100066832859176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007711) (lf 9371846814931498893376) (lf 1007711) (lf 1007711)) (node (lf 139104933028069) (lf 1153051256375050252) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 303139) (lf 12886237248) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 139651399532616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990885) (lf 1130533257969762312) (lf 1990885) (lf 1990885)) (node (lf 141303956299993) (lf 17181098006) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 90673421238057828838834188) (lf 1008898686447255592) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 8855446048566051340318) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 2097179) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304358969537) (lf 14497022040) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 15570108496) (lf 1335431)) (node (lf 11142112669538808283150) (lf 1144008874291871788) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062970472097464516) (lf 7896071247040891846696) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 109412288176133265261412394) (lf 1044943975603830854) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624500363) (lf 3350935) (lf 1107994367903793222) (lf 13624500363)) (node (lf 1107986675685277846) (lf 1117004868713644108) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 119311441748167) (lf 9150666020136072118318) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946257) (lf 1153029265873731592) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 3178869) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 9298239987019668127816) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 1153040261392826382) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 16644333688) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 139654620758136) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 10403086356) (lf 7852564549) (lf 7852564549)) (node (lf 2056315) (lf 1071946878649942052) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 134156391448686) (lf 2483200005)) (node (lf 12282388627) (lf 1144009973803499566) (lf 12282388627) (lf 12282388627)) (node (lf 130856783495310) (lf 8855401018067335692328) (lf 130856783495310) (lf 130856783495310)) (node (lf 68726792233005) (lf 1130531064315183192) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750411) (lf 3227975) (lf 25840603750411) (lf 25840603750411)) (node (lf 1116998273120780456) (lf 1080987066810892384) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526963769431) (lf 9371954894725486215220) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753663541480) (lf 828744804203675660) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5972860937) (lf 3391869) (lf 5972860937) (lf 5972860937)) (node (lf 9371810785588483047582) (lf 123157382692916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321431) (lf 9150666042126304673878) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421719) (lf 7305793440084505690132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727112241161) (lf 864780749256523806) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9371729702649489375262) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1269798) (lf 7986815079) (lf 7986815079)) (node (lf 141304224653533) (lf 8781532974780047196196) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 127555697705040) (lf 1543577607)) (node (lf 103916265447573) (lf 963870381587324982) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 9371846803936382615596) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 81372987424776) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222795) (lf 3539287) (lf 11745222795) (lf 11745222795)) (node (lf 1548443) (lf 98966650126366) (lf 1548443) (lf 1548443)) (node (lf 15101272265) (lf 9298122883533751631926) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250681444) (lf 7969876222341210996748) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671546511) (lf 13087522846) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 117660629778496) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 10402988040) (lf 17248821471) (lf 17248821471)) (node (lf 66528440295513) (lf 9002749780780306956310) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7181033515) (lf 1144003926154002462) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125705) (lf 9150485867354883948574) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 14496784472) (lf 1908841) (lf 1908841)) (node (lf 141304358887615) (lf 16375513126) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3359023) (lf 8560181070686570725444) (lf 1122313)) (node (lf 65424633159703) (lf 963880277192015939) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443285653) (lf 8264961095818015064110) (lf 16443285653) (lf 16443285653)) (node (lf 140203907735783) (lf 107761266884616) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 3309923) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 123156577386536) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 9298077853035035983936) (lf 1827037) (lf 1827037)) (node (lf 136905641205941) (lf 828752500919402510) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351843) (lf 13422362691) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 136353133035596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 698140415009931276) (lf 1990887) (lf 1990887)) (node (lf 136905775325369) (lf 1044936278686892054) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103915460010125) (lf 810742501865848876) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 9298239963929923944478) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 16845832272) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304224751857) (lf 16376070260) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597579) (lf 3227907) (lf 2097232) (lf 1597579)) (node (lf 130854635823274) (lf 864786796906020910) (lf 130854635823274) (lf 130854635823274)) (node (lf 1062970472097415308) (lf 7896107275837910876200) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943819) (lf 140750776918086) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206988890263601156) (lf 3473729) (lf 1153040265150922822) (lf 1206988890263601156)) (node (lf 101717107974313) (lf 1144026466477916236) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415303) (lf 7084369478396991160372) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662171752) (lf 9002902895471056437256) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118208171532423) (lf 3162487) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 112161863598126) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 9372081006510169096264) (lf 15101305037) (lf 15101305037)) (node (lf 69826975031351) (lf 90169885884436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113757855906) (lf 16912449603) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 6420241643651337650206) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 140747891441684) (lf 16443580645) (lf 16443580645)) (node (lf 2072827) (lf 11006509092) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3211535) (lf 17181884534) (lf 10000343173)) (node (lf 1482805) (lf 918833290969448500) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 9150593959243499175976) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 1130533264412213352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1215997190170861578) (lf 3375433) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 499755) (lf 1144037461594194016) (lf 499755) (lf 499755)) (node (lf 8120901719) (lf 8855301946572114755638) (lf 8120901719) (lf 8120901719)) (node (lf 16577896691) (lf 8560027917512914272268) (lf 16577896691) (lf 16577896691))) (node (node (lf 153937533632520) (lf 3506557) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028284) (lf 139650057355316) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587351) (lf 9298276037806919712880) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323383) (lf 1153030366190682132) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 128105521160357) (lf 918823944785068062) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 7084369466302363254814) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 138004279394342) (lf 7449927751) (lf 7449927751)) (node (lf 9445872513899808129212) (lf 8560181053094384680996) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 1044953873154637912) (lf 2617368583)) (node (lf 134702591025301) (lf 1116992774085738550) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449555) (lf 9371864818334892130348) (lf 16443449555) (lf 16443449555)) (node (lf 8855504637150434525356) (lf 675614713446580232) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9597722761) (lf 3391835) (lf 9597722761) (lf 9597722761)) (node (lf 1564827) (lf 112160789856286) (lf 1564827) (lf 1564827)) (node (lf 1117015867454570696) (lf 9150666024534118629430) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13724936101522781798452) (lf 8707754992490189996044) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14966841503) (lf 11678277678) (lf 14966841503) (lf 14966841503)) (node (lf 1614019) (lf 138551351017536) (lf 1614019) (lf 1614019)) (node (lf 17248821465) (lf 1130511267736879112) (lf 17248821465) (lf 17248821465)) (node (lf 1693419988264583256) (lf 12349259798) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11745452171) (lf 783718705078321192) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 9150503881753393463326) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 15838961772) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099197104318) (lf 12348686374) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13490004103) (lf 3375413) (lf 1044942872669454404) (lf 13490004103)) (node (lf 11437512780695877238806) (lf 1117002669690388552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098997070428668052) (lf 9371810776238875213870) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140203907735727) (lf 127552476479496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3556941829) (lf 3228009) (lf 3556941829) (lf 3556941829)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 9371909865326282195008) (lf 1810587) (lf 1810587)) (node (lf 16980549813) (lf 8781388847497343172622) (lf 16980549813) (lf 16980549813))) (node (node (lf 29140078370853) (lf 13691805772) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369609413) (lf 131955757547606) (lf 15369609413) (lf 15369609413)) (node (lf 1925315) (lf 138001058463756) (lf 1925315) (lf 1925315)) (node (lf 136905641238713) (lf 7305793441184017317910) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 846771849111306380) (lf 900814494413422636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 7084324435803647606824) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1130512371275055172) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304224686273) (lf 13153992772) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p38998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21aa924c7250b0d491e02d922ca48b150c3f052438ac64692492c897124923ce49988f30ad149062e683d1247f1684307523d800602f291dc8b520dd48e61e88608a46f078417751aba35622a291ac02f243148ce0b885c504ee06b2918c1710b8e06b2917c5c3234948b61ac85c3090e0e3a915c6bd0e4548a62af84de920b2414435522782260e3a912d10d1169488e4708868a443140c20b521fa3a2229a90ec5cf0f9e470424ec57d0d21126624e84990a25486e8c788faa4330d5c2cb836e8963225c45e838c87170d641c544af895e1404258521788a212b290ac6bf0b56161a909c27723f5241644b89050bc548460ad91d6a41f2384419520d80d6022214cc5d300da0e8214bc29705b60a62905c59f0efa183a904c59f0efe183a8fdc17123f5481e020806d0111481605c920390ca21064908840a40312841d051ff801a002409251fd8012049a8fdc5bb00c606b23b5c6bf0ed61d2a8fcc72d0e5e04a2136c191020609a613682d304d147de0a1879b0a5a0c843e490c302a147d629e8393095147ce2a1867d0fb144661999118825b13f427b832f0fb904a609680150251247e39791548e4316dc2c686bd0bc223ec498891f0e4147c60bb8047033947be189852f230547b61f984308ccb03bc08246618cca15b433051eb927a21d648a8874a3d316e42f351e783a2086a8f2c5af0349478e14581c6a3c3119428951df8c321a428eec6bf0e05476e35f85ab0e050a26144828505dd47661958290a3af03bc09351d58ad615b434850d184361e6c86851d3912e24128e8c93111660e328e7c6bf2381473630c8662a3971e843cf880e8e9b43e417786c504791d263a485770e991a5680c901b0d2a405a8cac2cf232a24d28e4c325223d471e4a78895859e229444a51c584fa470e4a48889925a22228e0c5cf0f9e1d1a3ebc7d7064a1a428dfc4530d9146f645a8919926624628ddc24f020946e60bc81db004946de3e78690a34b016c8d2506f8b8e0e361ac838ca0c741bc3ac9062a36b0d64033838e90bb16640c486df10ba246e486891aa36708c417751b18eaa417a8d7c8f1105d46b629c843090b301ec42c91ab926620c28d4c8f111f5469e8c788c6a34b0d641c691a380f622cc498882ea34337a43a98deca33f0f241d78d60a33b076410e519b8b0e1e8c3618512a33317243055197859e22648cac945111924de188833c904b24dc41288e50a9924ae49d875f104f209c495519385ee1eaa8c8c1a71fa10db61ab836c87130d641c4518f926222ca8c6c4ff0a2210620c2c16f03091eae3cc87aa8f531e643d4518b8f320bec3d546c18f461b028c4c3570b1e0eec1b6485b9076216a360c6c10a25461e37f87bca30b151c19a87dea30745c42a651818a460dcc20c517f8f4214fc3a087dca2fb050c18c810f02a145ee30086b8a28f0c448a351798df61ba42c351778f361c3c3e2517585fa18dc3d751738a9e45c61a0916f91d623b445047bf8f420ca429d87f50fba173c18185210f7e18648b0516b8a7645aa8b6c79f0a4a1bc43e050cb8a3618b4865516b8f421fd48b4c3290fbd459e248916591a6213a8b1c5270f7d45863cf87bd0f7e1afc2d28586903b05dc02085ad04ba06f40d1481b800e207440d515f8f421c943ee85010d9145762a787cb22b7250c4714849925a21228acc3330fc1455e2c88184a2ab0cbc3ed5153893e0e82239c46308e6144a8a8c59f0c15453e11c82eea29b148c20d514b8df21e428a4c2310525451e17b8340a28b006c093514381de04aa3f0c7a10fc145061af8177009e009289fc4510a2544f62918512a27716bc0278384915f238445751399266216289bc23f056544d607882ee8133052404c5133a20a0dba46dc90d11b544c628f912187e61062425d121109544be3338222a25b449c177482d909620b4471854ea25716a432f51299ede0d4c7af512781ea0492892c0ef0249448e06e8222a2432514471511f83b2088a88ec52308f5446e885854ea2331e842a1868f0fbd445e22884809077248441d51158fd21fbc697490b9242242a889c51f083144462908307221f1e7c3df510d926622a2467c945119d21c649c8870a217432447248d591da2352469c82711a5442618090f6a20f181c1f648d9915224cc46c47db8f421f6a882c8a9126623f2881c6d105f61eb2880c5db02fe3e8a87fc6190cb943f6441892d1275184e0ec821e8c2318442b586129227173c3a348299052244a87dc9431269089e14d82e3044d43e60bc817b05dd43de0ec8204a1eb0fdc28950f38f3e0c2432c87c0a1e3176c35150ef861e4352876d0d9067943ae0c590e9860a07fa440c9391101439e1b183650a25439612690de9223244435250e38c5e07b2870c2f716d9437e0ec830505dd437607d813aa1b71e64368833d0f564366864889aa1af20b4467849098eb0c441878c74a1ab08ac13e50d390ae23c6498886091470d141a1482b9056228a40cc81911e215a2868c7cb129621ee48a887a90ef251443b50cf81de0092866c45108f9432e35087af12232444864c939126d431e44c90c5928a212a861c94d10a723b44294943928a250a860c2d3052542fe1828200a17b0d041a2c943128a22621a1c34505760d0a2a9c1430a5e0c4c0a845518aa613842a850bb861e0d0a85cc62305d2144a85bc3f9085d) (ReplayFast.packedGroup 6 0x49c0a58c811dea4acc7c84fc388020db27c8c0611d723e44957808b017620fc420910d116e3eee937836c990301ac640892d1f3924ce0358c81125a119c0218f9f1266455c7cf8fc3074a3eea95ac77d09013be677d83a51df132066408ef49f2b205c4534c8180d6119c0068127029632047cf8043007a461c0138f94a55310fc6114f959f3a01849598eb91f223e540459103255202ea959c06120de22dc42080bb01163aea640cf9f08ce0034021803d230e01ac911812702560cb42a28435044a0fcc77a8f8f1f4e3e6c75d821508023202957ceb908023e4275fd10524fd3af675f83bb1d79484693f858f007223f47ded10d2499119e035808908ce3ece0e18f9888cf01ac04480e508ce3ecc0d88f9d1f1e3ef48ba8f1f04de450a7ded2af06b23bd47c78ebb02e241bc8ba808b006222f4137882301d204aa7d9c1b10742488c2d984999dea3e3c7d38ebb00be3eca233cf9f240601ac1b083a1244615ec23380ef242200941fd843488cf3e7c0358089074245dc0e3856b244636bc6d6918708ba119c1c28fbd09b2126293fc58f0bc9488e2e883a0a42b3bf41d78efaa4073e741d78fa2a3773bf41dd8ef8a3633e541dd8f90a30f3e8c1dd8f9a9f7b137c15387810252151421a84fb07e63ef28bbcfa1078a3e8a8bad06f22d7488c91851578abe1e0c26f51038802462249cc93920dd438e2d38384a19700c440d50b98bfa1dcc3be86c90b0d3ef61c284809f6b140428484309f67022c10a8945817a480c0d54939917a21ac0d5493392663ef41d28fb492670ee41d68fb2924713dc4914925924a06ba498c53923d924b62e683a0924713ec218492186be49fa42ec16f10b924563cc90ca8e431d4c390490d8f4a42e2484c2fd21c5241e1af921491f303c48dd48f78ea646c247ac16f22ad23b63cc917491d71e7c8c347bf8f7e45aa470c53122ed05360a1814c82a7050c0a947b18f321ec20c1c16f030506260b78188830f05bc0c3436986ae0da21b5c35706d50dc61ab837082ab050c0aa4151828605420a7c143029d06be0b881ae871f0d641c741ab82e206aa3e3c79b0f8d1f363cd87cc8f931e6c3e447c58f361f12452c79922051eb63cc87ac87230d641c847af8f321eba3e5c79b0f950dbe1df836e90ab229442a48c591da23aa44bc8ed1189208e44b8822906b225c41a482191c2208245dc8e11175210e470884291bb245446e4883925a220a436c92d10d9223e49c888e903f24e440f48c39272230a30bc9450c2d13d64a284f4910b2514442422f921a08ba46fc90d1245232e49088ca907324cc41c48179262205a30bc9070c2d237648486168ad323e42b4489391ee15a2448c8f50ad113d646e84f4911f237c27a42cf91260b3a43ec891059d207e44782ce845f21f41174007903e001a40bc817000d208641080069047208c00352b18afa1972918c06724610a661b08298a48f0ed492351e582ee47928dfc7a3237d47ce3d091f2a0df019c83751638f3e458a8b4c7a122d103e60a380f88d931e8c36441e382f2078a3ecc7a10fb11f763d087dc8fbf1e843ef41a582ee06920d1c1770345067e0bb819e834305dc0d046238f4a188a3dec79f0f791eee3cf87ba8f731e7c3dc43a186c20e8211ec17b047906760bb819c82c305140b047c18f3e1f021c2c35f07094a1e2a19286a507174c941517f865e45fa8c2c7a1230944ee1af913aa1e7149c87952af80c2019c77952ad85c60b7414952ab88a212a2954c83d114d030e0618024a533204c37888108ed7129c2e9820985161daa0d6c5bb02e24a640d6420384060b5410452a789f610d20fec1fd05dd4a9604580bc86df00e41b7525387ae0d8424f8298a44f186432d51e982b20492459c5a724a521860b885b906b247a447d893110c222cc91381aca547038c219486b912e21aa950c7cf0e914a7e1f9841aa523173c94851a9a352179294ec619216d12c62dc84b0a53714fc8ac5299a352179a90dd21b0bc94a361f9842ea4531e1c914436f86ae163c1b751e186b24a3223ac47523c14a5e0b8821503554a56017807aa52705c40d652918f9e1d12947c5b907194a36244838ea517097c1a982b88123024428952898c36144a419c8e1106601ea899c357005e44ca8e9c83523a61792943c68f22b14806039920088c3118428952858852144a941c36100e6129c1d052818a4611f293fc04d070a11d421b515d8a5a457221bc3f30a2510ce2198503086d49f62cb86dc907b24c441e449987e612649278512a4f700fc044527982ae049a93bc54321cd22364a2888d059d107e291841ea473173491c52758d7a1d5439152738a721582935c6bf0e89492e935924aa4e3167430c86a70cbd49be2b1838c924b480c05e44838e462494435447f88fe13e4241526d860207fa935c0bd108222da934c5cb0c15499e2848503095148ee171821c915322a449980672475499616a821ca4c715bc3a2523f87be48fa930c28b0255494e1af804924a5497e14582b6849f095c12782eea4bb0fcc21a46398c2a18e292dc5a10c1548062e6836107aa480292cc5790af60092141c28305dd488e91188baa4af157c1f2525586c2167402483d124a710541c244138826103428952398b4248e2928c53d0a25493e2aa84dea49b0d5c1b7515386c2172c1ea9152a49716fc1c644b18962)) (q (ReplayFast.packedGroup 6 0xe742c35349834e09ea98bc56f262d4d1e327910ea68b24fc462854aa68719440578204a68347ac0f4533f863e0c845d7533d86421f248618152a6774324452533984d64cde1718200a66b0b7410053338c6e2e42998c75f265f209c4a4532d88be144a995c71f0f914ca6089827ca64f0c6c992c7110f914c8e115888c91ab23544a64897912e24fa990c5ad033d4c7e1b38406a63b11f498dc4792633013487153178afa196a98ac04b03394c4e083870505293d762d1819e9cbf3d74989806700ca397a989cf5d1ce2018c7324f5d80ae016402d8f5ca623168c02081a0a4df0f64937530b8b3e4c2a490c5a11241433e03790cea61f03cc082530d8b2200b4418882f227223c447a8187257a0be40e8887d8b76016495e929304560c5c10d887b10f94c2e2e486ab0ef2182a984c53b0fb9084e2c8802d0b760154418882f227223c447a8187257a4a4c11582f9041a084c446886f03d94c1e44c8340a26f44dc0c3530590d20e8c41952f980964be2960c59b25814c0e02380e6a603012c2d6826103454bfe03d8fbd9f7a20c28e9c59123a601ea97ec49b092e144a97dc21525793bde2da8ef6a5cb1684972528588464a1297cc1bf0b46096e12d81a2a5ef167c3bc8608a5eb166c1b652ed8b8200a49764fc38b363f0a979c5bf00524692978c23105294bbe2e0805925db085403d91af03554bae2df91a4a5d344341b552e78b9a1e241ea860ea5cb0f441c252e387c201040e0920ca5c316b40d152df8082022296ec30521ed4b6e057841ea5b3168c0d052d78a460fcc072841aa4a3114492852d58a464a7a961c5c925854b4e2d781a2a5a30b7410252cf8b5e0682966c04103394b2e29e925ca59314f425452c7a272061a960c03b24994af62dd81b703554ace89083f309ee10ba950c0ef0186475a75fcebf016d48ae196829488c311ac23051e180ca478290fc14b02d53c0e0fa861d1e05486e19183549f7700d42008fbaa42b153444788e49f77111c46488c7221a463c7dd52038d323e9a8fdc23104c546ee23b8264a36308e48df518783c2161a060c5010a1210d205fc0c1000a02fa8bbc5070a2210c28abc5750cb5432e2a28160869f09641a782b89e07023c0f1403180623bd277ec4c522ad00c60188f8e90770414233c6f908f102960728eba806320ec01883a321963d3c05283df1f36039483788b502e201841ac92b31d76022c01a81091035029601883a310763e7c03080a51f420f740728466814b00c41d1883b1f3e3e8c1c390cb1e9e12d41f180a50eae1d647d58fa91dfa3eb2052c489074641bc03088b911b6171c2648f991f5a0e8c8c788fb1e063e9445b884101ca3aec04580bd042a3e9c30c86a9014a34dc2f0877b0b1a3ea2052c6930b4e22d441c843f014a07941b9865ea19741bc45a817100c20d6403580e525663aec0a5808b23ae049c78f80e92195455e25c8d3690773e7c0188f9d07b20f4c0728f9b1d76100404580351f4602dc455883b0141440e0a58fc78a9205aa7e2c5c90b3a1a9c3054fbf87fe46227dcd2b7088d3ede83791a708893e562918f5987e6105a7abc32f05dd3d5629087b89ea7248c9394f038b161a6c2f04f0184be11e277fc51d08f53bf677984329df31dc49504ef7871a1a6490d4ef38d7e1d949484ef18a3e105a75ec52322412f061f9918088cf3e8c7cd921f1d750a6608080f8816f00d488140319dea3e3c5e080611f3e0d64233829900623ecc93781710b8e41bc45a88b7117a232c4358f4f01ca4acc0878109086606bc2e480b71d76206c01a8f9b0b423d4430683fd0d26111a5e0c03124de3e7224cc11302222f02018cef50532119c7cf849901ca3d3c7ce8f991f1e0d6402e81711d7a41bc95988b5117222f408781090222237c43581af016e3e8c75d881b257a00c47cd8f1f08ee3ea4778875908de3e82778cd0f1f5a1dc49158faa8933119c7cf806d093202240138043007a00fc7a7805d1f463e3c7cd8ebb1e3e05c41ab808b220603ac7ca449980da488c1d085b303621262492c545120b0cb40b0449981ca126214cc9251de6119c4928ef122ee3e7c031829924de3bec77c85c70b423d441fe89051dee1e2496284df0c223c0c2a4869309160e448d384489def249477b490588ce24947788f9f22ee0a640e18ef68533485477e91bb00da0a6491185bb008611b47818eff01123c0413b87530d3206c42c6890523f524968bb892522ae3eb2003c00701793d460218f4d8b420e12492c92524063e7a75ec5bb0b8e3efa492d17708ce3e7c0368299125a488c1d085b31e9a01747a88089008600f48d88ebd01163d4c10a89251f8e0eec7dc4f539f8a0eec7db4f519f3e45dc036892d24460e84960856b230e010c1c283f3086a14e42a284df055e05aa7a6cf511ea63d347ac8f55008611b402f8699042a02247ab81b10b1a1d4c48281aaa58301b449681c70112010c8c351779f3e45dc960492584ee2492962c5cb0eea183a8bbc06d125a45da961c6ab0c114b067d083ad1f394afe2e5876724d53ebe3688fae800f21040034f519ea60eec7a852bd806a16e48819225071d4aee23d92b98a12106290fc035220616e490f52b7919622aa957c5a7253d49be036892c9f23151c0b04c8187ee0262113c32b044d24ce171829a88cf3e7c0358467001a009c021803d1266) (q (ReplayFast.packedGroup 6 0x1674288850725ce355c7e18dcf07b2183435380e308693f0e7e183ad1ba53f0e25a92e71aae35ec0bb8dad0066329c09788a71b8a4ba46e58fc31ba54ba692c84ff0a1a48fc1ef877f24f611f2097cdb700ce171c0a38145231e4784916838f1b4637ac242812f05163712973c1771b5a36dc0d98958a4b3051c0a49258994f4fdc65392e90362067c973859d09fe1434a0a860b1be21de423c4ca7994e355c97481b127ee372c6bd819f0a22141c6e983bd27f20f546e7805b2826172421754138b3a3eec34994130c154fe60cf92e903621674a0c92e78a22141c2e485cd085d329e0cf93f725d206c49fc8dd707c2372c0208dad007e0b5c17481ff0b3a35ec6e9918d08022c240bf92e71b9e0e9465352e7a5ce3712653c59d09fe143465384810dfe482ca08c5750cc54fe601f84ff0a1a12d423d52e9a5d2375c9fb8dcb1af64fe46ab8dd328160f04013804b1b5a3f0c458883500f6503e02c8db6a81704dc6cb53f9a5d24fdc27f850d28154ba69fb8dcb004e35ec97485b30b9a373c9fc8d5707c2374c8c68401074a020460e52e9a7ee372c013819f1af60ba416b92e9007e012c6ab81ff1b5a503c6f18dd3077a4bcc7e18dcf1162480441a8da300ae01eaa07c59d0a2213fc35386190832197a974d3f71b96009c0cf8d7b281e507c1d183d507c2373c6e98d5700b6100403d92e91061503e6cb93f71b9635ec6f1940f0082355c6e983bd25e650446e7540fa7ee067c2ce805107c25084a0a819ea7ef067c2ce804f008601346d68d5727ee503c1ed941b282a5086a098608a83f003c008859d05ca143485cc6a70c32182485c860ca83b0ec48d2541b9b2e355c0a285b30b9a36dc6e780590262368ca0d848523fe09bc918886911760e42a0dc147028a049aa0cc60d282b1ab46f853f7836636da624c3db0f12183a0cfd3f7033e372ca07804f009a35ec6ef8dad03ce365c16b82e9040a144427f82e50836374c201846d1bce09ac1228c48a8271e0c6f85411a40204c46d1540f809a365c02194111aad067e6bd8ddf27ee0b5c17482050a2213fc1b38593080a1074a0781e71b5a01040258d571b2e067ca08c1371bad067e02580411aae0d9c01384ff0a1a5044a09836d114e23c4a0a819f282f16b424054158096365c0208d57028e05140d881311b4647fc093826f094236dc9188dcea8270f0c6ed8f5d037e3712a08c0411aae012c16b82e50322066ca0983c30756376c6e785cd25ce5044133541396c6012c6cb80411aae051c0a281311b4637148ff8127053a13440b5541187460f049058dd6a81f13fc2888367083a35ec6ef840505ae0ba41028b08831306249ff885ea81b010ca05c03f08f550262cf877d0c11501e1e4842b1c2d501603b80e6a80714bc9ec53ff915e0dc29fbc2d705d2081428884ff1bbe35ec9fb841b1b5a079c9ff84031ba54fde6bd8ddf05ae0ba41028511028e13fc0a481772282500c012841d1b9606c41b084050b2600d46e7940514ea0db404388b11aae20d49fb540587520eac6ed81c11aad500e0a38149280547461d191d0a35f46bc03d5403834205dc2b88024a8030c4c19f53ff828e05245018a0500494ff61e983d103914fee04381c8a7f30eac8d253f780b601ea9fac111029d23ae292830711d518f631e86490b0d4fce2d385a508f14fc628c935ea7df222444e53ed8f4a4fae30f8512a7d305e410e53e78232047c01253e583be088a9f1c35f06c6105a9f0c6470c76161a37ec6eb0dfa161a9efc52d264a456c2a64cff8a5614b467f532586364c929eec84b0aa14f6e284850309594f660a981f1909615320f5c1f1057e07aa21cc943218a0c849d181530cce02d421c53d788a214f41c984cd23ea12ac382810723ed4f56193833510254f4e83f8ea50756424a9e8c3a5077a3a129e7c3bd07763aca9e6d0851d2e0f2484653cb819a0e7c21953c98cda40c20f6c2f503d94f1e2d681a4a78b1a3c11053c386660896396853f0fb9088611282dd04414f06069868104454efe3f5872d23e54ef603883a091db145c9a288eca777193420b53b98fe24ede33f93b0a76b4ab410f53b38b4606929d8c3330fbd4e4636882fd0c5e1eac49d893d110621d49c853af868a1f229cec52127394eb628c88a4a7570e7c8f653a98606443a9d3c1d1034e08629d2c66d27470c8429a87caa743176c3b1539f87f602629cec801221d12762bb849ca737146c3d753998f361c4411591c70f914cbe3af932f0f9144be05a912ea72f3eb481a93958b52067a9c9c72f0fb943f687e8248a72305fc0f482cb04914e3e33687c6a71b1f3c149538b845609229c4d28308654e1e0cf85ad0b521f029c2c62503d94c96296932483db07440f653838a3623b29c0c68101a610d29bfc7f926fb1bcc3de537b8cce1f2a9bcc3fb018e02629bbc7390e7e4dd6325863f0b0d4d4e2989352a6e70c543e4537191aa1242497c8c5125d4d561849354a6d302ac9b4536f83b2034c347833304454db60c58262a6d719b43e55369814e00929b3c18b03894d961188266a6c7140c20d53618a6a4c9a9afc33d26bb43643d74897912e101a8e1c27d23861f229adc889109d4d562909354a6b3250c3e54fd183663f429abc0cb04394d563fe9346a6a71c3c3e4535183fe16a40d1491192221ea29a7c18b04c94d3622884aaa697) (ReplayFast.packedGroup 6 0x20be0708084882b034c10e436f8b8e24e2109c00f0022167416b84ff0c321a9c2c386912876196c058865c80af01dc6ef88bb00ae0e8c459836f00ae22ec6ef83a3116638241de8e2680af015c6ed414182ee011c01240579ba622ec20a8045001235cc4f29421028201ec02c80571b2a36845798d5c828322ec20a80471ae6026c6d68db700b21644a1088312272061c47a82f9105e23c40a091d3257a352434c81d1042621f220ac8bb1ae6217ca108d791bbe20c4886841490bf35cc45d9421029202cc0f28d7711ea217c9078d7980f6016402a80e11b1d35de6ef8149016607ec6d64d739176329c6ef49e5917650846ef81491b9e016c653807b1062443489c8d73082a02cc0248fc313c910561fe84151ba646246e54d73a842377c0f281fb11ea36b2653c149004e00bc0168dcb1b5a10540fd80b291775084a1888bb1c2e329c6bc8dbb25e6370a653d4311c2e376c70d85bb284246946e748bb9bb650c4a1a9407010a01bc02994211b4e21a490788bb00f6329c014802b1b0635dc6b9846f0b7247846c24da7a84250c4a1a94071b4e16e48d28e1b805235ea6d3d421286250d4a1e8ddf010a01bc6dd8da72426386c2e794371c3950f60658084a80f501c71383b71c1d50eea1c943722c150e628382df05ca143436487b30fb950de30c87cf0d521a4270bce17076e0ec47134e179c2e0f247075435a86245daa19c5c1035608546c8543180ee021403880e6a237446c3d754219bbe06c4a10942727f150be1508128a84f011ca135421a84250b27ddc59d0f0a3eeaa16cdb71b5a06cc6ab542b88e21ef2a14c7410535509e2d481fb034149a63ba9268a347051c0a491a2a84b051c0a4857f0b020092a10d4212847039404254218a22141c9fbc06927ed507e1d1924c9f7b0e8c7de50d3a1a60612a0dc3d12585216642c8184a83306cc03d4945842a17044a251d383660f242dd91d2a82b14d40a954078762501a95bd2b706d9162e2c581b70bc917862f09105016d504e863833ea81f226c19d53f98a22141c04293f927ee039a9fcc0cd01094fde0368430a67b14d49b090c322f94c3606680e6a5cf0ec49794d53810a4b9c0668d52a173167400b801905ca14342e490b8a5cf02d407352598b8e0e428d1c5710ae600928a0c361085d001620080049f771ab43054f01828e05241af8043004920e63f187bc833f144428380e30861028e1c3819e800b0e9401a84471f76232400288390145379e06980e69b7b1b8c3644d818a6a4cf26aec1371b79329e014802f1b01216e42d80a290c3016c8d1924686df0dbc1e183c91c010dbe6b183bb1ab9067e2888507085d04be0268664810b3714042812f1bb6051c0a2836f024e0494137828b1b6e37ac430930d25ce3f0c3ab81ad194e016447e8d57221a067a430c50d096a141c25483611bd61d5c0a3814927ee00940bb8dad0b2206d40d6805900be355c0718d9086df02146d1836f1bce21846db4de7896a49646cbc14709fe1434780810490c3368c031812f1bb602141b793f7028e05241af9141004a36b42c881b512ea04d40998d571b2e0f4c23b8dcf1bce1d6443053f7878a374a1b7c36f01094c361e583bf1aae010c6e552e7836a06dc6d680411aad0dbe6d1836f007e49660998d9686df0dbc6d14ca78b6e1d5c2f3436f826a355a0cfc043007e372c1b78d96810b02140978ddb033e329c6ab419f810a067c0978ddb008236b40da8db6994f06dc6db4085825e376c0cf8085194e355c1e48dd2994f010c6e583bb1ba52bce0a381450942049a042c19f1af6144427f8ca70086372c6e9841908022bcc0428b62994f04bc6ed819f1f86009c6eb8d57281e329c03d4fc38b1e16446e5804f1b59329e4189139221a009c9268dcb009e49646d649e5a49a372a36cc19503fd067e6eb812f1bb635ec0cf82e9028e0b5c0a48dd30db200940bb85730b0207fc6d68db7006616442dd81b5194e27947e185e511fa44e492cc18708de11b46cb82451bcd3f0e0bb8dad24b20b5c17283a307920ebc6ab8dcf08de11b492983a11b2e09ac6f38deb099e09143a98a4693cb067c0978ddb0292051c36c80250ae6160416b82e902ee07fc6db85bb1b5a06d46538dd324b20b94349865d1be21ecc6f389e507460ebc2ec8dcf08de0e846cb826b099e091452349e59ba6376c6f8869902ee36b46db81b51af600cc6a4814113ca355c02c807b01ce02d498649e59bb605dc6d68db7036a05141ee89e5038e157c1a9816a994f374c6bd851109fe372c20c83bb1d7e1a4c32f46d99ba604bc6ed8d7b033e144417482d709fe0d7c1b085710afe372c20c80b7077610044568a7512360f9c65386930cbe196c6f881ff0f4e1ecc6f386d9037a371236cc35f1b96163c2b889ed0346176c11f8a990db21dbc35e8dea994f02dc45588cb08020eec223412f8a22051c27f8149194e04bc012835f1ba610646bd835f1b9610044bf412f825e375c16b82e902ee07fc2c0819f0b3a144427f8fc30832505432f4fc382ee36b416b82e508de365c2368de704d609144b2412f9af605dc6d6803305ae0ba40ff8581194e49640cf859d1f8606c497383a30c0a197c8c693fd07be373c6ab805b025e20bc03d52e98de21ef2973c17705ae0ba40ff85810b3a13fca0a865d0c121bc43de87851b893f0e6539259033e)))) (q (q (ReplayFast.packedGroup 6 0x4e3a13dc27b0f8d4e26182938904c553460c58202a99f1a2c8ac54718d161a14a38540f8ca2080a6aed1850ce235720f6c1ed05ea21c4a0754cd872a0f92a35d46b0955532e38287e0a9930e4c1f254c7a1ce4582a62c17d04c9530e3d9826881b319f406c54c18a864972a5fc64d22c552f633394bb8e0a50faa5cc0b524b952de1c98432a92f0b6ca4b54b59f2252ce8618150a6273e449898150a963151434080dd24b952be0ec83330cfe087aa56c67f230944be9d1912f28294d8e27b9362a8f31a3ca3c54ab8f4a077417754a9860a065c37b8264a94f199c05a92ca9b97372c10c54a58cce1acaa51c72f2909528631781d103d103662a187de81870364061549f876e415aa4ec6030316071aa18c229111909ee165820f04f5378ea188de2a937051c11990dea9332c8c0d38af6a8b317dc0cb9458a92f0b8c10f54958d961d7aa22c5232889524e1899491a82636eaa47c373083d52368638152a91718641004251860a0b8c12881fea48b0cbc9225489822604eaa43c1a71f9552162a187dca9070b8c16a82e9230d520617182d504c9335666a8111178951fe11a86c8a8fb0994133804b0341282e5048a0b0b0d2ae655b8ab90b0d316e3178c5aa8f7146c5b95479866651de06e911ea5371cb494d547587f2188aa39c233004951c618290df21f208d42c353f58a460dcc9fa8478a8df212409e54378e7e50daa36c523082d51ae284842ea8d3174c3a5546786661e8439f8739230f43e48c382eea8cb45f4571545f8622517a9bbc67d0a860cbc9bb87e0a8c70adca30c18b0391517e1878c76a8bb08d4177545b86be0d841f1545986f21c042d854578ade15ac3a55455846a09aaa29d38904d5514617790f903ba161a8a0c363228151061829440a89f504c8be544d803604aa361c6c30b0d512e0348d56a1cb0764182805721ca07faa24c2cb0431511e083827ca88b0dcc20b40938126078aa21c19504055106100824d849a0bbaa1fc547066a1f82a1ec107027150ee3458586a86f1ce42c3543588a611e2a19c7eb22314ebe26d93aea8631cbc94350ed861e43b2a0dc6672309502e19682eea80f04542998150a7eb142420b539b8c5a4e6a9f8c1d9217d4ebe1b9847ea73b1ccc149538985c6081a399c7290e66161a9b5c22904cd4d3e33986790b0d48ae118922aa66f14f421a532b860a065c33dc1d9040119d633a867b0b0d45763cd915c928b017c4a2458b8b76162a988c2f727e121861da8860a49701849254ef7875e3bda75fc3bb1d7d4bee18f936a9c030fcc70049e58b1a279249cc59912714bd62d0941aa5e714cc9fa4c498b423122976c305269d49e603792788f3b016497d434f8ef60d3a30bc79d0c2d23763ce88dc845f05d41174f918a6a3e4270dc31b1c354b3e29c925ca57b14e46ed4d8f860e363a6bdc5431af54abe28f929ea54b00ec97a52558b9e50da91ac3c12469492603591d6a1b70bdc86d5063a1da462a830d0630ea61d5c8304e098a8a3822205c5a9081548be02792cea3cb0c0c9ce51d383824c427a8c3df1ea146a602791e4a2cf0c8486289430a6a3e440a88705020e12b28a9c517087e153a85cd13b116607fa7e1c9411056451a7c8c3210f91386e298932a9c2f14c418a870f275e0d0a707c53b065e1f72704c33101ba0582702c52d0a99380695784189bfb1fcc8b44deb8a860cd406887e12712355a6f1c8152231249609089249bb7147c2b04dcfa2ce05426e5c9430f961f1c27882711119371616e82d10401370e21a84fb0ac136ee299811102a136de25c85509b4f14bc3cd854f22ba238c33390c5239202d40a94da18a9a456c3e44d97865608726cac547066a1f726c8d16f0a9d363e37987ba9b0b19f48c24d83860a4cdc1324d7b8d121cac3ec4d798cb2458a6bbc6830b0d35ce31286b49abb0cd42a391850fba19dc9244d57866a3e42205c04703f60692140c40b0822144a13fc281058a09fa6a9c05925793526937853d07b23d442918451086d343629183f324a1329e2e587730c1d2bce26384c5097e34320a0c14702920502527c49f0e9127962db87530bcd24e6122818691770dcc1f6485f80e62bca419d1a90355067e0cf8e131c1e0ee46fe419f833e38141d68e00833f0e9c1d28e2280af015c0cf806d2845015e02b8d56833f067c02b88bb1aa50dbe033836e842703940e240a38076166c0c2405780ae50846ef80a31b9e084c4f28a4f1bc624e4042883310bd293e6ef89e50146373c109942125d527960148ca71af524e605188bb8a22141c432c0e10861217e9178dea906717246f885110a0e50dc06d843084270ec46e940a39066028c6eb83c71ba5028e41983a3014601c46c88db700b2015ca108ddf2172378ca19821510ca210410992a51af5084e92a82131b9520ce05180711b2236dc02c80572842377c42f8dd707aa42e46f192ed286635ec4348ca71065217e05180731271028e1b080a300ae377c0a38149010a009492a8dcb0426217c45d4939826a368a45dcdc51bae365ca05485f9b6e0b7c172915324020f546f5829b1b4609dc52740a3801202140248dcb0146084e1de8dd28147028c6e78009010a009c02b94211bbe36dc1098de325de03846c842138b9a002404282e905be084c215821c814700240428ddf00ae508402d8db701461724109820b06dd) (q (ReplayFast.packedGroup 6 0x4a9e27b92a6aca70cac30955ad862a56b2b28c45b0d914fa619880dd27d144be8628943225d593e180864f0ffe5936292910eac97199c3e248bb8c0e136c45d564985e65572b23c665095958c61159630ac8b0e4c1f5564385f64e6ab20c6510d7158fe0bb81c6ac7b1fecb1dc2a506a94ba629292e8ac7308a414956378ff6588ab1ac8052c4558ce2b58690a38b044c8e256318f361c4413d55f9abf22262b12c7112c4958be187831519b958b6088813aa78f071c9e381caac4b0c6c0a185351b024e6405a9624ac571afc3a356298c4a4ea2b13c88d2c4b073c10e5623855e0d52b10c6ef0f71536e19794da8da70c8c15183548d9b1b343698568ac3f17342c3561d8a4e193494f561b8de21ee2b0cc7e51b09585e3f194f6ac2b1494a6356138a4a4582b08c6cb2c1f14943de560d9b2e0884171938ca76b0cac151960d10a625347c893a30e0a199c9da560d85460c8429a941502a202d40839605ac0a365ab05c32f0e5e58263f787dca9470cbca515607863243140a680b50439581617191d8a90b0cbc39787ef29094f1e02093c6ac071fbc88c51c586361c7c8e28e1aabef16a4afb560183b243dc1008047808e57fe2d181a2abfb08e4afdc6e5237d57e68629414abef01040d155f5a18a250c98982e3225d57ce305859f08fd57c62d182028b630dfc2d853efa1de4fbc19d55ef88a257ba897c321225d57be38284acabdb00fc08254078632501aaf5c56b0e0557a63689070abcf0cc4ac552d3809e4b4aaf2c1150a6609f49ad8150abc7167c38155e1864a0d5237ac6f50b0d52b610282010dc3011c97046db8fca52b22b2c6e10aca1b6aaefc2f503d150ee342943aabbb04746ab55db860e559c3e055d9860e004437e95d784ce012c13255d58fd24462ae9c53506420542ae8c3070dfe573e29287c0a82b0c84a0a511d8702040c88e55cd8a4610742848480ab974c4c44c50c7867e431ca7455c98d024972ae3d43f0516355a692c6371a4957162718490ab87151c06e95c187e61a3c21a55bf8b46167c13455bd8726539e29e94e6ab730374adc4be58226043c5f255bb8cce02d411055b98d020882adbc57d0aea1d2aadac4cd08a256ce1b9911cab63169432e55af833609a2ad6d0bd0f954e7e0ef939eab5705e410f55a9a3b201bc11055a790521a7aad2c3f924a1568e29f87e0ab433fcc7cc81e71d81567e9ad8278837306e473a559d84c655c40d0559b84621bdc9ce52378f4a48daaccc5310f951a1e343868d0b0d565e22884cd2b2b148c1b98478ab27167430585750cb956464a195310f360c640a190c51286505413980b5111a563e0e78222ab1b047408b8024ab17037410e4273863614d47c8827302a151763d1945cab132e245a48711171920e618386f3107144fe291913eab0f0cd42a387e12b0b355c2538432ab070fcc33e8434a6531c54994558188a2120423e84cd116555fe46a848caafb1164289557b868a55e617a8340aaef213c424813aa69710d421983f9269553c619694f0aaeb1b2ca625573926a1eba989c535064243144a19312a7270cbc9c9557184c616b4133556f8e0a12caab6c32d052555ae1fc8662aa9701cc095467387e610d4339954aa81708c4a05556990a60b3aab3c2650b5251f209cc84f109204e2ab2c5270c9a1f02ab1cff50d323fc2ab0d353129a214c6dd555f8ffe23aa6e5c31f10ee372aaaec3150681556e037812484f70c5c4a1888504f62232aacc4cf2199555e2a08160a54b0ffc95255558bb21a92aa9c54524b955462e98746aa9f0ca43f98354aa9b180c35c553f865254faaa5c4350cf2161c31e85ab082d552628584fd08f554fe3f980d8aa6b151c87355198b9254626e7c5331b9d3f4634195349cff54fc7d18fd11cfd54fea9f81b703723e3aaa3c3930955094e1718253040155163cf8d95230a151c2e794c6a66b4cd41aa54418f3e0c14a20820109fe09743e0538f862e4e3aaa1c0e52a833a047ed81b31f5954fe73481b51cdd54f60838e08807b0c140ca803caa771fa447555398bb63fc2a9bc5430fbe1f743419436aa6b1a2437e54b58e0a041ca5a5533970e19b459155318cce4e8aa37d46f109d54be1ca8432aa5b115c39386e728fd51d69ba94750b0d4a6e94d853f102a4ec2a95d185287e1dc440a54b3864214d4a5993a2aa530ea474c54f9864253e2a93c2310521512e035944aaa4b3a0479781311edd548e06190caaa431aac219551f8df20992a8ec5ed0b0d546e8cc860b2a33172c3f055178726545629e842eaa270b8c0ff546b8a7a51aaa65c667299554462ec86a29aef150c6bd8d770fbd543e29983211c360454a59550d863e4d4aa85c1dd28e9537ea6f950980d604aaa83c5cf093a1d1a01ec03d03fd541638287ccaa07253442994e8a9f3076410e8613016a199ca7c9414aa03065c6c154ffa1864beaa7ec3a30bcd53ee07d826aa9f3430c9d15471866651c2a7bc72f1b2953d629892faa247076489154f38662437a995c64b2655448e1989122a9e31cd40908294a9df043c13e54ed8a7a0cbc3a094d8a9d70cbc06c54e98a6a45f2a73cfb50955539619a87eb01b1538e187833ea9c304aca6fc23301de098aa6ec2f70f59536e3a087e0a9b319f43f054d789e21f22891c6812245535617a8b0ca9a7193c3fb8d8ea973199ca5c538f8e22) (ReplayFast.packedGroup 6 0x2de2b68c6ed237d343e26284b90986343a130d22f08f6098423c532d87da0dcc1bc866288d311a49965377860a4ddaa28c30528a15b3e2628b6aad9b008409256cba12242941db8ea2a8e705dc2d494730cc54ce61829338ad93003c0595473860a07cc0ca9472a6ef1e8419790f926ed595619787392ca95b1e06885490fe605aaa46c2f505ee2c4aa34cf570fa6127ca34484b909605420f8c52f03e2054212ac3132919093612a824c9eaf1e841188f56ad8b13142618c24a8a70c14024804d28a55b0e2da85e4ad830b8c16a826aad6f3f2c73a81b71fe15a8e1f185a70cc559ee1e783d52cf55a7e17a82f7142559ee24086b30e02198ab35c51929b933de28c851719ed51a63f0945d28d158a687c9473a8e60bba812c21520493f7e0d38fdeac4f13ec217561ba1924e0a764cec903ce3e82476c52f11d9585618e9402a7b314bc18993d89e573d9c73e81311e5558464628550ab8b13143b055898972131467e544d80265132aaac5830af21d2aa32c31d02865ada37ac6e50de951261f980af2299508621e9554a3f310d428984530d0d47c618a8fb1a17a4d4a6d1c5252c3530d685e92fa90a30c541898bf28e9b2cdc428946506523ec42a181630fba1d341808355056a47e41128be51edd1d363a694651f620ad47fd474da8ca214488c854322d21a0c0b183291f621f743d0822502522f943a6834d1ebd1d360948be50e0a30d41aa8da31eb61dd43a68f69033a06d47a74c35973a303cb518c349f6321442a1939322fe2e1ca32911922d21a0c344816306521f7438287a11f620c0457b8ae323e21e9ca10966b2c2947c65c485db17161b443ae8927218a2c8c5be8fc5863a36ea7d8cb8728ca21442a1939315ee3f141818fb09f8b5194428854322d21a0c3448b8727260ca43ee8af70f423ec4a1090f92c293ec65c48b8b27222c32638d5c51149301ead3894a90a33f148f88c4b02c632c465b9465180e3ec46508bbb2cf614d4a748853129a214463880d326f64722428d4e910a221ec33681a7289256228f8cfc502c632c465b9465180e3ec46508bbb2cf614d4a74885110a621ec4a691f118e2034c9bd8220a3e319b49d34fc5971a3f147d8946523e254ce1929628a3e32bdc5a4969f16453f167d894650f362e1c8f88303161a0be457b817f169208ac0b18ae32cf65a847e2832501a6589c43f9611049147c658691f115ed3f165c68ae316922c343e68b229f632cdc1919465170e3ec4181963d2a662e3457b8b890bb658a47e28b22ac53034c8ce542189fe58a4a1055339f620c0ca329699161a2bdc9cbc17f1f593f1633690391f8a40ba7d8cb8728ca4e5c1808fb0a3e305fc8f85397970e0c8c0b194652c764e5c5c68ae315ee2e2c5c486d129f22e242ed8b8d2a6640e4817903d093a578a9cbcb8728ca3ec28f8cfad272e48bc9ca91f1083e316ab5cc52522f21ef2b09c68d04413ec65c58af7161a05fc9c88fb1054a2e22ac4c321021e5ae27d8c62f1f61519659b81632b12150c19487dd22d21a2434191192d825b0ca328303131e262cb09546597162c8c5718705063a2d245c494ef110e222c8648853114a1384a3256c386520abc11291f917ca3d7ab60c2a31ff55afe25f96bb822255dc6dd50fba5f643ec9cd5589971a3fec0b182af05465624b5d56bd86365a045c4558995c6540cac48f90ad770a8c5a456b9ab3e53a2b5bd0c5110a22340a6820d04f11f363368535028608ac18d879b2cf207444a3884d0f995a2e228916690f343ec3d747cd90f21f34b45821899ab08acb3c474d801600340f1874c97cb2f9466a567f863259fa87fc59d21fd5ad62d68702ad670e1423f56b1854e4ab46cb56af8d36407ab56c33529ee089409556ab874645d29f7c30f27dd1b0e87386c30a255aa621583e2ad4f195437787baad4b041c0aa56a38456579618c95e4a693069ca249348ad43050c571569f834e3f6ab4ed0bd1c355a6e86c8936ac0f043cb034fc59f8a46642cf87baabeb0c2497455cd8a82485a98ac32b2be9319661e817f18c941b6990939523e246a498a95cc9f6341b49ca8fb0ad334c849ca87ba82730c6c29a810f02720542b4bc735024d58ee191963aac7b0c0c191963cad2b0c0c97456758c5e59d2b49c2151fb55a461598ffa84970bcc12550db8c5e436ab47c5bb0b821a7ab46c53d22cd5a2e13b8150a9af0484704427b92861e6ca6b827aad130bcc1a0568785ee1ebab18c9432c6213c499356858e4e115c25456838e4e1cc49ba519b8ba6466ab40d4e90e2259fe427967d911253bab3dc31906423372b3cc1d105f2207ab3bc51b114959d636887aaa9df08aca7747b185f61ec2b39c5a9038d59c61fc865eaac30c84ab0566fa1924e6aa5ac32b064214d48ec94b5052558ce86487ab048321c440f824103d1349687f86192c6531a639a84cf0f1d316e62d8d2718d218c469d4c5b9a4a18b462d4d259a4a31926bcc3091af159b618486e30f7959ae87c8309157959a618482eeaccf0a9c149566581ee144aa8ec5f92a39598e2d4865aacc30cbc2a196230d061f82b2fc6430caa50dab2ec3350f42051487c910f0c865512b2dc1451a1959663128202a6470c5c9915489897e5222b11c5430b0e50dc34487e08d8f0ca43f79622847b1b1c22c823cacaf52b43dd50c78642431ab2ac2390525))) (q (ReplayFast.packedGroup 6 0x36e23cec7a30f421ddc3ce44b18f461e84aa841bd837a12c46ac479d8ba6127c3a244b1af521e7452783b700b212c2527c79d11e223ec434920f2f5216ec0d88a4f251e3bde95b8ef70b1a37a277bcdd507925e642f24a4f949e0f241e18e02949f373402c92948f3b5ea43ce89e5879237523c0c7a30f3e09743c096b48f3b06c46e497a90f3a16ec02c929304de1e8c3d08dcd005e163c8828de92266179c4f287510eb237b46ec8747149e3bdc6e851338b1e44ca882c58f0f461e7c12e96b50ea2493488297908f3b5ea46e481b10f4a143c3d182ed0a0a13f43cf817706be16bc3ce97ad233637b44f28de904ba5ad43bd8df2af5b1e7495b80591ba23bdc9478de89def16344f28ded0b9e379477b8dd4a51f11dc2368d99026e37623ced2b700b223ec8c7879d1bca17449478dd08f3b1e746c98903241e016403d802901c235f2bd5c3532395386670c83b11c515ea66e481bf1bb935c66b88e2094a72a043888a52a2d745ac8da561f8f4a1e8c1b0961eaf4f0d848cd4d75805200ac6ba57a58bae072abd1c40506d91d3e24f874e9ae338341d58d70af435e846b48e150756381abd0d7a11abe0ed46ff57a1874e0f046b0579fa0de37420dec1bd1b915e766f2979b8d323752bccc6991ba25e5e2e88de4a56f1e943d1817706be16bc2c3444d87fe164c95b844c90030c0c40057958b564332bc9c43f0c5a446abc8c5bb0bcd0e46032848b07215e3e2e486ab0c195e363b391dca5734ae424048338b7620cabc5ce0522de538a15fc3150a325d7210dc31106820afc10d57898cda4572bc3c6510d695e16189852f22e55e0e17e862f223551c63d09470af0314bc88d537f860e14849bf56098652582289ec3f3227906262cd81888dc30974370577980d649eabbbc26f2461427ebbb909920f60ee484f5777aef25ddc8455779870e0eb4bbc5419805a5062bbfc04b08fd46d62e391b4aefb412c1d39042aef70ee41d6907aaef342141d39098aeef0e948544f31848a3cc2bbac76d0eea3feabb9d0bd26e531966328cb0aee305fc7cc576f8a1213ec23c576d8a6e4d32bb5c51d08f25da62808560aecf148c23c533586024cd2bb2c50928d95d8e0578202aec30c0c3dd575f898a1542831c2f30c5e418a9f9c10f063207c2400c8010f79433628e84cb21994a269f9865b0f4a4a228e2c22b238957e6afc8342aebb0bdcbadd1711c0924ae49594dca92f08d43439496a6bb0bdc317935d2af15d663fd93a8aeaf1bccb8957558d4220a447457538c9a5d32ba7d74f067d5d4618187ff297d5d3eb0888a0ad2b1fecb4a574d8fee368aba5c6890a8610baba4c6530df61f02ba3c32126a55d163f4917ea38f1e6c0e891c725f55c6629584b70a995a9eb8c8432aca30c7c6d0549d855a5272a3bc33128ed51ee18496a6a39f1d948e7539f8a3251ea49cc0371271035e06b939e847708ecb28574385d2015c31282d704095d060168f9e90fb06dc43e4da78642369a21cc53508714e6618d9398a54301bc950511b8a32446ab9fcfcf036e4082b9ec28727b55cee1bd829900495ce62618b52ae6f0c6c6395735861e4c42a80c59f2a014d6629693590a9931ee18a8311061e31eab99c54501a24972b72ce9307763ab2b67d6e52d9d5cc67869025a04a3f3ab97c2fd0f595cb628c89a0ae574e0c582572994f2294c543950f13795c9e009800901652fb6296852f0a562fb2b92c505086146ee8dd8262ae4711b41335721862636eab8fc53d09555c7603983a09097212c2a7571b80920e12b8cd337074151d62c381dd28e95bbeb768e932dde3ab2a34d46909015c5e28484fb08f95c561e78480ae270c1c3e05359a6b2238ab88c52d26e55c3e1fd8430ae1b0b6c1688264ae1714b418a9172ae131544b83d16f06855bc60bb96f0ae0b39fc1268ddd1ab25c0e0db8db8ae030c548ae56ff86c25bf6282850f085d5bee28c8b6cadf3003411981012b390a6622a8298adef01e409e56d1846a5b42b7ac3c320f9502e0a2940aa8a7193cae840b18162514c20f56edadda421c1d5909aade73a8c7c181311e815bc60bc8200addf0ea474d56ed876e0f0c83a56eb85ee5572391c8df0e455ba609a8da4adcf189402b56e589822b9ab71d38316515b862628d06adbf167c2d182649b2314b46c85453809e514ab6ec711168d094e1828252ad8f0d4c4075627860e1bf43e054e189ee589a6d0c52d1b414dde7d08fcf036639f2996c527082d45063bd826a8bef152433e87f30bee5b1c8a0808726ed450633e87f326ee19f42a1843507f60fe428884fb0a1210cc92e87e50c0a450435983ed29c24cb2b64c31d03e159ee16d826aa9c3062c9fe547382ee0712a34d13b04d120b6297882d029d06460c880508bef19f42a196c7086a0fec1fc851109f61424219925d0fe615242fb91410cfa4dde6f5816aa2831f943f987eb07aa0f5c35980e702d650fc8a0830503ea51a28a0d67b020602ca2fbc7eb0fe61f94b63854902d619f42a1843507f60fe428884fb0a1210cc92e91410f420cd4a1f8deb1aae174c1cb839324be17dc359947327e6198c182937729c117de2fb924124de11ec07381012d9204aab6dc0ad00490a661198298ad931e84118832f0fc21ce4a1b94512d915b662b985810cc550462b59410adaf010c1c256d58e020992b69c5190a2e) (q (ReplayFast.packedGroup 6 0xb6410285e10a1e141406f84308bc306f4002922f07a602bc89d4295852a01dc3128005256e17bc8cd806907d617822f7c29500ee189400292b70bae17841ca83ea8bc300142d781bd0a1e13f4285913b08363724370825b2501162e12d847c852b00140de858b245e189417582d9040a0f3c07082948b2701dc17582ed05c25c146e4458b8c4a00140de922f0a1e13f489d80af0835126626282be800b37346ea8593008e126400291331bba1a6c7df910d11fa162c6dc45939bc2164c6ea81bd284e37342008d7c8b27373400291331bba12640178077000a44cc6ea85ef07da35a402381bd0f42163c8c488a7221a23c447e85e11866189c1b485930d265b0a313c58f0bc2001424c80471b8216ec02c9791252609bc388874f206517be6b48047037a30742f0c00522661264b818ddc89331264002c0051ba112666ac849913c9164e1b087a50f4605dc2d497970b0d12660368041037a0f5c04441b78f0a182a002cdd5070e1e9428785050f42366c00285c9036e1a441b6c0d3086106de3558df2800b37340de800507fe10040db8e3f284e361a0dbcdcd000a10040db40059bba35a41b683691b9a0e1c0238295000a02dc45388ab231e232c83784470d3637021b6cddd06da06de1c3850f0a0a10c4002cd7d1b7200140db80df1ab10db66cd8dcd000a126435c8693008e1e8c6f08ddd0b26362c1b688a70ea236e48c781b7236a35646e48485103a4a448d044999b361aa46f9436d8b72163c2f043698f4a1e7cb3142958a1e5c92034c5c92df900166e68d6906b2011c0de87a50f461e7c3d0817700d200e40028593052a168c1b483ff183a30c44f689eb18660db42c388a70b6617bc2e485cb0bd630bc61686970c4e393c383881886d301a407d83692a921e046fb436981f6357a14ac06901f613f42859417000a164c03480391ad20d6402381bd0f4a1e8c3cf87a102ee0a541b48e2907fe30c44f689eb18660db461686270b0e229c34b85b311e2390440c85cf1b7e391438c923086d30a540028d69037a37541ff869b18590a5603480470d260a5434980050b2601a401c8d69070e011c0de87a302ee38a41ff8c1d13da0db41f388ab0082242c0d081e50c724d3c720400580d235a402387a50f3e001471585a90cb61a4c6c48e29052b16e4908400580d203ecaa4806901f635a41c38047037a1e9428787a30a0a13f42858177090216b414a849906d2001460e84db185d0016282850f070e0014217459789b6135c61f400582ee14143d1850f0f4a06f402383870b5a12641b48781000a136c26c8596800b06f417087a105ce001461c8c450e0a1c7c1498c108b2f27a4610934f2551126626684cb13d230746108587087e308c33c842e86d31e040de82e10f420b9c002870506d230ec388829318190da638282e10f420b9c38787150526304a002c5ad037a1e943cf8369284e196c331869303ca12640028d8c89331e8495f8ddc86d31e8471f92bf20650a563d2879f0b724844349865b1bc101a66b48047037a13f43cf87a10a1635c498084791baa01a401a8401183a27b4619836b09b6133426b88a7221a30bc61588f111fa1c3c1b48499052a16e475f8693101637ca24cc7a50f461e7c0bb85a30b0e172c2f5865b20650da602385971bfe0a563d08e450e925ddc6df40699baa06f46b893010a1613f423c8d69008e1e8c3cf87a100d20a5424c862507fe3074619836909b6133426b910d185e30ac47e870f0b2e391c722880b25221aca2cbc5b90d3649fa24cc1bd0932096c2d48de0893306f46fc94271afd0a562c785971c8501a60de9301070e37fc0348d511ade509c2cb8e4a80d34be42d18047037a141417087a105ce142c1f092e3185249ec65384b300d20a5460f81611816126438f8da89adf011c0de8d51284e37d46b74dff8b46011c0de87a50f461e7c3d0817707fe30744f68c3309b6133426b8587185e30ac2e585eb0e1e202c7284df580b600bc97f4d8b806a5e8a6c4c6ad1c6535462d180470f4a1e7c6a88d89005e196c35392eb1b15366e1c396fc9ae313f428584812a921e046cd4d658c02516a6b0c7872f55357e27e850b0901096e025825a93cb279428584fd08f127960de93012a91011e1d19207008e44ec4f28d5f07620eac7014d5f9aca0e946af49e5a40e0e8c023913b13ca35846ff83bd1c2135a60de850f09fa1064a138416808f011c70c81bd0096168c0d080af240e27946b497a11c3206f41d1919f0c221e0c6b84d69808e481c4f2846f1ad2358470883c71c29011e70c85a3074606f416c84fd0f3e1e84173850b249a184430785c9233e509c023928f0d6a37d423e82670abe5b1a6fad20713ca09742368df51ad338946b283ad1ad138961d883b51c494a3e70c81bd07464934308919f284e143c27e8416a33f06f428784fd233e48bc20c524d9c32481c4f281bd09fa142c92692d3256a5e82926c2d909fa0b9c28586f908fa1e24133519f8a1e13f4328841a9c33467c90389e51c3235b28cfc9e5240e467c6b283b71c21481e90380690a0a27942878430a40f0e8c0de92de9c0f381c9038e15074a3892903c3b9074e3842703cdff1c060eb470349e5874627946ac81bd240d27964f2919b9bba44ce0bb85a32c3d1d3e3d187a10ba61d3a7dfc02f1f7d44162379722949f1a646f241bd837a) (ReplayFast.packedGroup 6 0x15fc2b889b90aa64ba4184865f1c7e1ee43b4848a937315fc2b883252752467432f45538af2160c3a2848b0a2e2a8c4e18a992ac22a32245c3610a9a238c86289430aa62b24551848b087e42622a9d359274626e2245cac914e22a8c4ed8ab50aa610fc24590ae9b830c1c9be44698af215fc348836306c20db21b2c36306be0d9423084691b8126e618a89b89a2314b429789da944b0c0c3f48354843723bc41588e310ee086c512483b9a22357c4c7857f0af22904348836106be0d940698923107611ea06ec36106c6151406e8430a34336ec546519f8a4e197241dc02300220d7c1b2883a946b0d841af83e6944f289c3168a34948322ac520519b81c63efa8c4c2f72735456e0688160a2670bdc8c14e4385e6538a520ca411f8d296628c93f29483255c3f79119290a290418c8e42948314bc2a196090e0a1fbc19482252266213c862888911a6238c7208a410972044424884e30a99290652c94ef1481390617f8e40a26745f46dd8a58a20b59bc44d509f8fc6528a7dfc36106be3efc9e983a920df0edc74847738f061dcc6ca4fbf86c20d7c8398c1d21253ede19c816a9def12e408881f09ddf015c93b4ebf8bee0362728c7e529d5393e327964c9c6705147194e4b866a0892723d33b11c9391628c8517153937f63f983291bfa1f6c29f95549c870c7450e4e4185560d52605c29d181527961b083630a86279271fc51712fd38ce3d095349c5704142404e258612193c3dd4e2186124d1a6b0c5271ac13866b9081112aed38563688ff69c231fa43a64e0d8ffe193c9d44e0b8c9e19ea703d0d92801380e17994929b530c546d44dff853a486a6fcc2f72925366e17f86f91b3537de17f8d9a9beb0c1c1334dc18a4a12026dfc67d0d6936a61798fb09b3b08ac38a95e49b3708c414e82669b1b25fc4d0857f0ae200441af801f0166198c4ae93830c6e24fc8478eef118a10042a84d8b85ee538a6c4c231053a361e19182909aff0ab40c582689aeb29d421f8a7c829f02d40a74d71863e4d620cfc19f09ae25e26b7c3151b4135b63f7835492db25b44d38e1b130d35a68ad854a9ac30d8c1af93ba834707040d14d5f8a7220041b0836306be10c407183e512f1344668885790ae20d841af86090c16021c1f24d518a4214ec3f385609a230d841af83e3141f20044bc4a05940a2a5431b8a0e940b18b43178a04983f403c7ce81e71d893046192919c9003307c40083a306c20d7c6a88c111ac20eb46888d5f2ef935866088d51183e20041d1836106be34448208d5f8af215c46af4c11983e20041d1801900220e9c1dc8c110111357e0e187850c1d35461b0835f213d34461b0835f1a2241dc1e290729a230ecc1d6907e987f148461dc5370ac1307e1af8c1f187e200461d81c3208a0e9482a4c1f86c20d7c83a8c3f100242441dd8c1e988b0cbcb064c3f90020e8c00c8011011130f60728202987730ec83e83a9214930ee1d783a5210d170eb08893e8723170c1c84c39adda0ed41e583c120ed30ce29f851298630e9c1d98e9498170bfcaa748019002302a0c4c03b031130be2a19608985b034cb584c0b86c20d7c6058e931d360e947514c0b86c20d7c60583b1077a41d2605c36106be41f41d59090909714bc18c884a93d718e44ae419f985a0d841b18365033e302c2af85550ab60e9470e8e210a25067e1b0835f185e067c4f54c2f86c20d7c70349eb86c20d7c4f5909e985b0d841b1835f06ca30b484f855d0aae381c0cf8512985b0d7c2af85550ab6383470590e6982320041b0835f20e60efc84981c320952006400836106be3042611c26f0e8d307e84d81c3209930761e19528982703842194c11981a3a3c1d68e90981b0ee41d38e9890030f0440046c784620c149b6417586021b1a0b9c17302ea207a605c55f0aaa156c7188e3321cd2ab607183e493db157c84248ab86c20d8c2a288aa93d7155c2ae90e693d3131425c8aac93cb19f4217490b8f4214ec87348ab81a210c2454c7a11a19216625c8a7890030d841af83c7076a41ca111c6190c3a088a3c0c56b0aea197a02ac055079201ea3a7c05b005a2162370c5910bc918e617e862f0a321eba313c7650b4a1ecc8ee458ba27602bc917425d874a22a495241bd837a30fc69c85dd1a2506f60de8c3d0bb230820dec5db0bbe3442034d10f0a4205aa023c521100100160238df700d206f400292d30b5e13f4285825d0b1517be39884a880d301a40de800525a60b64173910480d30da47198047800a06f4027850f0a0a011c03483dd27ee0222034cdc9008e00142d781bd09fa142c03445e18542452a2c9cdd11bda121c6ec429580ce1af491691bd0db901a640e858a808f01a4023919b1ba1011e6dc8005256e06f49698d590bae164c6e4825d00d20a542d9804700b2178403d920f12063bda1b4c55f1ac101a66ac80690d260a5400292b70b6606f496980471bc2509c1b48d7d07fa00a42f78593234917be6dc86930f3e1e846e48df31f6e1e142a4880a80d3001495b80470bde01a46ee8db91b9241bc97c88b71b32232c09b84471bb20ff41ed913a80d30e1c0348d6c8bdf35646dc81bd000a4b4c2eb859300b60e1c14a80470bc246bcbd645e1800a16bc0de802b0bc2509c6ce825b1bf1178600285af037a00a46ba825b1afd0a5614a8d59037a0014917862505d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5e221afc3291449086e78796932071006600c830112f22014b1d819f131e2794008836106c60d7cbc381631c7e344423489a1085e10cc29e80b52e5210ecbbd821b13852686402901e9337043c4254987864a184a4bfcd69264925e60cf898f12f2279400883611336269c29684c52e5a153447190c5086622ac05a89ac92f3593c00c49738fd245a24aec7fb1b1d23b614e92f090030c846dd477d8a325cba2c1c3531fe107361a981cc803f007c7cc457f863e471a2bcc3032c6d15c619487da86cb034c1104019803200441b0835f06ca4aca234c6010d6d0d960088361182500660cf898f002215fc2b8836106c625cc1b2842f29c214f423489870032198c35683030f7a283c3be84de8033067c4c7897306ca11a471f857900320d8c00896a7016a0d84217853d0a86034c45586b5100a160c26f88008b072a1c99f89bd14f22a0425b940288d311a46ba436592e600442bc857112ba0d942c1860d0c1e216640286b48b070d7c476836521020d8484a895d12e600442bc85710b0621640e182af05463a9c3048dfd0e8e0eac5438a5320652166476905906cb067c2bf85710cbe198c4ae897f0c0625cc4bc880111da015c42c84df0a7a0d924bfc97312ba15fc2b8865f0d5a198c4bc8801060600442bc8361241653843de495d8afe15c44ae89870cbd257680c88ed92ba1894008869512ba25cc008862512fe26844e6819f131e23b454a49a18ffe1aba4bfc95d130e26e24aec95d12fe274c31280110d6a1ffc31b89a093a718944b980110af215c41b089b90c125384bac49cd940229d43188a7c9363079c80c421b8a9a500c4718321218a086a4b9c361002210cc05a8363085e15142a185292a2e25cc25a819f131e38fc2a688e3218a086c4d6d41512ad261e008857f0ae21adc35987ff0cc525ce008836108660d7c556490b904a1eba42cc0112dfd1da61758768883b0ebc1e48e8e8437276c9798ab4802300444c7819f833e357a00fcfcb036a3fc2008c01f0022086c71f88591216199c8ae8321063e058c20e401f843638fc42c890b0a5a007c2a748599156242c10d866712e6216453a89c310020c8425a8e3f26b1216600889730d02242c296866706c2145c21d89bd267e4e8c9ac894d096a214c0a98151016a041ca73885892e7242c10d80110cce1a044b989c31362145c18f9359096a359426289d292e7242c296821b0022199c1b0836327460c844a6885302a602d4218853d12e64d6428b91a092e712d46b289e892db421484c83ab1d55242e00889e5134d23b61b0835f0876405c7ff83a9201121e6b83854c803f004433388e31286007a41dc2ff1bfd1f5629687c48d470c6c8ae421b86c60d7ca3688ab002219443128d6113ca199c10d441d8d0226c210dc9a7134225744ab851905fa008e43c93a2803f1f2c18a831f0d022882008c8ab0022086c4ab4011804625b44c78011107612d41b083630a861a3c21888ab1c7e02d44bf843f003d086e011896d131e1e8441d84b506c2150c34791ed016a258418e94030a2a439cb7393e2803f2734b0a8a2e80231f544c3821b004620ec008836306be007c35188ed083a3bc405948ed8a42242c16b910e8d4726b44c386a3043620ec25a8667131e25742a888ef1056239486489eb12e60d8c1af932d11d925ce4b98957142a27f61899578935b1f5410d8023107612d40b2898f1c66148c4d649eb93d626524d6ce330a4a36323eac9870d46086c011883b0faa26b42ac898f1482149440a48ed932a23b406e49ad8f4212d471990e71bbe4f8c4dc87e7131e1544477882b135a29ac4fe863114cd26b64bf8a05139a18c44d64a05862655e44ae49878046086c4c386250f423bba4c3c57f0ae2467c32f48ed932a18c44bf441d8f4214ec2ad857f0ae219741b1835f21ce10744dc8dde8d47008c10d87a1107615fc2b8836306be261c35187f50fd219740b188ed21ce377c20b89b891db263c25a852312ba255c4bf88ed134126e65028ac5142a18c454e46a3930e008c3d0883b0d460d9429296e727511a8e10d857f0ae2197441d84b50d4614742918d8d131d1a8e3518169131d1a8e10d883b096a0d8c1af946d0d45261e2a180228d4715fc2b8865f2752363210dc8ab00461a3c011896d131e29044ca883b0cce15e42b8836106c6150c218821b0c12038c7df89788437263c5208543043612d42a8854306c60d8421886a301c628d2351c8e91052238c86280b5148215e42b8835f0bae182c34e862525b6255c194852f02a60c7418c8a27143a0a8c512421b86c60d84218898f096a154447488290436038c51a85d70d45086e05a85790ae218248cd821b14c9242e290890a92db008c41d853b06c60d84218801901c2156c042890a86db02bc89840ddaeaa1542011c0230af215fc34880dd0ae20d841b1835f06da034c49184310832105c29c80af0cba5a540b5436d81ba0d841b180d3086214f44cd89a712ae55844c340238af215fc348836106c6008c29c836c8ed3001410040238046263c72285790afe1a4406e883b096a199c4ab89a70aa70c849ac448ba10a42641d490aa88d3110421d8a94885b4f3c9e640238afe15e42348539131e10b429e852909ee1a4406e883b096a199c245816b0ff60d4c71f854d11c6250c2bc85830e8a25b406e80230032049c14b448b896a) (q (ReplayFast.packedGroup 6 0x161a0fcc02d03660164869929283e707cc0fc82ee98531474bb585610a0204bc23e46c58b961b142c34c278b9618343048775038930967da91f4811b0234022801090fb1bfcac095d08aeb15d415082310ad621f2611c3092cda51ec88786430b0d304e2e7910f0c321b825ebc72f1c1d2b2630c85d10b0d2b16974974d05a60b448af87db0cee218255ac2f728012ab629a8321218a250ca0a87cb016a199c9674aa38a6e4aaa54ec6bf0eca1d2a54cc54307f21a0c21a40118022433a54ac011292d2a36008973a950f0044a284a85802251d2540c0112c4d29f6008962894f30044b5c4a75802247e237ac0110de929c6008965e94d70044ac64a678022588a532c0112d05294e008966094a30044acd468780221a1a527c011287529060088fd08ce700443394a3580224d2a517c011269d289e0088d76944b0044a914a15802254da061c0110185279e0089470927300448c349138022520a485c0111ab9240e008943691eb0044a33414180220502479c01126e921f6008939c8ceb004433a473380221cca433c01127cd218600893e08c7b004431e46fd80221bf2419c01126d11efe00892a08f3b00448dc4797802245e2385c0110f7d1b8600891608b0f00442c34025802200922f3c04300da0f4c1d08d0d0709068e02081a28bc71464296890a8bab0bdc87694dc8b27253c41594e289fb1d948ed847a89630044a39951c827304e46e443698ef2578a13ec0051b5e35f40f38de084bb09746e842758d5a1972138c02d10c1083e02c9418835b19e42ea4139800a0da409c85911b5d04e62c98df310ce04e40d683692e06178c6dc826f000a1e5c107827111fa23ec89c88f1231e354c18b835304ea36d46a7802d030e23d411f822b2cf2221c159827d026a1e1c71c4275800a1e843b884b10e9212148da8db1005a44da138c5bb2f3a1792107c36910ce06b42c997030bc636e427e80050f42083c47e97910e221e72107c271041e0da46dc85bb02e244e437088f284e3219c0d683690b265c0c27e80050392279a107cdf310ce04e40d683690b265c0c2f18db904e209d42dd87970f3e1e8435e870b0e32179c68e8d1f185223ec3bd82af11e235347268cef1aa6083c17b919706791b866f98867027206b41b485932e06178c6dc84fd000a1e84370879d839230a2370c5bb000a1e5c38885e711f6240c478920f1aa619bc0eb8e2d1b66352c016818711ea015417c887c8bc737cc43381391bca164c1b481ad000a36e402c8daf0b6a4a4c47888fb2f361b822c9c4fd1ab112c63b884b089fb0da40d68df310ce04e407180051b7237546d78de51b26293c2c881b5042a017c419436990ce37720d6c8671bba219c0d683691baa0f146ec43699baa28541dd879d1b9a37b423687531bd106b64338df3027200146dc8dd51b5e16ec0da8a4f078a0eec2c885e31bb2373447e846d227237a449c846f1b3104e66ee8dd502720f1427e41399bba00146d78db9036a37543d18a25027206b46e8891322d6121494883690b25244e6ee8dd5144a04e43d187a104de244c6f6875709fb0da46ec41ad800a36bc6dc81b50b761e9417587a305c21e8421585d1043a364c348805f0d260da43708dd911f61d5c4788ded18464a4a09cc011144a37740028daf0b2236e40da85bb0f4a0bac3d1850505c213f43d08c251a3a179c53f81c911f623c48c781391bd206b46e8842b0ba2087434885870ce61aa42d58d071bc20ffc6e641ad8f46019c1c79231090a1c7c9488dec827300146d78591036a16ec2f388fb231e04e4215979e827300146d781b50b2216ec2f388fd227224e403b87a11a3a364c02f81ad06a604e48e5816517ad28966ee80051b5e16446dc81b50b76199c3a8877b0ee2179c6f48ded11fa23ec89c88f11272484c6cc8da5144a00fcbbc82ad0cc92896481920f11f623c447e91391bba00146d785911b7206d46a387970f3e35640e4802d1aa6309c02a88f5030e074417e887c9443586c44d4a159bba37541d78dd0941f449414f8664940303940ff48df8d523492433cdf30f4a0bac17087a1141e219c2e6842b0d56087434848678b9a1e1427e850b06d228041b487850f3e1e8450a81c3036200143d08dd91b7237546d78de51ab237842e08059078e00b430a85950d2e4bbc6c98071125a121451292831bda219c46f8a210eaa1c446f48a850b3e587a510ca7f1442345246fc171252629446638cc510c61c1c47948678386356402c81b10f461e7c137829f2526578c4338de911be49d2512d6e91bb128862fc961e84bb36e46ea8de104ba373250ec0051b7236bc0d98d58941f37cc3c2879f0f425bf43558a0e942b1e143568a0f86a62032502d27b24161202500d241241211e24f5c56b0e8927a622884cb08f1279619495a293b70b8c16a826293a7022c92541eb82fe07aa4e6c01101525b6a4e1ce851d160ebc74349bd8022050404249a7801a47f24cac995134e3b8c1ff8ed6934f100c202907c932b429c7748401211125865868631170d255e387937291572264a00419f8a3244ca008c0111156067c0b54363905650021b0c53b0fb1006630086b2802300644ca8361002210cc06980b506c610bc2a1852902c6255c4d3896129fe50524dcc3211b7612e49ee49ad91c61542476c32311d9268614e9148931f14b497d4979863e) (ReplayFast.packedGroup 6 0xc342c0857b0ffe0d243eb8a1d1496298c4eb8a3705f208ac0a1852f03a23fe47e58ff51b8e0b3c10a827710a6055250ec79b0a5a287452e8a39136a286c97d82f9028607441208946943b1c447fc47cd957e271c52d8a2b1b92290a20bc275064a0c8c19483271862105cb6c8ddd06520c8c19283270f9a1b444b247cd9596050c52f82fd148e2aa456644c18a460b8416f845113d214dc14044178b0a0ca4191857b0e8e0c941938417157a130417e8acb14be18bc0a190331c56291c5668a31045614d42bf44c1959e29244ea8a610f9a28ca20bc32706520c8c1928a97061a0b8416f841714fe28746ee8acb1dd22aec52f84c114961b445664a5f94be1b4451c4ee990124af49578f590a723b8e22e84129597273c36889b28983146417e8325028613043688aa99462074455444c18982291a554c799061a0b8416f86d1045622544a78e1b1a1a2aa2260c4c127bd2a5e291851d15762a5c5678acb149227545308a330a5a0be40a18db8952f16142bd8747152e18dc8198e2b132d105e3658417143b16142bd87471bba1e6417e8a970a3618dc8198e2b148e273c52f8a31028608ac0e88a1c9c571b44525871114712a5e54b8a3e9be3135c9394ddd959e2b2c52489d514c228cc6e4c2f9028614d46dcc1d127311cae33386b484eb1cac13a8df2943b2234ab9427586a63724395425d8af615cc307879f0b0205dc6d78a1d1be648fc1ec827504b9280e0bb8ddd1b5e06d46dc49ef898a4fca395c72b001e007400b817902f60c0c177808501665d4427f80570c4a1f048b185110af627bc97b8373265927be0bc817b0e560c0c17784ff00ae18943e09759001e007400b80850166458c8f2851102ee0d4c07281cd03724cb44f889ef08da3b8a395c72b1be205e400b817b069a3ba2395cdf10e5618947778e2b14263bc4506862d25ae280a7bcc7cb0d2e153a778cdb505fe15cc2c28ef10e0630c47bc4ef18c0618047784db582ee36d27bcc35120e138ae6f88e2b1ddd2a5e3688a969de3003c00b80889ddf05e400b817b1dd3508c1774e2b86a237c439580e51c5539d6530862f14b938ae767817703ce3eb26f8ce2b1be20d347fd4df19c5605e40bd8df105dd38ae0bc817b06a20bbc1a98177285a51cc4ac4417801e00842918373082e1424715472b80ae1cac87c4ac382ee3eb2395c2ff15860d341a8872b069a3ba20d9cf991cea06cc7e54ee982ee3e640bf895a8e5705dc0b18169148655040bb801f0362003c00b808907c21cac5238ee3898a3fba395c9b30b0215cc00b80210e56180451c81250cba043c7bc4ac39586256417f82f10b0215cc2c2834d06a258fc77187031bfa180c303865d1316264477489749dc73b8cb1f4ee9888242b2771c965133a021c0b1816912ea254c4c595e9132e180c4c884412f012b0e0bb8959069a0712560c17902f60c04b7896e705dd2af65228ac10da22b0a55dcabb14861b4455e4ed7802e00840bd81272ada04aa716c99d0c5e256a548ca0d27062a426c3c5391c591cae00b802102f60c8c3958d869c9b4efc4c14e45861e0c4450d4d8782f6361a71fc139227938e626c92729c670c4c18a89d69c5b200c2b04e0f82f60cb4090873505350d8e9d18363129d37f60b4816512ca25bc4a984d905e637f46f68dffa926260a6fec2f309b21fb42ab94012926268c44c968b130537b628e8c3a9bd3147426c85609bcb1fe46a34de18c0658fa6efc7050e5a3e444d14dd98de255626e8c4a909561c1408391c29b9b250441596889b671fb40b54a8382f605dca8f4a7f94fe28f43688a829b6329243178a449b4b204c8874c31942227dc3688a12981b1db4305425584aa0d0a54ac741250d1caeb4b82928c471cac39288612e9913ee31d84fb0fbe13dc281910f05aa188a27dc2d105ba443c27d862290cb240c8aa46f78e7a1f62172c18d038909f633f87e084a301bc039892282830c9417f81d904a209f417285070a225d0c1318141181a219213ec6f704a20c9417f835504fa2a540fd94c2952b574413ec32504fa437c17f90f903b230c485f8197152930c637b80af04a21bdc0fd82690b4a30c4192865b01c2088a61cd56119cd30c637b832503b20bfca2e827d21f24cac33a80e12391261e32c880a8def0bfc0ec81ff064a09f496e85a928ba43e4343898684a3076413e82ff064a1bdc128974305dd3036038821c8def0c940ec8db28b0730e4b778c0d18623a3a0dcc58303723e6213ec2ff05ce0014132832506aa04e43d282eb0f461e7c3d081690dee1be44058db11b4a36cc13e8dcd2b561acc2f585869b9b00143d186750d5636d60e3801f13b936ce070821c9b4b0bac6d24db185d61da46d2c6a9043d1bde173800504ca143c282879f0f421bdc9c0880a9b3314f41c991ec9b27504c0a84d8d8a3a0dcc88984d70a1211ea6bed55d22ce22626bbd4e70866041c33394b29aeb1a3c8e44d69897215326b2cc130fb9358622c81190959357e39e87370b0d35763479585250d1ec612087b09ab30bdc9af4d538a4e5d243cf81450a8a44f422983f3086a47b46a98ac908c61f026a9c3f3086a47b4564946c9a9f0e4cb8f4d4d8c4a5742097c47d025e11e26a5c45123e91f6629f87d89a8f14849394d25aaee0542688c3070f79331e29d85210fba304c3ef492b8da224aa662c6890d06))) (q (ReplayFast.packedGroup 6 0x12fc70c49c9936626a4010800f020a011c0b590cd1bfd26ce023896e935f08547e64945808e25bc4a28417055a37f4023816a93530bcc17a89f6928b256c4a2841713520bd41568dfd054e05dc4d786030fee072407186b70cce262c4d9833f1132268c4a189b58a5a1f2a4d9c179061a087463d49af92a2262a4d4c017004205dc3f196ad1b2a355c3ba80e30391254617a93e918f60cfc44c894312be26444c789a2928b008420b800f055a04140a28dfd008e16042b9817706161f34488865d102240f47978fad206a09146d84911828a011c20b82ad061637f44c5817902f605dc30181c901ca021c09c82ef061a267417a833f1136432498893830c4a4b544bd48958f3607443368dca8faf0dccbb791808f9b1e8419a90f8882f105c3e687d728e658fc0d8857b0ae6021c07280e30c1205dc7e58ec12b423c1c04586a7128a3fd23ebd473010e27fa3e6c41712b651cc072963f0af615cc1d1860902ee56843568ffa8f7751bcae94417ac7e181c7fd81390f061db43019473002e00840728085082e3b5c3dd812502ca1f347f6898b088210fc6868a728f9b29ec55b84c31fdd1eeeb1f8ffb0eda1de420b8ed7008e05ec0bb82931c1e1eea20bc297082e25a23ddd70d1bfa05aa13ac15b23d905b6297815585fa5e4a023c155008e0aac13a82d1150505560aa804704ea0c941918329064e15ec00b80210b0a1d1c0b689d7146e049420b82a90fae27ca0b6c58504ea0ca4191857b0e8e05540238325064e005c010816d055204943dd87cd0e22273c51887d7834e043c7ad47cd9fb23db40d3810f135d1eee4d489f10e22043c7b6416d8b0a09d419483230af61d1c0aa832702da105e7fc8f5f05c309dc7e5416d802e5b320aac275064625a2023c275064615cc2c28177008e05b43d382e102aa1c0c20b89f91472278c0bf8fa8882f0b8413a832506521eec5258417142d1eee2b9858502da1e9c0aa870304ea0ca4191857b0e8e0b840238325064e05dc3dd89f5143228c44ef817f0e223f223ddc5730b0a1e9c38187bb135227744f889e1028614d417e8db88f77069c7eb415585c209d419283290f76055450b89f50f9a27720aac7bb05c209d4192832902aa292c20bca37082e27ca0aac16d05fa1eec6fe82e1008e09d419281551432277c515822b02fe43f43be41558f7605543e6c1a7008e09d47ed83490f9a3f5a0aac7bb05c209d419389a902aa27823e6c7bb05c205b40238275064a0ca4193830d0b0215ec0bb88050ef21a4400f87d713511eee170804704ea0c8c0bb89f91472278c0bf8fad1f520d243bc801e85c305b43d38275064a0c8c19485810af615cc17089f914c6286c3e687bb0d22297473a865d27911f3613a816d0f4e011c2b985850e0640f41a48ff68e57021c304472385fa18bc220911a85c31c8c0a1816d0f4e011c13a832506460ca4193830d0b0215ec3958dfd055e1eec348963f0bae181c3e687d713ea28ac5168a230a320b823e6cabf14961f3450b47d78b0215cc3d3865d1bfa050c29a88950fae29146d893c88faf08ac3eb48959b6a283433690390ef240da3ebc2fb0f3216042bd85730b0a0744b3c8895128e25043be92fb15711cae2bd85730b0a1d1c381872b20751eee1578de08e573f5c00b802104ee04947b5415584ea0c340aa472384ea0c9c4a942e1888218bc488416d84ea0c9c0b68325135e26ac02389b3064626d420b89a90042005c0928327064626d419483471f9615ecb1f8f5f1fee09dc7fc87672c5505b60b682e0882f05dc0d3817f1f1d0b8613a832906460b84531416d84ea05b4191832514360b8619380170042049408783471ebd05b613a832302da0b844b480210646005c19381250b0a0ca42bd8747061a105c5238711021e0d1c7bd44178f36050c11596792d022842170c16d0f36050c13a8323061a0b84b4a8a1319aa2922170d69514c105b629a8275061a251c4268153016a0c343e5834b1411011e13a832506460ca4193830d082e011c5098acf1492275453081551465011e3dd8275064a0c8c194830d0f320b840a1852f008e292c50b8a63146e0bec0e8822b103e21348be404785c21f5c13a804706460c9450d8327002e0084092810f068e3df2023c7bb05c214bc3eb8519008e1d4413a8323064e0c340b6801700421cac3e493a325f61af42de86670cde272436a8125143a25444488ef70e4528767ed82771edd2826333821a93930b843eb87bb0a32011c13a8323147229142348a3d138f130c9f9472b85c209d4191950312d10b863eb87bb0a321e6420b8275064a0c8c1948327061a26ac4d989d7136a26bc17e852d0456074417089c7126a1ebc312872b0f96251c6f79678938f37bc44642e1935e275c4d585810af615cc32e869113920b84336862f1c911f5e1a582748f9b0bf43cc8a63158e28dc115863903a24652170c22b05fa1e6418682e105be0744b3c857f111a251c49a8e1b1522343455247bb808e37f413a832506460ca4193830d14122afc4e38a5b145605545214417ad2a011a0aac22b02861e6cb3c884d29d1011e365827506460ca4193830d082e011c0aa8a1713ee28444d589f914121c44992967d12910556365841704ea0b440aa834b0f75055620b858504ea0ca4191857b0e8e18944cb86cb05a2583c193832906460c9436580470f9a) (q (ReplayFast.packedGroup 6 0x242e3f5890a956f34348bb8149028e0e7c4e6802507024632558c53f1abe1f72554c53f154b0c0c1948a90953f08e43644a9788a213346a74a918fd235944b94a838a7a572253fc7e325d129ee3f294be844b0ca43f7822494e7115423d4a638fce331a51bc309146d2986057940e94bf05e40bd87a106520bba52ec2bf12dd296e3cf966894ab0cac20a4a4b86660bba524c51b2d0d27fe4ff940090b71c4413d41858066216c0c24a47805a217251ecac31fb606d481741b78af615cc0db472b8af615ccb1f872b28e528e6560804692d30c4c4b4424b8456092a51bc64f2de128ce1848e0a94373f6c7b7903f043609dc50d4a318a1210842544a2d82ee550a515c4512a8d288e1c98c24942f097c15949a3862a0c4451b4997a302003c0108d8d06e6041437f976e930725bc4cb89a31c2e260a4fbc307056527869bf8dfc93ab23bc41590ba914714d445192fa935719b4a59499d8bb6301c9d146d5857e28ea367c6d50d9e15a24c8c51d24e525ee3f6822492eb0c449ae4969a826501a4b2c29f2291256e0b2812692a752444ea41bb80f206ea15fc99d05ee25d44cb895b13460c5415f8fb113050afe15f895b08a214dc4d1899d09960bdc18a833f1132459c0b2895292b725944c1895b13e625a418782bf133a0bdc19f889b219225ea4c5c53b135525ee0a287a11a1a25ec9cd898b1321256e4b28983057e14ec4ce82f712a60c4ca00889b0996114486489bf13224e6c4bd89e109c24d74b43895b13e31894a2449e1a802226486283131b2645f408389690e8212b24dfc51d099614ec3f8856092cb267417b89652926254a4c5c7f11b0925960b282be92bf14ec9dc42bf933a25d44cb82f71316146415f898329265c644a988ef10560cfc18893e912bd0afe4ce8975132e262c26282bf13460bdc0bd896512d227cc197874112a60a6c189810713c125964ce8975132e262c4df8965098a0afc4d187a10a32362c9f9889b12a643240a28259060a256c9c18d0d12f526fe26282bf1346146445289bf1282254c41589f31b1625a24bac99d13e226444fb898b142e268c5118969057e12d426184b912ea260c228873523e9288e296851905ee362cbc58899096a130c25c894312ea260c9b98451143b1c148fa4a179316005c01087eb1426254c19a8d952d5a53dc11289691306044c25c8f7d0eee3e2a509c339243d27de4fb851f09b2361a4fbcdfd05ee05e40bb897b0a3605944a989f71346284c4af8fc327065a1c4ad8625217d284e55a89ff913225168628943128927dea498e4c93e326744f88dfd05ee0d0c44c889b128643244fb8e2d2d0e138426c816512a60c4ca498d931306041c29b8ddf242d27de17b8343113643249cd897b02f205dc18280af03fd27c64ce898b0a320bdc1a1889b21924e6cb43897b0c4a512471649e38e5a352a4f0c52f1b2526fe28c89b385ee381c45249ab8fe2376a4d4d10b2e3125463c387832c7d24463bc877b2c7d1df6297917c827f28444d589c91425007609f801d132d105eb458898803b105c378801c882f007420b877d0ae6161414f82a70e051df620b813f0efa0ab44cb477d808e00744b785730b0a1c0c1858dfd02d609644c5895b1222254209fc01d0d96105c02385730b0a1d4409f8703053e1df44b786cb291a0c4c19f889911364314864895b12d226748be84e12e5d1df63be896e8f9b13149ef477da91a254c0b2895b12d2538c44d90c9133a1df44c54289897e1c543af4259828a1f3209fc25912a626cc20b813f053e26a41448dfe827f007420b8751008e04fa144c259008e05ac4eb801d0dfe0a224a2d4152b764e8a3dac9bf27462a7a144c2591366011c20b801d0ea205ac3f38e330abe1ff43da85370a421e7c365800f02f2005c010817713520acc082833f08a2227423d8827128a0724072808521f20a2428949458ea2175c91c875d0e0a2a8a12cc04712de05143a8801d082e011c4a287cd066a151c12c87b50fba0acc145915a928b011c20b801d02ca25149f4879f12d20a7c4c589a9028a278c4fb89fe928b1d44137813f8dfe0aca00ec01d027e05944c5413f93e21e7c00e814513c20c1c87c830d02f605dc13580fb136615244a2895b11d6574417a93d5067e1ab444e81c9109201dc0438975098604fa4f0c945082e011c15989b3135227c43cf89e1003a05149f489f7142e278c4ffc9ff1433034449249e38a2e268c4bd91f113c5285e4d489f70a8e27cc4ff84e109c6145c4af898312f61314188833b1132233c06891ed1aae0e1c083848e93ff5c644c149f791de20ac19f831112bd27ce196817b024250a24f8c549003a05144a28417008e27c4159830b065a1f3487c880f1be527c600e93e913c226cc20b829f1c8a52340a2833f1132226c4508943219223144ad8969133a4c949c18519134625ecb8c87a113c734344c149e1928a265a4efd0c927592776797903d048a3eb200ec953128a00744cb49d7899637b24e4c52f098a130628c854c85130a24b9e401d9366105c02385810ae6003c0bc8017004205ec0bb801d02d6272414f81250a3a275c3cf83072e2623ac13586250ffa1f9c07d80570cbe273c53e84c114aa4cf455849d793665234a49940111322274862884912d2043c8be8529130614740bb90cd13d2132c07d934d02764ff42638974939f) (ReplayFast.packedGroup 6 0x6c402382b7024a04ac1b28db3066d0d1e00e817720523e940da8fd2824b007412b81b1008e0adc20883470249104600e81b1006e095c02382b70f0a04ac501877105620514a1f90f9060e0d260b28810852b00740d88177006e095c02382b70f0a038c73f412b806e095c00e81b1008e0adc3c281771cfe0a5409593e904ae011c1a3cfc902d504ae00b801d0362003c044803704ae011c15b87710f0e16042bd80210d221fb40b580e31aae288c095429584ae011c4b7412584ae011c5268037003a06c415b8785002e00840bb8125136e043c7a78f5b036a3da212bc01d02ee007c01b82570f060a540d8800f002e19ec7f78f991f963fe404483df07b20e8c7f48feb2582019c912922c852b00740bb801f006e1db412bc01d036219ec0bb801f0af615cc30783df074600dc30586ab0d5a3e647f98fed1fea37fc7f4415da3220072023c037003a06c42bd804706020574b788fbb1405061600e81771f523f5c0da902c82bb00dc1a48a38806f061400e81b10af615cc12b800f00423fec0ae803684af182c51e418584ae00740d88185146e011c7fd88eb0571095e12b801d0362003c00b80890c0228f212cc01d02ee405c7cf81b51f99095e00e81772a81084e00e81771e3e3c8c0da8f2c830b29747e88a2d003905760ae810482f75a7c4a9415d84be08fc3a8801d0362005c0bb8fad1fb628f4aa09775207a16643c4927b07b240fc81383a3052a404a0acc133026e398201bc01d0362003c00b81771e5e3eb451e8ffb2a8200dc0ac87510efe1dd481e903f048a166435e86dd123a22bc04483a307be48648034159803a05dcaa08ffb147a3f6c7d681b10af615cc00b80210c1e48fc1d183e107b2401c81390132582019c2e388a7231e47841c7922d1ede1214930903e803b12ac4ac801d02f205ec0bb818502b20c04b78862500ae297c0ae834b06a6296c0e386ad101505760ac89591fa205dc6f98a39068e084a0acc1850956256400e85810af605e42c2817b02d605149f4825714ba28dc1848a5b04b20cb40ac815d0d221d1c50d4257895605ac0c2800f00421cac40a880f0b22104412c825702091cae0a284ab12b200740bc817b146e4f5452d4591895605ac0c28959003a15cc007858502ee20544078a6f14c209641c283050e06104415989f3245211fa208c959003a05dc0e381c50d5a30f20c2c4ab12b200742c08573001e05e400b802102f605dc395816b130643ac10181ff020a0b441848185038e07146f080e30cb63fec488876d10222544b338d5708225564095418592b205e400e898321d61cac0bb81ff06121b540078021020a080c2b989dd0392021c07185910ca20e144a88ecf203e0614200900692a325640bc801d130643ac0078021020a2544488847e8b2305dc4ac872b001e00840bc801d130643ac08281ff06121b544ee81c901c60a9c16c8203095605ac0a285810ae6005c32d83fd030a20446ab8d0d025506164ac801d03ca05dc8178ecf1f5a3c3c2c8818493bb05dc3c2877f13b9260e4ac801d0ae6003c010817701ca02bc0e281c9055a181c3c4877f020a5aca395c95902ee3f441578212895705dc0bc8959003a38cc18481ff2de2278451b800f002e059439580e503923fdc2af85570f66260c4f490cd08a248e450784aa930738cc7fb87e713c205a44c14ff792b20074719817702f20c240ff89e1146e15ec2b980e5039236343044e3382d22972557c72d287d2a2618f90d094df05dc30293fa940f2abc5448637140d287e17990c69347287c71993e91345287e5378321063e26dc9f48a1e8bef17dc6c24fd182f205dc93680469f93278415f4fbf860e0ae24b4c2f312d13ee616f85070fbd06160458184885b4f3421690ab07863aaa7d8c30f26b93dee2668a2286170c2c87c4f6d901e571c15b4f6b8a3635627afc2fd270618dc9a04f338a3a135c2b04ef18cfa5302777c3051ead3ba6083956e9daf114426584ac8cf705dc0d9418f831e19ea73ad22f2efd393623a83832345392622884cf0a7a0e742f74e458a3a361a716c68106c9036e06d82209c57149c3e04e198d6e186435c4c3b900630ea705c1cb0082071a703c0eb00ba205a003c05d0116001a6ffc3ff254a1a5c7dc4df18ad60e123c7c6f90f1d37be29286f10fee5d34323863b0f7a1e2c16985e9237e161a6f6c4532279377e2928ddd8b3e16743dc4dd9801a00240954dcb828e20ccba14dc989724d626e3d2d3083d36e65358e08958b0cac8ce46238fc6188c3788ac49b6b3ccc0988e88936326c47634a5185422942565c259159528c62818a3083e700140f9487d8a4a21f24abc52d12ad36c60a294f2983b0eec60e4daf85b648ea6c6c51d1be113ee3f284fa8d8b05ec3624d658d4e43fa6b0c5251bb12a8e2658aa29aab15046b04d4b8602578213ec33304f9268619189a093d314744f44cd5808a1992663c5272e9130c62cf978c85d70b741754bd78fda2f5a0d1c5a303451da616c8768984b00146aa4c07800a36ba120c2f904812b3e3cf94c6959b0c5c9a4427b862e09ea528c32b14a12b2e0a29544946b14f451a41ed862207b2542ca2f15092b1e17c967495870bcc9f74a67865e299a560c59d2ce52afe00795d8957b0bf4a504abb8b3a5402126c00504992ae618c94ee942b0c24b2e4913865e2852175c2eb1225)))) (q (q (ReplayFast.packedGroup 6 0x131c22883cd22ce22fa44bca0d05ee1fd41ab835b12ee25f49cd862d087a225a529c16512a91fd60b287f512a929460898ac2949f0c545224a4d857a4ca2522c35d06b214c4387957f26a528de11894f086fb0e4cb8f946b29ce115c22c86ab2d520d1c1be80c2936f26dc468848e94571b2c3d7862527e91fd63fa84d71aa228ac4d24a2f8cb25122515c4d70fea148493987f50ff2135c515848d930a1e6c24689988feb1fd46c64a2b8a6a0c84512ca0b016a054c6c088530e0a2534a988393100f499ca8b47f5933e28943fa853513491fd6522880706721fd45158998891b0d6425f848d145d28ae26b8a372ac2041c4c28537145529165128971134a0bdc26b855729262614521c4511483459c51e48bb810e22ea51fc14306ba0d6c27a8a3d91322ad251dc2f714730c4c6c94a378f32050cae994b32ac2213433389b71422146c483897c946b01b400e4a2f82860d741ad8533097e223c4688a00944b1fc426b8a2f0a6628d418982f71326261419f889b08a24324512939b07e625f251ac7c30fe928be3e187f50a76135c18982f72926364c4c28107021e485c3a0896a945b1cb48fa4a27ab2a25f2512d5170f9e47d250dc35706b226944c28a110f42114470990750952144c1bc83f90e6528461c98984941b146c4be47f592e21fd44d24a0b872635da503c53b0fda158246ac715063204546e7448d891a2354ba34a03865e1c2a500c35d06b2044424749fb85fe46ca4fcc54329b127d6376802093e7173421949e1898a5c224eec4d3187527361188df4936f0d6c1ae888e891b138c270870f0919268e3208020932f01c449649838a421f024b7c52510c91b9e6868f508be317c40c590bf1576360c0ee86e7004125662ce860e92a719f432786b4915f0ca41818527115d254602595fe923b2284462889912860c5429685191ef24c42489c3330c252446067822086c31fb41b0490b8c5a3daa483c5392519240e2e5876d0c11003e0078dee8c47003c31148f3801e372a457c00f1521219e0078aa490cb003c5544861801e2ac2419c00f1b711efe0078ab6811b003c04647b5801e354a3cbc00f10c91dee0078ac88e8f003c6624733801e357a395c00f18251c860078c228e17003c5314575801e15d237ec00f1399004600780108deb003cb0f46e1801e2a3236ac00f15091b0e0078a808d0f003c361467b801e29e233ac00f14e919ce00786f48cc7003cbd3463d801e29c22c8c00f14d5161e0078a668b0b003c5324581801e294a2bdc00f14a115ce00786868957003c5274411801e29021a7c00f0ce50d260078a34868f003c517430b801e289a15fc00f14490a5600789128187003c061425d801e242a12cc00f1205095e0078ace8427003c47941b7801e19d20c2c00f0e6505ee0078f0082f3003c4334177801e21820aec00f0c7904fe00786fc8257003c4194125801e1efa031c00f120d011e0078796806f003c3854025801e1b82010c00f0b0d00760078024802f018c919400f824a095c0238037003a06c42bd817902ee003c0db8fbb0f0a1aac15c90bf04ba005c0b5940b060e03447b64017801e095c01b801d036206dc3fe804714b9003e12b8047006e008400787fd14b9003e00e82570362011c010812b057204940bc813f002e003c0bb8e7f011200dc2af80e5010a3d5c40695d104ae011c01b812b003a06c415c8179024a005c0428f57101a05742c08573132e197a09fc257003a06c4023812b057216042b98305060e0afc32e89fb14d229b431783468257049412b82a11bf9008600b801d0362003c0bb8e7f0112280c0928257008e00dc010812b01c6039412c808502d60cb449290f900620d3c0c2813f054204141098245275e290c51f843f148904fe12b8047006e00740d88fbf102904ae12b8047006e04ac09f877b030a1fdc09282a1003a05dc73f800f0042038c36a810502d6084c70782450061057e31294a4827f00740bb8e7f04ae011c0d882b901c603940ae813f068627ea09fc257003a06c402382b902ee39fc50180e502ba16042b985850af6282c50884c500ee00dc44e88a11092231409e810702be0c1c4078d57027d057e12b801d0362011c15c812502f2502c0b5415d82f205dc874412b803a05dc73f8257008e04ac071816b003a05dc73f801704ae06c4501804705720394349800f01120e8c092826f006e05e4a058925069e0c1c0188185101e3db43e187cf0d520d1c0f38ecb0e423b32095c0370fee049412b82a103ca00740bb8e7f1406011c00b80e5010a04ac196830a825700740bb8e7f01c600dc092825705421dc43c381b1002e003c0448047025628ec0bf8a23006104ae00e81771cfe005c12b81b101ca038c02380370fd6268c3fb87710ef61e1c0f2800f011216042b9815d02561aca0aec0370686226c8648899128600740bb8e7f002e06c407281e5001e022433386a9068e523c51187b5140e4e0c0bd412b8fae198a092c257008e00740d882b7006e04943fb8a5c824b007401b82570362011c15b8785056205e40bb8e7f024a0c145004125824a00dc12b801d0362011c15b878502560d944fa8a0d13f205740d38fd50d323f32092c01d036200dc12b8047056e04ac3b882b10b0215cc0f28295024a1044a1f834902be574492e865e869300dc12b80470691104601b8257003a) (q (ReplayFast.packedGroup 6 0x14642f1815f26b1209641288a4923b24748a34a6f862245ca536c2ab028129ae300892c94d347cc33e87251af6084c36a85f50d5d299ea9786d484e70c843cd8143218a250c139888c833b06749908e748b270bdc2c9932694cb2474b754a63909a251c7c895d30e0a041c4764a5f900a58ea52ec4d91c89245617b891494af148c37e838125752916522943e94a7041c9784a4f88aa552a522c42b1aad290e3a088ec947f16843a347df8a7e1144292879f0f72443c37d82d105ae21849f587de920b12d44824a3d8e6a23b2514c6f92b2d289e181867a9437149402387b8942319cc3c685f52bfa0082500c72f27261404500812d123e19dc33881772c420082500c2391b79277e00786470c7626a63988727004126960ef8590933f03ec6b0499988a25a324c9c3152af64bea4c6c79f0919261619787390fc125f622b947e92ef186c88744fb8ce213ea4b8c6550f8125ae1fc86431219259e0688d5684fb1d0413e42c986fe0e043a382c924b925563168d5886b30e4c1f995148583150c1ac4227844e0b044c6488f872e3ed21aec54102f205821adcdcd2d0d0b362288d9907e656cc046918085830b0425a84c3098a12e44bb8999130a11441668a2d13490b36296879b058212e44c28451098a26642618977096a0d741ad853d072647d49a687050e6a041c4b5831b100e251c4a4888921aa259c37c8a270a2e223c1668dd0920b4f6c99b480787261f2c3e486670e0a201a46bc7cf0e550afe19a82be918345bc6c54375ad0a0f8c1ba834690cf4a1425944f58e8213d4a6d47f5899a28c237bc53f08a20cd40bc943f02c210ac25944f5884212ca1acc7dd0fc219f440a42c7ad364e0a160c227131a0b0428c899f0f3e145c4be82c7091a2612161c0d30f7d0b06113898d058614b43cd835d06b60b041ac816312e10b06113898d058614b4160435989ea2552161c2c7130a089c4c6835d06b20d6c4d2853f120a25540a1852f058625c419486f70fea267c3f487dd242a387c24f8e3a8feb269416389850a7e0b0c4b886f7044e263448289550a5e235a37bc227131a145428c8867133d0b0e113898d134a24144aa82c7130a0b0c4c987f5133e1f9406c867d05a213ec37b867a8feb14bc46042c3934a24144aa8313044e263429789a90aa2238c47790c51056054c05a890512aa089c4c683130a5e1e84163898506820b0c3fa85170f7e25f24d4c9a5120a255416389850a7e089c4c6843f088225f44bb8d99016a4f6428a84cd1435241616389850a7e089c4c6816312e226a44828993087e11044be897701a228448f64905866a089c4c68905277e586475f889b1332267c4ef89669353058c4b882272e122632482d61929da267c6c5896a91af1e643fa48c182860d6c1ae87990a32223c47284c08feb0d741ad84f582864852163c7f50222044c083890485830d741ad854d058e238c16182c109e920e628c89a911490b2641c913c858f0d741ad9183058e0b2490a47f58fea280241cc45501851fd63fa852b06b20d74247883912e2235c415834290ab149443347f586b20d74295848f11ae21540a188c102a2574c16487f50a2e14644d2897112fa267c457c543115d28362a188669403089c4c649cd80da488a4e0c2a1139924164aa896b0a8a03444824227844e05a44b8475b8bb21d6a4dbc3f50041225e38283569073058c4aa47f586ba0d644db4761aa3218221e6c7e711d5089e3fa8977044e294a1abc5371dad089e1898357044e14e43b083cd1526270428e85610fe21ff45508a9b112e290c54543cd8ec20d5c3fa8a0110720f3455384cb0272283241cca011452275c41c4a298fe21ff44d2899f155a28f2500c4c706ad1d86113897d06ae1764263883906860fcc28f87f502720d5c44e88270ec21c1492887bf14022a8a506c51f07e60d6426392510f7e384c500c071105d270625a8227099627021abc3571331271637f90f286af136428e8a0706ae26924e0c8c115150d5e113835712f926ee3fc89d686af294c1ab87f513b220e21abc165044e1fd428e8357138226ec25e89c513b304e4246cd0d0f7e0334417435786ae089c3fa8139091a0bdc863897d12d61cd45518d0d0f7e0e7c417448d896a0d5c29b85610ff2267a1abc7f5130a12f44bb4227844e264c24687f113ae0d5a4e8c38513d10d5e24683570fea272e3f8853b0cfa47cc6e1856129c2174c9de48bf85e635f2246c8bf091a14741ab87fd24e522fe1138992912f12ec522448d82ca26944cf848d0a6a2552246c51b12aa1e6c51f435789960d5c2468ab3096a23040b289d8907323044c2448d891a157c26584b5130a23046c28954891b089c25a84cb154e0f360b288c113950d5e25a835709b2132c0b289d1149e27121abc4d909961232113c7f514a620e444b84b509b2132c1ab8359118229dc555843d267a176452b83cd117e43144a194152ba64e8c7c893a5016a041c3338705044e28a244bca5307fa225a4b4c4cb1aa123062998a0122ca5c8241cc9a514a61fd44bb843d07fa225c18988391216267a41cc53b0fea25dc25a835706b214843f388c1079a17644cc88392726134c4b3896b12d22612460c313117e2304862882b1b7626148bf90bb12d526463fc92e8912f225c4be899f13221fd44bb843d0fce1fe44d289990bb214e41ab8359091a) (ReplayFast.packedGroup 6 0x481c159800b04ae15449048c9f1fbe301212bc309096a3cbc292914f0e7a3cb412b520991c622145a08af11b9b0c5c6e6520781a246e419a8e13020646e419a80d11c260654903400b8102002a903c30903fe080c171865504d61ecc81d51fd8c6e4c428fcc4c52e9d47ae8a390bb169d47865948d8b1631472e17a970aa393278459351c79632390c58b51c3ae562d7a8decb5f16ba4eb459751b9866a02ac05380e106b946de5ad897916c1465e8cb8b60a36b365405a8d57094642a2350c6310d41277e26789df2e9946be992834523430bd449b42c785ee0b1a8cfc3930bdd466e6c7952d1b82191c1a392a681ab0e4c06880d52a420df28cbcb4116ba4656262897f8a5a25fa8c8c9e118b9463685c865ea30f31b43168c6ea2f356fc3054e45a24a449c7225173a3aa1dea8b7c7710f0e12b28b6d1490d7145ae98f8480a2d3199ca5b5165808200fc4ed803ca2c719b46b850b98f4a5692840c39322ee4202766c021186a3b32812d13b2172080278ad0251e2942061c9853d296e43e47da9080a2c31adc35a84330b3a0e4c1ce860ea2bf1e740ff515b8bf200828acc6190b921a9c3484f459e8a3e1c0988eaaa2af0774a45515580de449a4c3c651130d093612681fea29f1e7c292925098671e8461947d58e0a199c3ea4e13a19604641ae83fb1c2545262ce95f0a28313dc910513d846a30d289bc53f29b544d61f583e50b424662898c5cb24cd43f61c9917709ea43f288dc3930a7a0faca64951924b5444e26685eea1ff43fc593510ba1c611dc3e042e580d601b49a6400b80160b948ff50ff9652229458b4def8a7a536c3a08def0e8d2a7e22b8a9e85cb0b941ae44f58a7a43e421984311f6a12cc27a8743210143f629e84331f6a487425950f98726248a2f7c53d086610c493383f90bdd2a7e39d8a9e8f17072c0e285a3258517be2e791b689fb13f423e44af895e115c8e0458588a21adc2c285d10bdd161635c8e190b0a19cc3c550f38c320d220dacfdb205e06d47d650ed89f213dc2f750e98c8a51126c9cd931ef9439e2b59156a1a7051c89a50d18c364cda867c53d09aa18041c986b70d725a1433c8212a15f0b748755081a7da1a42838c5c90aee0d2251ec107147941be10285a903fd418e55386448a1f143ca8b81389917146428b8c8a847b08f425484ad073e449a81fc3cb077e3a4281ec451099e119a81dd1851b2a1cdc3a350398866248c54c868908221b0c4be8c34a06f1adc35a85e90425279e29f86430caa279c3999158a05b0d1c1ce928c9ff3174c2e583ea9fef0e4ca354fd5820256ca6fec7011bf93f4e22884a900e6485a7e8c4c51a61358672486d48733133ca9684512ba2358461a83990bdd3c0618a830f179525de29386c284af25dc12b4df59f760c242288f7925d23c046fa427d8a7e09f26b0c4cf08a2149418486f11ac245b4879931a9f9314645af4dff899e573426787311bfd3efe3f58e4a948b127c5224fbb8fc6392a7bcc64f2e990d6626a83588dc7389437186d5068e17a43584f6d899e0e4c30080d506fb0dec1f1437585ee2e621acc53d072618041ba835881ab0e4c29e837d02f20354b874f6ba18a250ca0a94b927453da602190e29eaf0c24292853d29b61a0c34480471e6b1f048d88c349e5b0c2429284510a7a1cdc39e87cf186a25ac7964f2f8a4a114429e84ad095204bc1ce86fb0dd2011c3a3896a9e5b011c3e04f0190224a64292812e9daf108497e4971828e55f2377c3090dde25c2766c1dd0409292e3d081d9149528fe1c99517299228fc1f54ecb9b6a3dd273ac2050406012c3ce44f58a7e13d2730c9e7043d048e091811b003928de1508a368caf08c414d46458cae19140104e47abfe4b4c1f44e458eca1dc41334e3ba7a6307483790729c670c7cb9b4e1f83fe0b8c8a089da9c27047c0bc879d0131383e09a90549c0f4b4c97084789beb57346fa916c9bff114433989a91bfb0dfcbb34df58caa190c4d44df39f6a37ca103c1dd040d1b2622b86c89be75c7c25984b50e0a35ba6f7c45723e937b632790f69bc313344034dd189aa201a566c7111599373611581a704f1372e382964b0441370e0c590eb04061ecca404dbd8cf21ada6dcc70514e936ce98988e29b2704c479a4d8186e635f626b83e49af70e54ba54d77a18a0bcc9834d5f853e1d226a9c0472e2d33161fc8046869f0fcc360834e98b30bcc59a4c3b8a2e2dc261ac6550c860082611c6cb082252ec3af4c138a2e25e2567c51722e52b262b792b095872dfc31c8b0a85931e842a38ded059124268f58908956f43245404ab38fe64eda558c5190a9e442c9c14aad97025b745c24aab8c5a18bc62c4aa98c061e3236ec6dd12362242553c7a3229d2a963d18dec844f089c7034007844e001a367c2270d9d1b3611386cc9047089c4114817844e205a449c227112515a611385689123089c4484819844e2062410c2271041206e113881a9543117489e4a9b8602297a549c1392509036619787f101b11d862ce876095231374939433b85ee0c4419d889b0f324d7431781d120c613a41204a8d8cce56b2540ca8117012a2e17d9792950b20147204a2b94561eb2534c7eb14d12a064528b3494f3146472389c894ef176c3524a75acfe45f2185c7e328f60c2a392c4412a210c2e3ee8725061529c618a8c3482bf))) (q (ReplayFast.packedGroup 6 0xbd417988d7161e40e459c4cef87260c5429e80d1296e10c46f9866707f605e49ac8083096a0f94676c04901cd323628c8c8c99d70c4c6264ce985ee2de2646c2f7189b13148c149f786220c5464649058a5e251c42688e51f224e8cae994150a9a1c143338107016a24123facb5500161fd421d8b528feb15243fa816a93c713544f147f593ee13540058ce70fea31347254ce789aa26a24fbcb550a9227dc0b54cbb864232ea4fbc9f70a92002c6718921101e1334797902699c710fc5ad49f793ee3f1a567d40303e202d40838ace99770e4c29e90c51286054c0a880b5020e52dc7da86672a0a12ca645d40326b202d48b449f796aa322c4ef800b13ee10ec28b80d1124a32ec068892513ee145ca5b866716c238cc5ae8cdf898a4d6265dcced19de1f3465d4c8b93ee002c3fa8fc698f7363c6e090ed23be538262ac107016a13d23fac54118aa33cc2208ce901a20e4c84094b70862173c3fa4c558a8210ec21f851719d6340c0688393124a4204a5b8431197e173c51884b509aa4f7c6804c4d81a2467a4fbc9f71f8d304e0f89403020e02d487e49f7ac32002c19a853f182636544fb8cf3087633ac0688393219640ec87c8431094637741fd837d06b927de8bf91851b2a0cd47dd8441087e33d467484c501a2432c34190f9094641944fb8aca98273134679843b182633aa626c441087e33a4609c0d1099a467a4d4c4510a7a0e4c30091f52d0a0f8c1bc89a9068e42da567c53d072652dc7da872b09652abe316968694df0bccad6496b8a2e2c7a48ac2f516110d261a3834889eb0e4c8bb84f491830bdc8b8487d862247f21c1c7411ead002e7e3887d01a224941c1800b191623048f08d91165523060688b291242249458f82f723c24414592438390fa0e0c460891505ee1464b858b15058e2dea48ac8c1070621f400596d3291a5c2c5cc48c187060344492887d00165b4ca46892112d623047258aaf0cce245453788a1118a154425a84c3233e2da2537d1a11b16313248ac311228e4d7448a88a1118a154425a84c3233e3152460c31123f224dc44d90c911822e3a4b5d48d062247e449080d1172a392c19f88a1118a154425a84c3233e2db2490c33501a225aa460c639273646421c1c87d0622002cb69838314de0bdc8fc88c12e162e5c80f8f6d067e2284462855109862dba460d6d301a2249446089210a5a153c477882b23d524865678ce31b16228446285510986248468c4acf8622451c98888a10c5a23142a884c31242342a460c31105ee47e4567852d12f2153c4608cde959f34c46a0862d262129be1c1800b2da621f40688541028a29bc609901f1eda04e42768667159d304e2a4880f203d2b3eb808b9894df0e0c00596d310fa03444928c13172225e467390bb114223142a884c31a3e2486724908089df02ac537820289db133c7248451266e4a9c1fc867308f25c5c49093190d650e0e005887d0622034419a91b91c262b3c17b91f907061cb455786830d121144267867323ea29bcb2c9310870703446ab83350a920b0425184ed102a40ec8c284ef0cce130c1c18d15122a341a567c0d1066a46e47098925159e1cb422884cf23ea47ac5b688a109865842567c0d11aae0cd42a482c1094613b440a903b09de130c26283831a3529be89d977e90fb21f458d496b8cfa56144fc487d94de25ac068887d001633dc267901f1eda2d8418f915d0cce5ce478a4a6f92d6002c67b91b692d721f40058b55155e199c9df8451099e28b45af8b5b12d65ce42a8496b8c5a5d5243ec00b01a2249443e8cf7232d21f6068800b0a8205142a483351aae0b0425284a309da205427784c3098a33b467a8d051a0243e4316928921590e0e1c18083299113be8da8f1689db361433e80d51bd5002e005887d09da13bc068892518f62cac2968b1f0a2e25ac57f854f05ea45c24b5c0d1124a15047bc8b2522a623bc4158399238d13be71784ed90fa002c068892512d62b3c4ef84ed0a5a13bc28b8b0913262dd2277c97923962c3a276c311162a2dec5a88b9305ea07448d085170c6229bc44c889b09da13bc27888c3111a101c1158367167e149481e4acf92d615042a48399099e37d24b5c00b062221f44b589e1172e2c445bb852d05ea2b3a4b5c0d10a8221f40058c130c9e27845cb8b770a2e5c2cb8082f30cce2cec9538433018225ac1ce86c2982727845cb8b8f18262dda43ec87d1f7638be8e4800a90fb002c18896191f7605140688d5710fa1144292914f07de0fec0bc8e2f05ea46848fc889b113e22845c78b77118620a446286310a2e154420386a5096a130c1b385d7281a0fb45b54e2f93c22c4243ec1450a4a453c50a8f2d287e28c425a970880172c6c43e800b01a224947ef8b5516822d845828b2f0a2e0c5c3cd852d03a20be411591b7232e153c3fb88e31c5e22327efc0d1124a002c5aa8517236e465c3fb919a90fb002c068892510fa3de45aa8517236d21f65aa8517232d002e58d96191f76002c43e80d11aae24940838b55193e1544797c4c516b9327e47188e9110a20a45a0831716b62c1459786a1297a435243ed6191f76034464f887d0aa1327e25a84c3098a33b48cf88ea90fb03446ab81071f76239c4248b5d098a04ec07d887d01a2095e6ab8107280a04f2005c3351f7615040a291b901a2355c4928e13020e) (q (ReplayFast.packedGroup 6 0xc744f1843f18ae13145c74c57887e145c60993f322fe2d2a393c43f17251b96364882d0016058c18f843f0876145c68f8ae519162da2364c82d004a002c64e86c9044a10ec3728ce718ad1b9640282250876433c5b746c98016058c18f800b004a20b464e8585801620b46fa8e3115a608f625a853d100a2a6c2c285f51ac254b439386e5047a1b22718c43b1c62339c5834e31896a14f44028a9b219e2d0c08794b323ee199c38292171fa640dc89395fa9beb14b4402843b0a2e15349ac88e30cce43142348b0715ba2a6ca748b42993b10ec28b8c9d1bea38bea9f8b989beb058c5fd4d1b898a322a5fdcdf517f64f5c2628d1a9beb2ba418f8c8b16d9327664e81631c5e13146fa4e2f9bea54fc575953f0a2e14bcb64854d020e239486493ad1aa6362459f4df5aa7e2e5a64ecc9d02c6347e2628ae7087632ee9eb8b6a993b10ec0b185170a5a153447290c911c6250c64e9325275a32ec56c8d1f15ad32ee296854d11c6431418f93590cce594438296c9282a041c05a94b7168623b45984c9d96d632ec5734bfb898a2fea623cc9d2706311a4bfcb1112fe2c0a6f9c3fb08c137b65748ba927362b926f5c4b52b7937860b18ad49b272ba49c18ad29b2317e435c4d73a6b2178c3338d729b0b058c5744d53a7e62d426a0c0e30395347e28b96510e0a268268acd931d192fd69f98b18935f406c4d78f0a977b1c0408195ae97530bec56b4a098102039a491c62d0c622ea23fac51721fd009600589230ffe0c0c3cf8025096a149488787bd0c4a18ec32386e9144e015c9288347073a44c435b40258016248c01287f5177a10ec58e8b6f02c61ffc28b831f26b2282405a940315b92ef600589230ffe407a567c43b087e131468a4923804a278c416c00b203e0d4c7f6472b84ca189402b81f2804b0094b4a800a804b002c181882d0ffe248c25a852508a2443c8fa863b0e560094516c5eb0d6d248e00585170fea20b45168393124614b42a688e308722b3c18f8ad4959f14b42a688e312863782491cb2b0a2e1ffc181892315d528b60b1800a8873250c862853d0872574c7c885091dd120b63fa800b02c620b4516843f159e12d45de8c74945b14b40b185170a9e238c65d8a2c977b02d45de831f06422ed25dec4b50a5a201c4a684c510a650545fa4acf887e14b40b185170a9a238c4a18cbb176a0c7c6f04a2d95ca25e456a482d8016058c3fa83030a2e20b4516843f1a822fe464d84c5124528b67188a2d096a31d429284512172038c8fa8ff9144d28b626690a892470e4c18e8acf280602d4491482d8016058c3fa8517105a10fc6a08bf919361314516482d8016058c3fa83930a7a145c5958bbd096a17bc9a680b5020e20b45754bbd8a2e2bac516c31d182527de09f947e91af5c9c07347f592de002a276c7e9186a5254bb0437d89865b8206acbdd08822f4a005c00b11ae339c3fa84ed06fa27dc06a8ce92da60cfc45088c516c62dec2618e0491af03543fa84ed06fa2de45bd849916ed0df60058549124205aa005cfc709da002c546800b09da035406888d70a922a341c98fb5145a20541be40d5977a277c06a4d0b809a442a683c3f321d10b3626682cc8be30ab42f841b986a606e2276c3fd09d9127624e917299ef192ca2c4a4589422912164c14505910c2e2a1830a93f70c8c4fd49538fca254a516c4d5145931ee1898f0098db0c246f64a018fca28024b2c32b12c915d6195857490b70c5c42d4bbd89da002c5468bbd01aa135463a839301a211443788a970a4a47d4097806f0e6a0c1c7228c7a977b03542a48fbb02d503562a480d502d52ede184864f0f812ec637486fb069103562768b770fea13b406a80d12c3227dc4928b1f16f62d148d793251612253ca29882b2d122cca06ac00b09da0354546cb6308822dd24d4cd07088234a206ac0d51f8d22ae18883131761035627688ab01aa2dda455c0d11156235e2668c74915703441c9911306f913b600587f511ae26a427689e3151a2edc267843b177a266487088aa977b10ec56e4bb7a77e2ef2546c8d7001626a44ef89e289db26a446b800b0fea2edc4ef94e5177a10ec068852d028a04e429e84ed21c22a325dec43b16dd2ede4d4800b13c710fc21d8b689353235c00587f509aa33dc4f189a9176e135421f8c75016a2ef4636852f02a634168628cb991320d0a636c4d517f22fdc296880705ee42f25dec4d518ea02d45db853d177a14bc0a990c510a622644a69689100e32e464d91a1073231b25decbb709aa14f45da8bf90a5a201c4a7882b2d1246845de8399174d33de26a8ce719de1cb40688a2299df034463ad4b72102173c5114bb786220c541898bb691af235c7e34097812e078a46bc00b08761fd446b8cf712420344677892518ea2dac21d90e10a2e31342968b6e99ef235c005843b19ee5864068892516d6145c2628b6f27be2d0a67bc8d70fea5864677c51719de2e5c06ac4c5099a035481348d7801610fc21d854911ae20545b480d1124a52dc67b837da076365419a83930a7a03442188d5707f6128c0bc837d010617fc88d48d7801610fc21d8b6911ae034449294b719ef541c7bd48d7801610fc3fa80d1124a33cc46b8b8e99e70c3c5a548d7898a0e4c06890f9296e235c6ab81070d122a6429e8431067e2274424813b01f613346a948d785e2) (ReplayFast.packedGroup 6 0x2b6447188e9128620a40698ac515a618c453b8ad10546365c11087d5255903760aa80250016145c340892f01ba27bc4cd84c512de354a06ec52f01ba5d1458a8b93172e18c421f9153098a23a44148a7715fa0a8c52a82e3255a47642518fee81bb2e645898b95172244dc43284c5087e199c06e492f8a5e145c0058ab313de266c2628d530a9a24bc4b9499b8a2e2e3c5a6843f133527be5a789ef17291a060aa800b15161a02567d49b288218948729357025525ce192853f0fd225cc3ee868b0e0a1cdc2764ab381a62b12340c52f0a2e15342a793d7159d05560058905004a145c5598aeb15ce2ba426293df06061ffc56c883b02aa1b4c56b8ad315a25a640bf8f9f08761a0456e4ab380162414012851715662e5c5cc84c506061ffc6a9883b02aa1b4c59f8b1515fa5a640bf8f9f08761a045b74ab38a5e145c559854d0986131465d4ab380162a2e4a288e2945b193ca20468181a61a04a5b4155958a0384636402582da0094005822502aa2bac572852d087e5e4cbc18ba914da2b4a0aac2250a5e28b454590c522fa2acc15293151726055458a4ab3969605545814a8b91c624d48a99383161d28b62978225064a0764536872717262a2c59f47278a5e145c89788e322a615342618c568d930a94989416d9c5a002a012c00b0d921c9c0b684c526de28b45728ad3087e0092516c4c5064a145c4e493f311ca43249c193ad16062c048bf913704620a749c6416da6de2e3c573816d16211c9e2a487a70d92202c00585171566131439388e311ca43245169383173e2b4a516d0c9275a28b45758ad727be20ec56c47278a2e15342a8852d0e4d2ace5598b970a5a2e3c0aa8b109567145c5cb8b8f15ce10fc6d346c980161b24482c53f15651b2600586c9120a034c34094b7173e2bac5698add0a5a10ec5584b9f898a145c4e493f311c623948649383275a2c545818b01053a4c52516c1d9064a44bc6a98b3f13c70a740a046c9801624145cb8ae716220c843644905864a07649e048b1862e4e9a433c53d0726545ca5b94e10a1202d4b52886690cb18c49994789904622c22e1c6371a8512a60878d2488730d1c35a437d8102072204bc525229e42e404b423d868e28b20a8c5152da621945bd40258b8618e2005c025163e009448281510a2a002c5bd8a0d2da505460a880250016058c56f4151801605441128905004a2dea0a8c00b004a08f44828789063a14bc0b1853d087212d47e884c506fa1e84194839308a2215454b84a91a5e041c38287410e6e1cf40a891ff199e213453a90c9195a18e462e89e3018e03348aa801111e62a1c1bc870108fd278e29e839308a212a439b94b721f21d1c1bc870108f110e69f98439120a002c29e802513c6334c42a8cd093c7002c012890516f65d145bc44398a5e153447296c9004a278c5a290c9275a041c482802500162dec3a0843893c700945bb47898a5e34b41128d29098a15349f996c911ca333408390c92e8a1d043c48d2a920b002c0b1802515be08f40128b75131e25344628905105a1542482c441100d1e2647693ad19550a0e3368cde847b009458f800b2a7e00945bd800b050608f42c2d6952da508f6141800b02c6009411e878919ce130c5e9423d80160a0c402823d004a1b94261969527ae3422141c23d0016058c012858515be241428a853d2da62ddc3cf83031c424ea43de8451267a189431d804717622d1402b874310ce024c191828306a924163ff96d28b0b058c56f858527ae0df22c2c31f2c2a4d6405a8667254e2de418187ff17621ef211ec00b004a161440285190f4e058c482878909862f4c11e8bfa8f13201418f93590cce1adc81387891ff5241640285190dca20b62618807a7ae2d8a372c31f2c2a5a4c9ac458582c62b7c28c890521920c7c5bb84c5267a4eb46d081f10e0a041c5a2843991da2cca012c585105a10fc21d802500161b944038c8319320e4c9c18163126a24fc5da8439118a326c4e48225192d201e01285850dca20b421f843b0a2e002c403816313c6350c68b8bf7044a304c69f49e382c610fc21d8517270624d449f90c5118a278c1128d1919c22fe2403c6e50b0a20b421f843b004a002c18f8163193a14b428b82fd270618dc49a90c90bc6250c48284b5100e2f52372c00b173e1b945cf800b0b0a0794416843b004a058c5ec880517f6321499f8bae97b3058c0f285171bc2241419090c90d92322c6234b9f801616140f2882d087600945cf953f17b220145fd8b6e97b354fc71781630a2e4e0c49a893f218a23145ec8aeb19c314bc18e815302a2153405a81071bd52f665ec89c91a392e7e005858503ca20b421d8025063e058c5cf8805175e2db45fdc39309aa18048bd8e192d452ebe2968517270624d48648943120a374456e4b9f82c60c7c28b8bfb0d9314b428b82fd270618dc49a90c90bc6250c48284b5100e5b3a2c2c82d087e1b2459286c900161614372d53f1655161600586c9105a10ec0b186e5100a16145cf90cf175d1616005882d0d921b940b183210b091b963728de09917346c64246e58876145c1908b271a362c72364c82d087e002c36486e5044a2e4c364882d1916002a64ecd1727ae2fda645c163087e2b9421f843b18af4f5c5b446e58d9220b400586e513c5304e262831d18264fcc8bf8ce093c7058c21f872715ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b722a7c2f302fe577c16582468877153c499851718b228b45c0854f087614b459a83152b5a2e0c5b2866700320d6a4bfc3152eb5153e29685170a9e23bc41596491669257637989c0928b1c7c9b8468192ba1bccab34161897258b20afcdcb2d61053e0af8161029e2d822bac2a10de652a4aeb81850b224bc20a7c5170016058c5f68b850972153447188e9218a20a45c98aeb087e3bdc40392f31aa60c3415d8b2b016a5e4c5cc83032c7a2b145cb8b150c6229dc57e86d30546053c52a822125220784779856f0cbe573a0b0c15f0a2e002c2a4852d0d0205ac5ab84b90a9a238c4a18e1b1682145c29684b90a9a238c4a18145065a2d6c21f89791636033c4a28b0512fe18c45af879f02c22d7454583070462502c1508575246e077c55f8832951715344728871165e29540e781df10661a8c1538c2d01025dd40e546a3960a0be43518af0928b10fc28b8979158a2c6a340c52d0a2e058c4a284b90a9a238c4a18bd50a2e14b45d48ae5087e25e456a80d3158a2b4c5588ae90d0258f4573494582c614b428b8b7f15c210fc8a9897911c62514590484b8a2e2d1c087884b126710fc5bf482d9c362eb4a868bc68dcb033403f80e682bf38b40af4161974e23820afc517001620b4372816319fe2d845ab8b1b09720c7cb28854d26b21c7c472866716824324196854501a210d40b0843307f6045c08e859114d6057c3fb86b682bf2d8428b93590cce2d7c9c18b050256057c35b80e705e20bec01f80411c3e2cba372c51717da2ebc3728a8b097224cc2a688e312862f645eacba91c362b625d7cb6116ae2ea456d4a8b97da145c37284b90a9a238c472894321922a2c28b8e1b17522ba456c938315362b4a5d4c3211ded1b96402851715c22e1459086e5096a130c5b2860108d238643338679296619cc0878795054a2d1a54ad74d001e191c31d818492670c0c52f482d8a2e002c4168ba9098a2a540b18b6112662d5a54acba9152a13145f6854d11c6250c5d795612a1a2b525d7cbed0a9a238c4a18ae116ae2c84b0a93a30ffe5a4a5d4cba917a520b628b800b105a2f545d484c5175e2ed25eacbed17a613142a688e312862f545eccd5315d52f569ef8b192a1a2d1a5e9cb271702201c5734baf8a5a4f7c2a688e312862ebca86816318e52ebe0b18cbc926724cc58d482d8a2e002c4168baf176b058c5b04baf8a5a2ea4262854d11c6250c0b18b572a1a2c6a5d4c16316b920b628b800b105a2a565c28a8b9656201c575482d905a2b8456a89a995ce12fc499c70f2ca120b61908ef717062e045ab8b2113921314b2896c911ca1c1408390c911da2a02403c31d1ded1f362208550868b14649ae416d862a0c4c5f140d5a2fe09f440a40258626513a005c345001600940b680d50f9a0cc40678b75233a2c241a1889b2192201c31c8b7b1f762de2403c025001605b43e680cf01aa0cc4aab919d16ea0d145328bb116f1035601280d516a9006631280188bc318042f043458016009406a87cd019e0d146ae802516f50d160678925173e2d545bb8b4516120bd499283452ab91f3606a8fc682a31fec6e040d582c6009406a8151044a2dea0a8c02515be002c012816d01aa034c2c281510f9a201c220882d0cce0374546482da966154c083810f096a56f466148078f9a1614296854f11c643148be8b448f9b161429682a5262a238c416854c82a305b40128b7481ab002c06987cd02da00940a88bdd17c6446434787e91aea03745f08ba301aa24ca0a8c0250f9a002c0b68807098a00940a893f300162d1454a8b7a900f034c6988bdf22321a3c6ba852f01ba26a46988d29222a5e0c62e47cd801600943e68adf02da00945ba8441004a201a3e6cadf16ee131454585508d4705fc0f440258d46009400580cf1ab91a8e012800b0662033c492955702da1f343518b9f175210fc6798bb1087e2c3c432931117212ea6005802502da1a8c5cf87cd0662033caab892517522ebc5d8c79f0a82051422884cf0a4a1bc4289812f08f25d5c2d39670975f145c5d78b5117263ec45cc4bafa30e313cb9a8c6e9753145c5d397008d4705b4012816319c600940b18b61001600940b180cf124a145c5a086a3174f199c488497f95622c123e6c16d004a002c0678163124a1f345d3897f087e2e4c28b8b0f05ea28b45c74ba7801600945cfc3311467033c8ce47cd8a2e465c21f8cbf1a021f3468149ef810e039a4bfc51712fe0bd451989ef172d28ce17a85172e1525fe58a8b11098a25fa516c52d062a31324f7d1f9061e2d42499c639127e2314499855093cf149402384cd025e485a4cdc2a92bc118de5d3863717ed25ce18a9578829f0a5c1498107029e36ba4b7c32b236524ce39396ce925f17a435b48619266365a012c0251f8d1f565819383169d13fe17b8ae8831f0ccc29f93b10d0a21843ee87370d16076418484ff186a063cb2b47278d1e0372364c43f2ebd13fe184833303b21b2427f80570c4a42fc3e0821f032e1bac25546c9866607644f390bf032e398206ec0d3296d009606e8025001605b449782250faa0c9439382e32d2a14bc5c8915311c64314364917d169d24beb4a8ae88fab5a545cc41558606578419281d91c4a28cc3278a2d295a06fc35c40dd804a002c0aa80dd15ca2b9c57486812baa2baa340c4c5087e145c29691950a96) (ReplayFast.packedGroup 6 0x151c19a83050a2e296c540852b0a9a239c424828903161fd409e813b00ee03eca3095190d8a455c09f8a6b26711b1619a85472a3250fc8c28a9d2b6e515c362826a8feb041c4b342898a2e14ac2a688e7104e21244718885056e21f408987f51802306c18b948905124ca407d86cb26d51fd609e813b00ee03ec3fa487d997e330443e8c08950356242a38335060a33ec67e843f2ebe18cc4738c171092062c0688d57020e04ec09e80fb00ee518437f95d12a3229ae89e826a94b73f1c00c800b2b12270428b8549102a36548c295b728ae173c010865b01a21afc6ab810716ae14ac2a688e7109228440c590dd2671284615b8ffa938300642fb8fc69097537c0e247f5ad6e54648bc46c982c600649b7800b02521b245088ad902263dbc364871b14222b64089800b02520d4c7b9843f15c91c6ea9f80188d93058c00c800b2a7e212c5704671852a006400586710a2e2d5c36484b903b20ccc5a093f32b162b6a364c51716ae14ac25c854d11ca432438d87f50d921e3e3f195f48d931c6c28b852b097215345a0811311ce209c42488e3110a1b242a38335056604f403b878f1946329421f87150c665714bd28c048f1f044c3c7871516b91c6e28b852b0972153447290c90d92539438d478fa1aa0c5c58d46718ce20a5428b800b00321e3ca9f8a5b0fd2058c09489c115ca10fc56c81131f0d296e00580190f1e54fc5088163145b145c25c852b0a9a23948648dec9423145c4e0c4b9100e2fd23c8c54310a91e3ea9f884b02c62b8214ac0190f42152414a82310f1e278c6d8816a8f1f1e4414a800b0f1e2d5a15fd40b134a076c15f487d887e18ca15fc2310dfe0afc135478f803221f437f878f2ba121f643e83050f4215244e0940b134a076c11882bf04c609aca9586ed0e021d1a4e0c5170d910afe08181010b220afa4d2c7a1060a502c0ed832f04620514a558197032a09642c8865690fb0cbc75f4791852a21f414e801906be302c0b189630f222b924b1c5170a563bdc40382bb12672ca4bc98b2490fb0a5414e80191816002c5bf8791887e3fb214ac2950ce34dbc00c44ed8cee19c450842958032002c14a84ed0a2e14ac25c854d11ca432414a854702c61e44b0b93930fd61fd65978b5b2c862d7a3c8c2950972145c295854d11ca43240b191bd0a2e14ac25c854d11ce209c5ae87910d961bec374875f0e0a16023c8c3090a4a1f043c7c6550c8618f48d885868e3746f418484fb0fca149456544ed82c62d5a14ac51709da1b2438b82948d932b6c4038b1a852b0a54364843f2a7e2b92364c5170a5612e42a688e515ce43243648ded0fd2407a364c3010fe61b247278ae88d9320e456b42958a2e2f4c28b852b097215344738807104e2394864832f052a1fd2276c4ed0e3614a42978bcf2a7e582c5f386c917d11c6e28b854d22a61c6c38b8a6919f51c5e18087168e375624a9f8efc89db239447390c9104e2d5c18084ed0e2f1fbcb1d44ed865e2e042628717052b1fa42a182950fba15bc2b5870509d91c5e5c18517150118ce473882711d220a42ed90f1299657120a7c4b923050066005814f003218ca36ec54d11de20ac49b4633970a15ee28b85758a5612e443c443b84620cb40a28a5b03b60c14a5585748033053c2bd80190876145c25c8e0511de20ac6b7871f0c6625cc58146338a2e12e470288ef10560c5431995790462145c25c8d6f0e0a2ea438d86dd0f3e0c1c38b86f30542575c5698aff24562694a05471b8a2e12e470288e31286263c58746338a2e12e470288ef10560c54abc86dd0c661c5e28b84b91ade1c3c58846dd8972523438b457b8032053c005857b0a5a1c6c45088c522a62dfc38d83150a5a22644a187cb0cce1b741b28b208dbb145c38d88a1118a381425a889912865c4438285e1001e2ab22bdc43b029e002c296857b0f1e1c6a2bdc5170af61b7438dc3152af22c2a36ec8991142250c46297111c0a1c1425a84c5001e2e02319c7f711d515ee11883150a5a145ca468a2d0bc22c84195871b230656b444c84b50cce250cb88870517020a8406993c12b5210cc0f08a6b0af61e422f0cb0b10fa2e0a00cc0190876053c00585170c66514c296878f068500660a7800b0032178436e852d0e361e3e45088c522a62dfa2f0c43b0a92053c19c80191022002c3c785e10a2e12e470288ef10560c549ac8667175224cc25c8e0511c6250c4c78b908bc312e42f0478f8e3614b428b88991142250c46297111c0a454c38284b51dfa0a843c740198876053c00580188dbb145c25c8d6f0e3e0c542969133169d178628b85e080331b7400c4933862a0cfc17b8b2928ee2ba22f0c3152eb900662f08517062a14b438d88991142250c46287cb1c0a199c28b89331702130c18a8b83262200645b24933862a14b42628c8d27be335a2f0c5170e3622644508943118a5c447028705096a130c2628b810bc22d9238dc315067e18ae17b8b828877053c005843b0dba18aa38bc51712fd1b7628b863389725c1c702462b966a0c54296851705e659248c188a1097223148a98b7f2c9222644a197110e0a14b418a851705e6460c25a800f0a2e14b41798315230612e45168b808877053c005843b0a2e12e470288ef1056592459e851709723814477882b2c9223948648d6f0e361c5c38782f70bc61eb4315863312c6)) (q (ReplayFast.packedGroup 6 0x1fa44039119163d1e5e33b87968ee754fc2c245758032002c3b98b7116aa5b4c2ba478d898a21e23b9c1632da6002c00c858516e20a5447290c90ee60a743c68b7915be18e44038b0913c62c7a3c6c2ff2da62dd456f87f32bc2201c58f4773ada6002c00c858516e20a5447290c915be201c58f878d0b0a00645bc87730c722ddc38b8b088f1b2dd43b987f30cfe247c5bb46f182c62f6a2c2c01916f6161400c800b16e22d14352c4b90a5a0c6c38f878d09c636822c2c57b0faa1614352879f087e00643fa8145065a1b7419684b90a5a0064412851516aa2dd459986f12c920bcc4508a712b5a23144b586670aa2033c54690cb0182136c0974825852a23bc4158b552c922cca3fac4b90a5a1fd44ae80fb15be04441908d248feb2b7c5aa8e0316651f562c286a5087e00642a4881311d62d545bb8da916651b76183823128160a84ae886ff0c3a09940f9912a8bc3149437f95da8b0b058c00c857b0bc2161436e46a5803210fc3528b7916ea29945aa46a582c61a923c8c3190e2a373a3c6ce1b0226251238dc4c5104910fe00c800b0e3610fc2708c3b2da62dec18a878d11d6514c3fb891516ee42f44ab478d862a2ccc1799649238a36a4ad68899168a2ddc33389430fee5d3437887c90e0a46c44978176887f1c6c00c800b0f1a2dc45bd84b9052a0c546b788ef0e1e1c7c4158b77168a5a243fb8b3329a610fa3c6cce916e22dec29584b9062a460a38dc0190e36058c5aa477396f220e4599471b8af6006438d85e10b0a2d5238dc57b00322dec36ecb772ac22b7a352c57b00325b4c2f0c29511c6431456f880116f515ee005801916e1145e180963a889f044c0888bbe825b13ec706864f1c4a04b42278258854f180c15386b91c32191c0c293c70f1910fe18386f31b1e0a8411886470c76559c0c28aa88583044c38a90d4847b0c0c29293a90f7a191c31d86e9047a011a14ac52b1ad10a2614f952680330a2400c851700160a54160857b0fc6188c88c94a30bc20bd421f852b09721534477882b2342538c58c443f85ea145c5a38b7f29c610fc44f978510522b84a0d86a08bc32c2c581852b097227542a6457b85820a5414480190a2e002c2bd857505ea145c5c086a52c322dfc21f89e08af7145c5858b112e0e5c62160c2950512006428b800b291a0b042f0852b0972153447188e511de4314864882b2e42364ca7187d50e5e50fc34786dd0af51786a4683390a9217845908b0b17064e0c4a0882b29c650cc6f18b4685830a54144948d0672006428b800b0a921c6c19a82c10a5612e42a688e511de432441594e30faa1dcc2bd830b1bc51dce18891a1189a2c42160c3390a920b0438285170bc22c845c08b832232131449588151d7e2cd238dd48d0a2e1a9429584b90a9a238c47290c521925c846c946a595c22e042978cea8af75b8c57f430b8cfe244214ac2890032002c14a857b06721524352830b066a05aa352c6a5087e27845c046a592a62dfa338c30f149a538a227c59f0d710a56144800b052a15ec5c1429580160064144844f0a2e0bdc352852b09725e4c2a688e311ca23bc86290c910565c84b358d8b0d961c6c3b9829515ca51e43388c788ee70bdc19c8549102a44648a389328e37145c29584b90a9a23bc41588e3218a5c8417b979315ca51e459283112d122ce2362c6f90ce11a9600c800b0512113c9b786a5228e2c82352c517113643245578b7e889f145c3528b830a5612e42a688e3218a5c8422785f715d1113e28b852b0972153447190c52e4223bc4158ae928f22ca42278b3c8d4b145c2ba83390a924dbc53486a50bee05aa352c2f70a2e2c84188833f156e226a338c1451dde0a844d294808c6723bc4158b4f1c862cf2227c3112d110a562a6831111810a261448019001619c414a871b16ae145c29584b90a9a23a441488e3119e1b14227961916b610fc4b381070d42199c06886a5287d113e36283070a2e14ac25c854d11ce212447288c311c6233c53f86ff0a4a23acae88b5d0fca1894629843f0c662d0408994890e2a03ec24884f3089e45aa319c8eb0fca314cae886ff060e151c19a87a10462502c30e865f0b52099414f863317fd1b1628b86c48e373f1c14ac163003219c414482952a76006438d87728eef1fbc72047738a2e12e4295854d11ca432447188cf218a364c08892f3016a1dcc4b142958ce20a2400c953b0032002ca9f82948ee74a1c34786a48d9303ec0b046a588661c141c384948d47034c9e246718512006428b800b0ce2058c3648b570a5612e42a688e311d2239c46788291092209c5978b052c322d6c21f863101a2355c08386a322324a1c3f1870516ba1254ae28a770bb204ec09e85b901fe4692351c10711ca2c145ad8631165e0be4474882910e22c6c0e886a1193e1a8c35281e90cce175c0be91e3287d19c62a4867102d51b2628b8b570d8b14ac25c854d11ca43248e14671851200643c8851700160064a9f8671097214ac2a688e3218a28b477b880725e60aec05a93c5126519c63c8829595c22dfc297915311ca43245618b8285130a5433886c90032002c7e3828912ce0c14362818b055a212a362c51716ae14ac25c854d11ce21243fa8af1027a01dc36296b70ee63fba362c6c51b2a1ddc81346c58f0e1e14b9f428980323f1c19a8a33001656244e080191f8e) (q (ReplayFast.packedGroup 6 0x19b49d294b3128e041c0888caf2cf21d341148353052123a606380cd0dfa23a400e4953991e558464945b7816a16da384c7092a76001e0038b588e13001c7088b58800f2e1c58680071f6e254c3848a1316e528b61f992cb0a26115c2b94a138a4e1e7c4eac33105861a82384c95329aa2754384485190a22256068854514251c2638488951131284e92e849d23d922565c68b23112a2d224f0ca7d0a4e1bfc0818381257127564ea852712a63edc3cf89e101a2106a4f0c3350d4127560038b7292a73edc0038b730a4e254c06bc0cf124a151470483f3086a047408b91ed0dfa488c06b912106ee20ca4bbcb8d16fa385c5c44961897a25824a9cfb7000e2dcc293895312c70cb4068854521960fcc21a811d022e47b437e849d253d254e7db800712a62dca4b0c4bf1a251ed618380d10f69254e29382c9865a0344865811d022e1bf416448e987021062428c3072eae36923f1c31519291f661f985b68d4315143504709ac5e55e236ecd3d29ea324a350c14507e603448658513149e3ed2164c2c9224116de4b885698a7a4b2c8f6849d073e057a208c3070a7e149c3cf83f3083625c406380cd0dfa007494f84191c020134320804f08221ccc3ec87e10f6659ea20dc53f0a4e1e7c1f9925d23da25c454c839f0dfa106c70087470e66115ca1c8c328a9f150c12bc0d32b81057e37e929e813b194c4bb4007970e2c3404e83fd05ea095c003962f02be2e345a4833d12ce22645be889516462ec4704415f85ea2e3457190c71691001e003832d028a095c04e83fd0f3e153c06789250dba18c417a8b8d166e2df418a96890a6256b444c889b0cce250c438815f15ee05fcac795de8a9f0bd40c0cb23171a29c42988180800f095c04e8851000e08c41508b8d15c6258cabc832b2b95001e428863105ea2b8cabc8989171a2cdc06e889b0a6a258c4b0873510e2220451c8c2d2bf2042457b854f03d603fc0034257813a1f8c84f8fb71f76365438287e311d6091659b8b7d14a22d2206ec313166e27545be409d970e2c3404e82f50c620914b17833d113e20a45c494212c5e0cf444c894316922e345b38711271e259c3e38b2301ba2df2122cb8907fa284c04e8ae30c620d0c5a48899113e2274187888510522124a108b6716920cd406890cb020e091459b856916fa51346ec84bf0166095a2b4c0d115320cd486585470726561c87c84310d12104436183fb0b3a169c0bc808307cd091611590d526521c147bd8b7c813b2e2404e8a13171a2b8c70b818194322df204ecb87161a284c5c4863105ea0cbc3cf8343113622744388849104e0274183823115c60344865940b1432041c0e78b7d03d212fc0be8c2329f604ea04ecb370d460cbc04e8a1915c5027631883390686227c4149421113a209c424889b10e2226443b82f513122c8c4a98b7d16ce2b8c18881d103ae027425f80d1219607a454c8107030205fc09e813b01f609143af876311d216dc38486670ad21a848f3883500a927566bb8dba90c30cac43049c1a8422d9a4d2c70f266254324becb8d0db62b8a4b5c0cd0039259e18a969c81bb199c06e496396462e1c4b0d4d514e214d4571495d809a00422c3c3090a4a161c79a463d8a860cbc18487e10c7a14943e0950b0b0d244e0ec833306122b1407080cb105e41bc55384ab1225104634184110e8e2436399897c83b7076c9bc461787f224321f8c2690f664e220ebc3f10cd218a40eb861692b314cc08a87152bca0af451c4957aa32212c305495396b2258458681ed164521ee336887a8eb7199c01144bbae8e1c3c25d8949104e1d6a34ec43d0bb21a724a2c66d004524ce183870a90f7252c43d894911122b32497c997086924aea088958923f147423e49158256080a488c4cb133123d6375817682ab1ffc0aa48e98a4a10cc060952f008e5c5409748c1846209aa43cc4d1299111ce3cf8cc508e5094e12994ac90970c2432a859f0f81209683f90a507823a923fad0eb01ca51823c6d0071d9e100480f457b8fda4f0a1b0c72d06c115d614688f489db1cbc15284ed123d00663198671060e161453f85750af61f5400c8b7716aa1c5408984b90a5642ec3c6889909c6435a3eac671104a18ca338c57b2da619c400c857516f20a54477882b0032362c5aa46718ce218cc2c286f186521dda338c01900161bc45b885752da60a54477882b11c622145bb867116a915d600c857516891bc60b196d3001600642ba87f51992348426293f30de118ce2ba85850032002c31987d510961f8c0b18d950e0a2dc45998b4514a22d52425c6330b0a1f542a385750032002c4258b7116662d141158b55061e390c44c887916ed1f563ea86328f231e4427193f290f322149944633ada621e42ba80190af60a54477882b02c62d543198d8b168921f60898111178521e62ba801900165b4c5b887f589722b7c9f98b448f2f15ac3cb45878dd21bec2c345758aea16143fa96170a8e0064005884b16e22ddc5aa852b097221e43c689e1068614542718a8d11322274467884901a22a646ab8107092204ec247870501f60e1ca1f84311f6a1a241fd80470b220dec24048798fca13ec8c28d9504b219dc3238a1a909721542c247f58aea15243fa816b104b54ec2c247f58aea1f562c2801900162dc456f8b331c062d543ea851514191f565998e0316aa) (ReplayFast.packedGroup 6 0x30d41198625049606540fd8ec101863c1c1228667042a274ca1f85d31fd5092e0c08155102608a415b854727aa001c06e8d830f6e255c00f8af6848b2d645c38af717120d0c2ed95a7113d08a64098155000e0374184879f057d060600380dd06121e7c0c582290de60ab46bf94812e1a434c0c0422981ba23ac00380dd28a6001c06e8155028a0c2440993d50a8e574412281f528ba08a43fa42458dfe062c18490eb05c609ac081810101861e74a2580e68453546461a415581ba001c3cf816b02aa07640a08325159d055606e88eb000e05ac0aa80dd04521fec3ff87e904963534122424b97662fcc5f8824b178909161488245192a0d4c4a9429198ee336466d8cdd181e19b44ce424b973a0d7c5f742458b6e25ba114c2a91b8603949b34181830223aa0c7c5cf004106066e1812b00fa4d9a0aac00701ba08c40b5829d064604b618486ff0e56574206ec00701ba04b40aa816305220374003812d061209140c08ca119662eec99e8cb70fd2063c65787152bca08a442a8507149506061228181056a2d220c0c1810259091600380dd025a244c1928b8d29f22b8a096c00701ba04b43fd947b0522193c371412d800e0374b27812d01ba092c1228ca1196232dc0b185b71775091609680dd09aa058c12244d584962e321c1cdd90cc909161228b488497384406e412d800e0374b2780dd02c604b412542c180120412125c00706122e245b98b8716462b8c5c695610a6a19b45be92fb296625244a5894d020e209c4148853282a02d427a8b67098e176434e87630c4a188a096c00701ba1fa4096874c81bb001c06e81d92bce05aa0ebc0d30ae608820c0d36f000d05ce26a8cee81bb2d6459b800703023de40c080dd000e1e3c5c6879b0ea20bcca2f8b8716465a24538866d1132226c2788531128622040b987c716922dcc5be87190e3a075c4cf822b05e61e9c12582470b32224448d86d6830306040038525176e1bec31d864f243e2b8c06886d5068e27cc359418181ba487c571818101ba204cb4841818a8a1494a2f8b2305e62e1c49b889f105222640a28007061228540c0845121723cb4a1f8689008e279c3e08625171227045b94181910a2e245a482c116f9037606e921f000e193c1848ae3065a03444c6811d022e04ac101820501ce01043ce40dd96b20e0c06e8b8716461f0c1a18899128653d40c08bbb143232ba0c0c2f303022b8a1c1c0dd16b22e1c4518b2281bb2d6406e8525000e2b8c5c68a150c7a1a0c34487cf0b0d037600380dd07062e3231dc5250dd22eda311c6cb2b9d0d7e43d938e837702bc32c929e82ef5d440b5413f81a2039a003cb0d000e04fc3fb81bb060e4ba209fc1bb000e557c5ac81bb11d605ac31d8b8906be001c09f95b9164504fe17a8315067e22644a18b490e221f1c31186670376001c06894b7266e030421992a716ce0fe41ce86c3098e05dc09f947f093e5cc231dc16b000e1f943cb4623862a0bd419f889912864d4c5be435f800e1f945c642a78c9a1f9427d8a7b14360b4433b87db0b961aba12cc52504b108f606293e483d314f44b886fc837707a4b4a823d000e07a40b181bb054e2cdc15ac24517190a9e3ff8525275218ec18187bd008e0d7c33b82b50bda1ada122d6bd15c508f60dd8b4883d32c3459b8b5902d606ec00381e913be188c5a48b7d171a1c7c12241e9969207a4067823c84b319340af423d86621b6c115830f02962e244be823d1b521c4444c8b7d110a511caab41e984560be41878b891646468444c888526522df40f4885b171907a63f284fb1b2a07a43238732847b59245c641e98fca1f7a0ddc00704b206ec3ff83030a4a4ea43de85a50dd206dc1b241bb800e09645868b3705f20a9c0bf87ff0a4a4ea431d8a270c4a2c8c0e881e910e608f46de886d16ce175c0dd42a78ffe0c0c3698af684b3001c12c95b902d509665ac8b0d054e09640038a01166e25dcb4491a10fc525de44d8871000e2bdc0bf974d0c4a577c0e88b22854f25dc5c68e51000d096600382a704b225dc5ac498d81a2432a4bbc16b0f861e5e50c8976854f1fdc1534259800e2e343f284fb0f2e05ac6ca873904b205dc6c8496fa67a34e2003c007170d254e620948719b91c26069853d14591b7614e82312dbe182c2e589a084831b2c12086251c55025e2938850800f025c0b180068d0312fc4d2457f9fe23d747cc4097812e2c320f7c05706061e7c4b78231053a584c0e781e103dd025e04b8ae28af30d4cbb84097800e5a5404b85790afd16dea748853129a4cf49d28c928af32e2499e8b48812f001c04b8231053a15e42bf93b50bc107be0f7813f298915e600380970e1215fc340832304620a742bc85b71002558486186dc8b6f149c3cf853516462df41f981d10cda14f42db8a88921f041c6c44681800e025c2bf832304620a742bc890f171115e618185790d01243e14e823106465584989890f0a6a2c8c5b98b7d03a219b4318942129662a2462a8b668aff1c245c64097800e1c2404b8b370e9a2e349da83030a4a4e1c1a9977115ed025e003809705231fec3a64097812e001c3848b8d131a254a04bc0070e122e344a98b3705f21d3429a832302860c0c1a98097190e19b42bf94b30452041c148409785f214d40a1879f0c62015c04b82ef045215fc591495386421e6c191814312a6)))) (q (q (ReplayFast.packedGroup 6 0x202c41d854681271f5429381bb0f3e1314ae886250c82151c1918231053a178402b89fb01263c0c4f78b2516562c7498984411359151e58c933d165513c63ea8ad5098a1e84278851927e62c642a3848d1641151e4e488e71092239486485191dee0aec3d686cb0d9237da278d53b1651130622085d9214912de08884c50f2112ce9ee877c82e73f1c04bc09702e6058c58d41518a4e054224cc5772bd50946128801882e7058c0b98097165d10fe1f9944486bf0d7c00f417386b205ca208c37f09010d663508018848b1ac437e8244864f044c38a84908327064cb6a42cd896a56546874283896e18f20b9c09702c616142a482cd0b0a2d8418f8b5f0a3205cc5ae834505062d6a0b9c5190b0a2d841938b5b131e25344628173052a2d5a0b9cb610a5a05cc2a584c314522d4a0b9cb5b088205cc5a94327868a1612183c31f131e4d4c5c742cd8a4e0c1c0a280d10a8a12cc42842c99a1a04e412cc2cd152d02c61938a84812f02c404b8b168187199cb9940b1812e18cc35082590162025c2c2831101860ce43a88549102635e459f8b39160214b44c9425984b2025c128863284b3025c2c28311028a030c59f852d01a2151492e84b30cce0bc4ad640c381860b22058c097016218ca128c54701a2560a058c6a10b0a025c12c8b3b167e02c459a86a5165a5d4c128425986220964164c0d10a8a497459e8b3f166a199c28c8dc884b30c44061c54101a2366492e8b3d167e2cc4333851909864d62058c5270f3e150406883f323da25c41cf82590ad1025e04b80b1003210441ac80c305910d662088751067215241ac44118932104416440c981925772208c6c3093109162788d95287e19dc35482450dda46c21acc3070c9902c600c8097164e02c4590852b09720d642fb8b250f6a2ca40a784c11632239436290c90c722bfa1acc0b1164212e42958b2b0d4a2c6412883150b6e067c59440b1946e54b458c830f06b20cd47dd8fbf16522c9428c935d0baa2bfc36580b086b328dc2a08339028a2cac1ac8b250a92148c514903d099e114458e81390502130c22095d1102242a21acc52d16320c3c2db8b2923c2146417b819f113612d426190c914562c72128c32d01a2151444a91ed12c6263492e85d104a2045cb8e86910dfa188420f937906ee16421a7c299020203dc9404345828a03442a29553027f19e41f98aa5068e05741bf946c8163150406891ed073a19140584097812e0d62061c3070a8e0cd43d081452ba2331c89f813f0d3a19041fb8103148a1ccc061409780321ed404b413f8a4e1b5a04bc097027e0ce42a48751102a0d148bf82c8868b025c09f83390a921d4440a8d95230a173c2a38145068a2a943a54345812e04fc19c85490ea220546ca8547066a03448f6898d1b324a0a09fc5f7012f161409f8097087e04fc183834e827f161409f8345112a51221a2c585291a0c441a0889901a2151492e89430cce0d144da8b14827f1d4419c8549101e104421f80af0ca25e1c20f94d10d72172491f813e882310fca46864f06220d0444c88a101a2554c4a188c50cce26d45cc8b850a320a521acc35900320b2420886708daf1bfcae884510502445a058c0af01a202c470946718ce21a8636182c9866a1e8429182c90d411b0e0a288a88d63045c14c469d8a8e1e840a2913f07ee0fd42288dfd0e661bdc7e98d550206295a1acc69d06b11abe4c78b4b1c362dfa04bc3390a92025a34ec69d0672152404b80188d3b0c1c00c834f8a4e55940a280d10a8a0d3a259c527069e5592061c35d02f212cc22c80c286b30d6433882bf828a03442a2925d057e47b2341c4db14550d6600c80d10a8a49741ac8667068a2c4c58a891d161d0d1618891a11132250c4da8b99068a2e4a1acc0d10622554c333868316262c4458a851926b2130c25c8b0706b22c2a341c6670622468444c88a1128621dc46289b517322e5c28c8295170a28dca968b51068e22c42fa8afd055a064c0e3464f81a2366409c87be8c9b1bfc47595651025126659484991655191e28c8b3c8c7b1c3c6d0463b8d4a3392311c7292bf916de3fb85271b81053e295830f05ee14640a74587815e19446e38a608aff079481a9395272d1596a18931289eb1b443af89271252233c8648c7089e31cfc39c815d0489135661891dd0b4a1ac221dd3951eba1ac21ccc57f1f32175c1afd2cd2d6d0afe2e882b5a8922a94322429185f61e64b1941158456069ca0381152b3d096e17d879921921ec2125c37323020fd420f95b10fad091620f914d06fe26da114c229046b08d481f8824846b0ee41e283c71d2908ce75296cb07663a62114d6e51d450606026838482ab01cc093412d82623d0a003c08300fe0072000c007145e000206ec96115e634d2000c00702aa2e7c0aa816301ba23ac0c0800701ba0554096843b0de614941148001169208cc3c3847d08aa526411a41599e56056478c81351cad08d67918fcf026604dc7ad95091cdd08cea4c8fca8003001c06e8155025a1494377818108761bcc3a8814b047e07943d3810102062d2406194991f961dc412d8f8f1e0a3f5c7ec85650d7a245c42e883d0002000c05d42298a820e62096c0dd025a23aa0dec0ab288504b600380dd28a6037437f818104520adc40981550a8e4f540038fcb0a4a255c7f881bd07460374ae8812d046a) (q (ReplayFast.packedGroup 6 0x3b40b5832506a6027411880c503ae202c0af86ff0bc212d41668965069e114c94880da83af08c41a9832505fe075c4b28289188a064c2ba81ef819620ba0ebc231064a0bfc05496f913421f3c39c873f2b521bf4042801d177a24e20afc549047e03b4005816b013a03141188353064a0bfc4058bed2ba21bfc66385e10c4a4d9413689650512049492481cb04421c14481810713de199c04d815f296a075c2718b85162a12446e788d1057621c40f741d78a9a07c447282bb10e207bc58a415f97da2b840af84e309222b9c57588d3129223820afc54d11c6250c3e28aea818b08c41a9832505fe02a41989137148615b4342815f024502a60ef80c507ee02a404c4191819648ea04ec00b047e03b42a4816b05fe02742a781d681b708f406d86fd003a0e0408180810321075e4058749198e5b440eb45478a5e4fcc5a78b4b0a8e2d0a198c15b1016574437f862500ae19dc2f095d704ce0bbc08081df003a032c03e8331044119deae8862500ae0b8c91d80c5019603844f04641934e567204ec23f01da153c04e456d8d161cf44f2409d8a92056c11f80ed1016149c04e870901a6051c2b4850b8dfa021204ec56b0ada027225bd59704be56d2198cd990f15066e081819b2d8101d603e80748017006411f80ed0016148c0a28545154a18d4198850b0272136c6fe44478762426a198c5732e6509d6020930284975b4401041e38be617fc010415fabae2ef44fa415b8f421e7c405400b82c6002a08fc101003902fe17f899a8017006411f80ed29620064320800b047e03b45cf811f017e02b4054815b1c125ccc41980732446552c07b80ef2b65056e06781e2817f152440a83fd019e052c0a2820b02be3c5c7758e3d2152078c704815b00e65ccc31a80bf244613e441f883d074644344638447049642cc20f869b07a242c2125ce3d0502359484580b72161078e13a8e0882bf092c687411f847e03b45cf86410016152426f83730a4608fc07680cf0662047c704807317821bf408080f709023d6411195b0823f1904005854909be0dcc291823f01da033c1988119a3da140c8a0841901ca088c1f3859d0cb9002e11f80ed019e0cc40a285410016555c08f81190dfa12dc1ae815f03c5191690281ae82bf08fc076800b0dfa0ddc25b84a11412057a1bbc1d9060a1b620afc6fd06ee04e489f852302be040c1c083f52b62445a1bbc377000e107cac983e68c8300643cf823f01da149c31ac0d713a912de0ef8c8083c7114488e41738a460fcc47440ed81da12e40b98093012e078c25b86410c6a366a320c4b902220c7440384e31b9e1c1428c801903c605446178b4f0d4a2e6225bc173012e024c07681e3096e521400c81510972268433887052ca22baa25bc173012e024c07684b715b21a94575463b97921a945fe44b78de2078a21bc7a10a8610da0f1c4b905fe078c18e8111100e138c28c8dcf0e0a12dc118829d0c6a55c49b286ff0dda16045cc9561172912de25c81e3063a044440384e31b9e1c1428c8019090a152409486412ea2191425b863b1a8912de25b8c388c8b0bfc19487f31b563e2c2b887dd09be19dc281944523020574781945c8c83201c28c864111d61fa418e8dbb10a6253424286af16a212dc5cb4641969e12dc5ca41e38c8200640f19751181619c44d48aea8c8300640f197512a7e19c414a88e3128620b457541e38032152432286c903c6271432041e38d92191400c84850a92078c320c80b1075078e3cf95d10dfe18943208df71b12475c00981e300ae27ea364c645090a04a436486a515b11b263648bca8c8b1b5c28c82950db62394a9d90c90c66268400c873f0e721914a2446db890a04a43648ad88daf54ec57446c9822644a234ec67d086518d607d831d0a56044469240ed8d06025c0b9863501da54fc2788ae10d922014720869d00311b2600c80af0ca22e0c5c28b8126c627247b588e281db024c0b986830c6a025c2788ae12a7e193417f8b0b13022e0c5c280ed17020aac4028a5f02522d1c0878f7c81db131407646358126025c0b986830c6a2dfc3648ae1003202bc32686db170a458c26186d68db7193418e86f117020fcc2a184c5280607c49f980b5020e2d1c21a88ed0f9e20ea364ca2f003118d604b809302e61a0c57080190a5e1b245bf8b0b170618d4391809b0daf2f045b246c982a2149c5c08b7f141a2e1499e866d168e243ca5946c597322c543918b6e8d870d1c35840ed85fa03b2319c63315c91ac635a86b70bd205722fbc5f700151a0e176800a8cdf1e84246463583a2242431c422f89861a0c5b240ed83a21e6418e852f028615340f893df1b424d642f188e30e1a1c1c3378635111a2244076822e8d3b0b7416893428ce31464574464d8a322e0a31ecb8513262c2a319cad30c722ba22fbca2913b116de31782fd128910c6063843085db0b24176848c883714f43cf852708361f622b4c53d2755154eb4a8b288a8f146431c8441268913c6ba8877281272c5c04b809302e61f540a886f115aa13c425c8b210faa130c2a344f196521464297854d09e2238c155832304624c4c595454b865235b22a3ca291639024e04b817301262c9c3ea97512a7e2b542a38b2916560c8c118829d1b662722278cad51652296458c4093812e024c0b941bb8aa6529ca014093964e152456a84f10126) (ReplayFast.packedGroup 6 0x418a28bc517115e006228bc7d501da145c04b80930c8e2b5c403866f1669145e28b852b02c608943f78ae10a5e150ca5196091b722d1a295c1630a56145c3ea866f0ce72e0453c8ae08a57145c5c1866f0fa9145e0b1852b0a320a54a9f852b0a321a2c33987ef0972239486486390d5e2b5457f93f30a2e2c62357c8e52192238c44287ef2a7e201c31981750a2e2b4456c81131b991a2e592880715c919ce339852b8faa2ca40b184b90a562ba418e8807022236ec271884f0a8606444698173091e0e1c8f6468587e62a946bd8d068cef10fc04d93848ce7146441c85b089ef051429190b91c9211442678dff0ce604ba23dc4f70a024b4c4a8847a869f050c1a74659884a144a2fac9390d6a167435b456981c600c2276c0b5083507a6293879f2c3a0fcc0ed81e8896f034c54143318c6a05aa185c45527d9045618e811485770cc458a425d80321a840dac09705e60974061852b003206d4b4488a1118a36dc2209733112a199cad6843f16dd09761ac80c3012e14ac00c8b9302c65ccc5ad866714dd08460578659061243da0f8d30f08f1030e18580c303e212e429582110a32153447290c904ba002c25b8ef7100e0aec04987af0cfe189435a87f3165d12dea9f8bb88617030c0f884b90a560c2c108c25d0422030c0058b3c84bb030c12e800b167e030c0f8851900162ea456b430b8a32153447190c500165c8456b425d818607c4005801904ba5d4c59e425d8016094656b8b3f2ac22cea0f8c01903e2030e34280c305f6146411f84b9003214ac41c854d11c6239486290c90f5e189412e830b0fe61ad433f85b109da553433b856904a245f425b8ad28b632b9c4038b2686173f1c12ec16301860bec28c84b90a56153447290c90f5a1b2c3d786250d0a08fc00c830b0fd60974aa685f50ad216c2185c0c30a3212e4295854d11de20ac41c868516ba5a24188830b164d1a1606182fb0a3212e4295854d11ca43243d686cb0f5e1894473884911c6431441c8685054e1a2c402917b0d721ad4aa685f50d5e2bac5b78afd02225bda357c667097214ac2a688e312861a945d487c51ae22b643828ad5236206da345cae710022e5a153c68b04db12e4295854d11de20ac5d4964915b50946581939715dd030e061821104a22ba4701953f16bd094612880c284230a9c00c40c384da006406186af09e220145cc86a5169e058c52f8ae905a604448fb94b30e0a199cafd86b0818709b4295801905e6380c1088b9915d2030cad646afaea62d7a345cb611c062baa136c26d09e22e545cc95611b0909b61368b5f172a36a45cc426d80321a14517826d05f21a2c5b0949315d51a2e34595611c062d72345cadb1b522b9a342c345003109b61368b048cef1944aa685868c771e1c7d64211aea600620a9c15304224e8a2fbc5f50d711786292847d1a1611e22d2d68921b24eb22bbcb7b145e2e622bac0a712d50c9e25f832686bf06c41af421986220862130c2ff0db9094e1718252819709840ce4075819601d211ac4b5046915b62b7890c8ad3161c83645538aee27da0c8c52303210dde189837683371c040cd41db819a15a2076c23f01d9029e05381da8a8f26c47cf44b795ae4e5c56844b39d92408a24ec5a50e05124617c817f27150e063178d3286ef0c8418e8c7e869f08acab4940686632cfc0bf8afc859b030424e8fb485131404286867484db2c446d48b14849b4ffc44941f1a962025a0ebc553163506d61888315165506460a38455086d057e3128057050105466308aab18c505068c38c5e81b7117414040a98a322e5204ec7a10666526c18280af013a5d0c525409d815e02a41bb81910039002e2a4823f01da002c04e801902d60c140ec8325028202bcba1824c818b0bb4326409d813a08fc71680ec813b0064005854902d6036c11f80ed001602740a880c502be2b945c88b930a322ea45bf415f81b608fc076809d02a22e4c005809d018a036c5728321172214640af84c314522da20afd3f303e228f45a540db847e03b404e80db02a30c943bb40db818a036c0a8815f162a2c4c28c8ba91615057e0a880c502be2e6428c8639127e231414a8b8482bf054406d80c502be298c4d090c90e0a18e48fb81111705057e190823f01da0c940af85190c720bf477b89352b222d1a0afc15f0c9a1a945a7415f86423bdc5c1415181b6057c58a823f01da027415582ff02a2027406286f92b2e2c4c28c8b03138e2c1a0afc09d01b603140af852f0df2565c362415f813a08fc07682ab05fe057c0a8c23102a24ed40da415f813a031437c9597099e057c31c89991269057e0af96fb169e130c22084b282bf151c2618b6c81b7031400580db15a619c40af8ae881b7036c118809d05560bfc11f80ed0e6a25940a881b58df251f20a8c73504620aac17f96df099e452a06dc00b018a19c406d815102be2e945d086a51755057e31c893f118a0a5457041518c762faa06dc5f70139031600c809d02a2002c7e3409d813a006205fc4551fa9027604e800b047e03b42a4852302d602fc062861101b612d468796c508a209840da40db813a152406280db0233137c81340db847e03b4062813905850316005823f01da02742a4816b018a0c9417f8355096e04a414c88eb17821bf407083730a460e5c08c40c586560bfc14e8354813b15240ad800b047e))) (q (ReplayFast.packedGroup 6 0x30e06184b71669031605480c5165e058c05480c5165e035c3418b3481af02a41ac8b3f0d4a0944b1e8b2c818b02a4011801904222c04293879f06b22cfc18a95791132034c31a90c512862b5c4da8dbb0cce4b2c59a40a98152035c26184b9018a03b400c84b5029e0bb45b2414f85f6146400c88bb145624f443a82ed00322bd421f8bc10c4a026c05781eb16150316062801881db006425c841a81af035cb4a80190152031625c80c481af0064293879f0046152419840c5898a0bb45c040a981da14b406b80a90032008c0a7819f02c20c6c0b18ae90ce2031417d85e30a9a4d6431288e50cce06d486488590c65067e05480d701da053c296801903760c6c35282ed1706067c5ab41bb8a5a2d3c5a08315033d05860b18ad8829f053c35286830032149c011879f0c6a2b820a7c0190a4e1e7c011863515b103b606b835915d62ed40768359173202a45a880d715d600640a7830f0b4a2e1427b8b9681db035c00c85270f3e008c1ac822e81af02a400c80d701da058428c8b4f0d4a106a0b0d3f3175206ec5a340ed81ae02a488196950a5e0d640b0868301d905868e29561169904ee09d8b47143e2d5a09dd1c51c062d02076cb47155a29d206bc0a901ae0d645a88a591731035e0118019042214bc0a1835916a22c5411593f30efa0c6408782f909ce214c1678a39039e2d841928414815304ec07680d70152058c0b082a50a5a00640118ae90ce20bec2f1854d0c4a239486487ad0d9606d431980c3100a31a457041b5815e44220b0c163018b2b9c28b8ae88153008c06b80ed027614b400c80a902c20a9498a88e3018a15320b0c13b01da035c054814b00320bb435740a9804614b406180a9054a4c54471854d0aa214645c8844116da136c7f740a99752558405440d781da04ec01180d72206535c338816081af035c076813b0c9a06d45ab40d78032148c076813b0046075c06b83590ce20a9a0ebce031f922ea2076c1d701da088c0b181e90031088e076801903ae0c0c663975100465a54108813b276a41b411182ed16fd088e01193b504460062120c0472361088e06982ed2c262c2c5c0825515e903b60eb8163003204ec011821103ae5a54ba8824115ce2b94121844115ba5d44572969515ce08445698303198e149c3cf832b01a60fccb098289087e2f04111840b015a19940768ad104ab182c88042438e1e154447388272b8a176c3458ad08483008c4dc81112ac24ed4a598b11171e41b457d86970af215fa0f4c2ed15c1075e00c85270046035c7e341bb864206ec00c4161836a2b6a09dc01906b204ec5cc81e905f614641ac801901860a545c988e521921ebc31c862528922c5209dc3590032008c3cf824106b2075c5b09695172e0064ba88b930606331c0118211162a0be4242816315d604440b0855108822dbc06983f30486460407d80ad02765afc3328847058a03b444082bb048d0586473884911c64314242835903ae2d84b4a80192ea20c0c66392f302c202d407d824386b22e4c5cb80190a4e1e7c011832b0a920fccb09828904462dbc26f86090981088e2938373288a1204111804683af0d6401180190f3e075c120c2c31709075e1ac80230032149c70181d6845f18d457541d781ae2baa0dac2f312fd05de1a98fac81db0a8cb02409383b20cac55381b72ca5008e011816306b216140498023028a0b245908359036a2c6a04bcb6b2d2a2db2049c09306b216141a280228127008c0b180230a8a0d642c28093063e025c0a580d12e6622548f686670ba226d4348894d129e1e94462882b2c922d6c358843f09721f345a940938046058c1ac85850046051404982c91709024e1ac825d16c1008e0118ad5004603b4049801905da05dc0618ae082ef14645728ae10972458a076c02301da2b5c2a48fb70032008c1768ae9145e024c18f879b02ee13a45708adb15a613c4181969503a22b9c18386810482251a0bbc093004605dcb4a802315c2024c18f82830b6105de1368bce8127008c1ac8aea8047008c0bb80930a3208ba049c02302ee024c00c82ed1642380cab081d7164d08be00c82ed06423bdc590417780460d645954023848605dc07680230a322ea400c82ed166a0bec00c851917520c74339825516ae3f0c11791ee84ab006428c8ba9100a09545b284c31ae50956402843f08d218943ad402382ee090c0768519175200640118b39166a25e412c84411661008e28c8ba900320bec1768b7f0cda16dc01189f11615090e0bb8519100e00641ac81e985da2e120bbc01903d2030c20d80190a9205da0f4c1e90032090c12a841b85da2e0a12ac52f01da1e7c00c848d003228bc1f9835916fe2cd431e8b0b131e19b45ab82f9128e252cb4a887110522e043928b650cee4602121c0ed1f8a044442994b3129a19b41838b3917225a547018b5a83d300641ac8b990486030c0f48b8484870d645cc80ed167e14bc00c8243172e5a545b08e0304aa13b45c2424386b22e4c5cc80ed167e00641fe8577162a090c5c282c90836051c0b94243898a0c742978143100e3f1408896bf09ce138c426884f218a373c07f96791092234c41388e30e26090c09e848f274250742a844f189e22ba228bc5190a5a1c6a1acc3590a2d1ac65ab965b15b5145e7e385170a9e0062357c67317051a2e1518fec8a57076418091092e86) (q (ReplayFast.packedGroup 6 0x153c9b783310d2613b49cf9687128220ac6c584b68cef181c9fd467380021312338c6252ec50fc61f888ea8cdf2b7cb908b708ca32bc45768ad111462bf21f8c3f1056e1bfc306464d8a7237a2323cf8d1d6604c47a5463d9ee6383c74346398c6e0ebc75646378466111c1e283ad1d39111e1e483c7088d18d682e906b07923a3226dc2f709b508ce11996cb07960ed484946338572183618288c084d709ac11882b68bc70ec4a4f44bb934e483220ec4bb1c76307420e45e18a6a43ea2e1c11116ad16de43e810f17b516c64e78b8289e716ac4c144dba20a2ad225dce3b09760ef41d28e9c89773a541d89076891b11fca66915107d9081e1848643040d0906120802088872dd467a8bcd19f212ec678440796b62e3c5bf875105e3101c1788001088637e426d42f1880e0bc45a58b8f12b22b92178c407171e2b941899721218a214c44c894d26a62e4c1788ab517210bc6197870b05e2524a203c16504d90cce18a9772857b226422884cb22cd0a862908d1084af40d4b57902e81b3059418d400f801e2b4c0b28332804b134412e400f8666003c0b48b04801f009458880d9162a095c580933d1606003c58788a315fe0cac1a18899218a250cae98f91020e1c1432b400f9622036458a956116160ccc265800e81b32c4419982bd16160a8458787f101b10af618983332e42524c42782bd05e25234444932914062c0a150c3330f420a843f38b13156a226c8649189091a2c22012c333080e2c2c0128b150fda0a82012c02504ae2c02203c5b11c062c540128b008543275c19942578a6a0bcc18983331c065a2451c8b0b1132041c4a18256804b101c587853506664dfca468a71004a2bfc581832b054208c49898cb881b303640074407801e0ccc40180d8801f16dc58283330a3a101c58889dd16160444b90884f111213cc9bf800f152a2c0438290ef160513cea469492880f16dc58283130666101ca469493067e2c2c44c853708a2459c4df8b14880f16dc58283330ffa23ac5808d5113ae2c546d48b0a81b30ccc2db8b05062612d44eb84d909ae2c2c5888b070a660444b90884d109e214c461884911a6253409e9353162a03640c891f30cfa2c0c58487050d6a235424a862509e6138c1d583b1080d16de0b483328b630ccc29d87ed27262c0c18c9721218a226455a8b1326fe5a2458045a58ffa351a2cbc2c504da4e44167440b867205fc20545858a3e3d622c1ce631eea04dc78d438180ee25b41d883bd20f505060a085830c620e022c1c5c31a5915ee584862f16f115e64918ba30c5e2f82173c63717b9098e587886516e90016173800504c506460c881731de115de00088148aa313141998283058e0cc22a6c5a10b4e1ae215dc58303965adc15d4335866a27e22a4c4c505f209b49cf89548a5f4a14073452d8c164664a97452785a6544a226c0af0ca2107a06ec3bd0899002e00580dc8003002c00045238016165a226c00b089914660058c648a2f002c5f244f780161d32278c00b2d4113b60058c5a89cf002cb1744458016111226dc00b1a7513260058d26898b002c5c544c380162a3a225c00b0895130600584c88973002c63b44b780162d22247c00b199511a60058b7c8893002c571444380162fba220c00b1895106e0058ca88817002c6594359801632d219cc00b18cd0cce0058b0c8663002c5ac431f80162e3218dc00b16cd0c1e005898885f3002c5b942cf80162cda162c00b17110b0e0058af68577002c61042a78016112214ac00b08850a0e0058b2284db002c5c3413b801634e2034c00b00d22d040b48b4880d304ec5a8826d00d104ee005813b169e11445a484cb050609b456c428380162d2429b8a4084db002c0b28b4884af225c7c8413b80162d240b4816502762d04034cad904ae01a458c425d8a6a289209dc00b16a22d240b4816515b2097409d8b47165a55849bf8b4c84bb002c5a4853702ca05a45a08c7b16a209b4111825c84db002c5a4816502d22d0463d8b5109a609760058b4d1692059456c9561168e05a45a0879f04ba2c6406984cb058611444cc8a0b11325a24a008b2d05e21bfc2f0425d80162d24ab08b4711462d2c12cc7fd13ad01a60a5833902d601a458191a111324314b908b4712d209645a7406982960ce40b58259169e0c249aa87e700d22d2c6bc8625168a1e3c6a88b4d0686226444f90c510525c84a108b4709a22d0a12cc2f70a76524ca008b471136132c28e90c90cde15845a287f123122d2a12bd36f02960ce40b583330a760c4c58195791132226c86290c92e422d1c2bd825912662d3c9c18257168909665a6895f16962c0c19c8b2d0566436c5a787e71ff5095657597211709024e312864b00ae024a128c6b90cf2183a121c01307f6393211ac73d299d08be04c80068453167491342238a421fe42b042118f461e9401041eb8fda363200cc521003107a6199930883af0b4496841bb80da0e820dac42325f9067e2d181c10c19058641188cc829f08ec00e40eda6f6497206bd4cb0d3d031618990da8187030c830906681871b2c47b906120d102a61148235015220941de908681530f24b7a40238a72144a00cc7f90e41002e00580a9004603140618018818b02a459c80d7165e03140b18ad6818b02a4062864706b22cfc00c8ba905da2cd206bc0a9018a2cf41ac8a65167d) (ReplayFast.packedGroup 6 0xda12cc49509d6124a0f4c5310e1e12fc997416786960d44177414587920ec4827412188ba5d9206cc7f91bd1027627c9768812f1e9c33987f70a4238e201bc09d006e036404b8b5281b3036456e809d16da0c6c01b8b6b26fe2cc4179949313762d9201bc31b095604845b280372ac22dba090c31b02d200dc5b7812115ba0c6c5a9834312222262090c31b013a2db40a281210a421e7c26584510dfe5744686931c824300dc5b7831b02ce2d4c18a8b312d1222644a1825916d207a45a194d702422c7433688970f8d096618d809d04b22db20f4c03716de0c6c0b38b53062a5a2444c888505e61c44b1890ef2a7a2c7201bc31b095602745b6831b006e2d4c3f3875106260f3459882f32d12380c44c8b65110a45fc5a182b30456043c55c8dfb0e0a51940f48b1c879b02745b683cd06350af62998111097e13d204ec31b013a05a45a9409d89460c6c0b28add0a6e02745b787a721c20af4a00409d863602745a184a322fe05943f88add16d22ad444d90c92312111a251c31b16ca37e4255409d89460c6c04e8b690fe2036456e8df913ae2d92251c31b16de128c255c16515b9128e3d390e1218d02763d390e101b22b7404e90c716dd027606c8add013a2264862940716ca128c223c2ed16c502762518b6301b22b747219147088e2cc404e8b1c89470c3c485444793fa2c1a220c3150a9110eebca8384882b1084277440b8a6a28ea1f9d53f04d90d7e1a99486869b0b3c25b84491b3a0b1219cd35103ad0baea9f831e85c71fbc27b42bb8bee1b0a142c7fd187d08ce37f96c083df12dc0d3828283bf0c640a1888d039e581a0dcc1c30c2106de1198637088e18e474d41a18b6e21f4664400582d2001209dc56f13d5024e2ed875c800b38b4a9981df058600140d08093054a5dd41af40938126001400081b68127077c33981a1000a1cbc09d80931a9606e409d80931a96068439781df0ce60004002867f09aa10ec161800f059e0b140bf8fae81270c9409d81a10e7e1ce43d08285012619fc1a68fb90be9024e00081a101261cbc0ef8673000a06e61618597001d04ee0d087d10f9e1fcc3a0872f03be19cc002832506a20d4c09d861306a600040dc93951fe641b427641b985860d4c0dc85690a3254e4205413b800230c4a8d859d2c023fcc09d8e1503c307bc220413b867218bc09d41df83c21a8c0ef41e185460c9415d835483bf0a8c00081a1000a0c940b1809307e60b8c8ec81df10161cd43b2876d0ede269c0e38665235211fa0efc2a3064a06841f982e323b2077c0f083510002024c0b180052c6a0bac11080e30396071425885f90e76269c0d242eb8b9e0bac0e38e0b034a048c93143f38002365c10f80e303960bae3b686ab10150aee16a8a5481270684192830103b2304430980e10b9e4424837852b0126489a0d0c16900020684262423da0521a5c815421d8a4200020dbc80b09ed06860b48e2d03420a9410e800505460b0c195859702c6003c22481b729f20c7a0dbc1d906020cac0db88f3154e15c46cb84ab01c241ba10ec353034107be1ac862f1671008e28f83f3004506de195935683430cac9568414800b268400281690002058c41d829d04620bfc4f1832b2a4e03bc0f7823d0f9e06dc77991d72492269c93c826500e6087431081a110161dbc3b681850b5e0aea0d0c7cf100a1aac3a281cb0ade06820dbc7cf0656549c00082310e6a1cec25384a3101606dc35582eb01c600fc10e81df02450bae15d85af237508f6118829d02c6001411e81ef8b9e1d0cad491d6800b058c14e82ff13c60cac4d080050b9e088407185cb0c81001617f823113420a7413386bf2ae20014195893905d607bc10e464184621d0ca9381cb0c8108f6118829d2b520bfc3278231053a56a40b1832b047a475c329c10302450aee1f482ba8c9f08c4195800523f6099cab889bd0dda24e22f4ced31d6e04d472945d58a8227422a7c5c1252d15064f4804d219913be28e925089cf0e044b68e97074a3a821cec5ed22b50df68268f71026a3a121adc35b0b7e17047ee435ba0a2171c7f0427ba086412c1d58e8682bb1924816815c82f300042628179019e09b40d6c34505f105e60d682cf07fa058c19880d106ba249449084e70a360bdc2a0831f096e08ac2ea968906b6152436586d11132189400782c52246029c2678ce7050613bc13d81792bdd0d76067826c835b06b4067892104d906b6067826d01a2153c05381630002448c0d6818b293a203c141821b06fa45646e281bd06b90df60c5946106fa0394857835c835b03442a7892502c6193ca9686530bd20e7439881ac8ca7029c18280d10daa084c0cb8201037a0b741ae464f8002203c508454f819e09b42a78e2d0505153e0b1820b0002193c2a882f88a930bd4510833e8a8b1b2c28d85d4857f194c4d142b5856a410c82283c5208d0ad615a90550776417a15ac3bf0772415a067c16306620ad400782bf0ce6033c188935d0ce61a849cf42bf819e19cc17b82bf09c229c418f42bf8ce625d4067c0cf05050ad615f80010d2619e4067828306221522076c29f0d8d033e339867901da0ad406782f9231225044158d8b158a12da15ad4770d1a15140a282b481db003c33c854f019e19cc18f831512e64d7444c84e1273e250c2a280ec8cf3058c198454f8ce6058c00086931bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44027820302ca14e410e80750086036415c80f10ac21ecc0c18541006e269c2638eca81e3157c23687bc81b3001c055800126aa05a40348751009e0fc203ac001000e02ac9aa816900d21d440278051010603c2027c165014e0654020804b0332013c15c8075028a00dc30880a880eb0024006855f1a2a3a341f389a709420e0401b4069800e000429c816926aa01a40ca80410096013c06c82b9030600dc30881b30c6901a60038001015605a49aa82030caa01a407980e703f60ae403a804d017b02f426b814587da533430540bd806e184405e40758002060c01b8611028a10ac03a96b7188507ee08183f083070dec26b848c81e701a40008007015605a49aa8083007e010c078c0370c2202f41f882b8817b0ad42af905d20920eec8354069800214e406c401f887a00da003c0010a724d54003801f017a039c034808701e2088c079856b072a14b41f140f3800214e40788d51043a158400f80bd01ce01a404380a7000e4d5418481830f821954079847880eb3fc403a8fec83075d0c184879f0f66080c0eb82530b5a4b843758a8681e301a426b800080d3007c05e80e7000214e49aa821d0612060c8a480690ac21ef4078940903eb49bc06140f39f6a03cc036845b0039060e0008539030608742b08037003e02f40738007014e07d423c87b30406207415a41f588aa28d47da4183806e28bc0008165000e05a49aa821d0612157c88787bd0c8619543658183099623ac33d86e903ea1dec3448407091610f45bb844316e22ccc6d48b7a83eb000405e855f145e05a49aa8221080e07d410d85d9163e10f485541f58442086c59341838002157c32640f3859a15cc06040bd800214e406c80e30aea007cba18007043a1e7c05e831b08aa4a1205ec183000e03cc2e680e307ca00dc0008539043a158405e842f0a1215d400f8a7308f21ecc10192f904f5060e07985cd0002038c003855f1b1a053e273803681e7007c8a4800101c615d4ba1800726aa0874184879f1d9a182422d92851af902f60718575003e5d0c00380010a720874184879f0856109418d85132292172422d8ecc81372f440888cfa803f038400f406980021fe49aa821d1096060a00fc09b00020874184801f221e001c05380e50abe01a40a7839714e6007204dc001043a0c2400f910f1306001c29c80a70f3e03840728069017a053c1cb88f3003a03cc662851280d300043fc9355043a00dc0fa884b0365007e072806900021fe400f8655000e029c9aa81fb029e0e5c00e80f3013507ee07081f5806e060c0d94069803e000429c821d061201a200fc643000e0004184801f01ca03846c6867b03b207ce2e489f283b310b401b401f8f3e087400093550a72001c32a87e70f66007a0d9c55f0151060e96189f30c11053e0729256803f189402b8481029e14242ba801e829f115424040f1a0e25022061c5c9086502f61ca952f0b920c6a04dc0010a72189402b879f043a144c3d9855f2edd01a6a158560803f19d4166401193d21ecc4eb4007800205a451793550612106c4c8816509ae3544003840716b62b945c9831504b9001e20e862500ae1e7c0008539145e195410e93550612106c26b8d511b1a1ecc00880e101e211d41f7846503ea07ec04d800702ca264432183a306ce07943d3801f020e04bc077823f0256014c03981b7086614b40f1866722b206c40e286bb0aa651741058ac50e0a3be41868485017a053c1c588b71196030c0348444818739cc0618f9e80d301a413f8887111622244618853129210243e384e122fa2baa0a7cf931ce2291c7f340bd86de02f441f88432272246443481ab0ac6060a05ec36f029e06ac2b181b3017a20c489c89190307060c36f8fc083673a7c7358e55247a21720a7c36f10c621a448c920f017a3a7c73585990dbd02f61b7807b041e000c05e8efa81e311f4b8b82890599007e1848001145e106c20e86550a720044070800709ae2644312805702d2029c9aa879f08ea007c29681b7072e108437082b92ac618f203ac6991fe9007e1848001145e106c20e8a97002207ec07080071b1a1ecc26b8d511322190c0e480a707a2078c2199159158a01d43a4814e8023001c20e8309000228bc20d86551b1a1ecc26b8d510a7205944c8862500ae190c1d18169014e4d5410e879f1bce039c2ba84550a2611f494284250202004407881b7152e007c0f98e07037e0cdc0d8835b06fa09bc8ba8e6f234a00a42f4401f836e0e8c0f2801f03c646fc3a4826f036206cc73c900b026a3d8a0d9d1751cde030c75c8f9f25ce3e5a061c74f005a490a00fc1b70746182c15c85b31cbe0df431e838d116e232c22581b30ca1001e20e8309000228bc20d8d8d0f66135c4c88169014e0874043800707a6038c1ef80e508aa10cc23e8101057257dc0ff81d924aa007c0618afa883b0c240008a2f083608744c186ff09ae118c20e808701ca381c101441d800214e41848a2f0836260c223846309ae1bfc10e81b7083a033441780e108e6080c2f98e06888f1ba42d58395004211cc1cb9424883b06dc21991770b9211ca20dd0e309e60e121f5c009001a256a1f3c95b000e21e21e6c6672b310d46164841a828b270c2f18145209509ee13d93d11d060ec4820407980f200da0dbc3eb036e00da140c28121c50d2e0b280cf2b7209b218dc3e7083a) (q (ReplayFast.packedGroup 6 0x1d44945424d9f3a09342e38f8e849b3e740728f9b1f3e3aec200803501ba093413b43899172236c1e0427785c20e2406e40a5814a3e6c1708f9f01ba005c7d08035080209dc1e0438b80c2060c1c542e1890a15a213bc8d906d500e600b8fa1090e122401c8faa81bb005c7d080dd1f3a0e9c7cf40dd9f3e005c7d08c071b5a08941b38f9b1a923e8a05bc017097e3e8202ad1a7078900e61458f4e8057474447d401780563e6c00b80b71f3a0f5c734802f00723e8c2c7805504ee23f202ac05501ba02dc7ce80391f4600ac7cd858f1f3e005c21592031f4e16d41e4405581ba00ac7cd8017016e3e741eb8e69005e00e47d1858f1f3e3bd47de805484ef4434a0f40dd802e02dc7ce83d7007239fa05bc02b1f363e7c01c838706360374018844300723e8c05b88a7231e16e400b81779f1e019c1c640dd899a005a015cf990c76005c1ee8e69079e3e747cf803908de11b478f8fa9005604c47a7827702ee037213bce691f4616e40d8941c81bb005c01c8fa324be3eac3a98e7f0a45005e01c8fa3002e39a41b78f9e802f00e47d18c071b5a3e7c1db83a91f363e74236804324a601b47d480891f1e3eac3a986bd0362005c1d080310ad610a45508384802f00e47d185bb090a12847a7801704ee120a01cc0dd1cd200e42658568807310b406e8e6907c200e47ce82e11f360e047cf42e181ba39a41f084df180e36b437340dd81ba3e7a126c8b5042b44341b54183a34e0f1a06ec0dd0abe3eb206ec0dd1f5a1e0c7d68001102a0d4c7cc40dd80723e741d583db1f361a4c1d5805b01ba0f147d288c70d4e463c7d385bf071900e67cf92011e9e0f54217803907aa49bc26982e124de00e46038dad0306156c76b41839b5a00e4603806d07aa08540c185591f59085601c926f1f66134c2af91608073173490083d5180e36b421e80391dea09349378d4900da125c2228431254e08545024445849a10b41ea82e183723e62126cf9f24023d3c1ea842e80733e7c9008f4f07aa10bc1ea89971b5a301c6868c071b5a35247cd843d1f560f542158fa70b7a01c47cf842d0b9a0b84905860f24f63ea42c4859d1e3e1af47d280390c2a0ffc261824c85c3301c6d68d491f3610f47d58f9f24023d3c0e182e1052e123c200844381be3aea10acfa71f563d3c05a92cb0886070c17082971f1e088410a84b8888702d47cf8e6907723e6c67692e4887b10b41ea849f09bd10c63558fac885f39a41dc81311f3611bc78f442d8f063eb220ec287049d106e455936f02d91026027804d01510c367458e8706ce0edc744846f1d05096625f8258831f0eec09e40b1900a02c4a4e8e4105560b6ca5484090c7e0c34300818e861b0aac4028e4106020b74058949d081218fc0b482db29520c340719165011201b420d818f8f2a1e4c0c786b688371a9c219430da6864094a4e830c881305a4402933503ae45ec2c580e5061b0b0c7f680791fd2099e1128e88816312d440283011c8205a418682db055602c437c84cf04ce03ec22496bb08d10fde268828487e30bf400743ef803e0d7485243ed8b424b0a0c7c6bf031d0a56465829487cf010c21d43e38a7210c21e5c54709660e9c60f43a3860a081219cc2dd05a20ce203dc3a300f50f261d185e4878f0e8c22243c58746112a1b5c3a306d50f061d184c0871f0e8c1c7438d87460e321c4c3a307110e2e1d1838a852b0e8c14a4037878200da1e1c5dd006d0efe1e18036877b0efc01b43bb898e00da1dcc3bd006d0ede1dd8036876b0f1c01b43b3897a00da1d8c3b7006d0ebe1da8036875b0ecc01b43ab876200da1d4c3af006d0e9e1d68036874b0eac01b4399875200da1cac3a7006d0e061d2803686fb0f2c01b436f879200da1b3c3c5006d0d862ef803686bb176401b434f86320d3a1adc5430d09035610780d4866f54fc171415d8a7a057206ec02f01b90c2610885e680eb149403a405f80be153a114c6a704510bc62be856c85430a8400042e782ca033a11ac53f04690b7e10e9712859b4dfc00042c1809a0e142328e3e856b050c2b24289847e15fa13fc1b1073109ee1088a8684a70844343423d88d2059457041818b420602119c0150581083e107897b05be0d84269872d0f4228c42774225877200da107c179041d088e0718a3e841f08940b542078b9630320ffc57905cd07eea3182b28237046c14c41e382ca0d720d9ca9f0e761b049ed83f7024506667bb905f026a3a2a0cac695047a1a5434c869b2061063618d842b0d6d060e2e681b5074105162e485210abe37742aa84d70c121a9c3dc8a1b08be4fb2040c08100fa0072081c77f037103ce00d810481e332441788c7c81b3003400a8088817b04ac8af40a98b0636d409981351cb101d6374943480a35bcc0288133026e399a034c165000101467a08f1d026a3972027c0a907da00da003c0070156013c0c68207040602040008539043a0c2403a8051017a1ef4034855f08f20fb422981e2817b087400087b308e2158203ac0070156013c0c68203000214e410e837b00d21ecc236856080d3001c027818d061202ac0ff8069000205a44c88081040619549aa81c505660b7429381650a82269c0e48c27053501a60818232809f000400380ab02d24d540348751009e080c32a8075009a00fc08182b9017901d60008309000e02ac9aa816900d2) (ReplayFast.packedGroup 6 0x112418e84c5011e09b40b39485058a1b440cb93a1124e43146dd81b4832f0b14057974306b60eea0b3c163098a023c1368449063e4e944a68853100206d2076c163098a023c136844901da0b3c17d8167063e19b4a5985e1022206d417c4167898a03b416782fb06460a8c0d5800f06021b4c0b1808f04da112427887ef058a1b440b38197126a590c8c589f105f1065e18e84c50f3243144468dbb032d059e07681ab001e0c0436987ef059e0b1426286d10f420bec0b18449063a023c13681cf059606f402b87ab02ce24d449d8237218a220c6dd824908d205f489b82ed014e08041148081039906f6312862d040a02bc17c4193adce42fa076c1ab001e0c04369832302c61124262808f054608c497680ed04da0c7c405866d29661d9452940ed86020a8c19187ef0a8603b43e789a081db0b1411892ed01da44dc3f0898508d211c439f84bf1bae064c13d41ab8546058c224831d098a023c136879909e20c8c17e81d102a60b3c17f8231012e4314989888d1b760c7c0cbc4690e8258e20a9c1d104da131431781e508920c74278823f05223fcc4a38ac9274a0c7c19b82c5093a385204bc62f10de24d455e95750f55023e04b82c5011e06ac007408f811e54fc0cb408f88920014141831d0f32025c1628323011e0a8c3f9831f2ac214d42348215020e06f416782fb05da4e7c4528935218a250c0a982b4837b0c0404787f3063e025c162956108d20a8c11888ed0e861cec0c986d4832f112418f8097058a00141418323049a20ec118829d2ac24c4c2348935032e06f49cf89872891065e14e823106021b2c54f8df704ca575c08081970aea0d220dec0a70f5218940de81231b1109361618535063a0b3c2c386d1273e1a044528469126a24ec8628943104e3e449d187050cce4f2c28788f310ce0d841dd8762812f0c8c4028e41059e2a6c0078097098a0a94a9f831f02c60014278844905060c840e8825f05860934aa684690c4a093c400939f04b6213212fc17f04fd093e32486230d85093652f82d306461cd41494215858a023c3f9831f2ac211a429a94b32ba6199c4268853279643244a688f30f921c140538001042a03b432988ec842b131416282cf114a0b249cf4209858a12dc99e82ea835706ac17c816308920bacab081b585da11a20d5c0050506074400084c505fa058c224831d06461e64a9f831f270624d48648a63056a0b3c1518f5f02fe0b0a0bbc0cf029712dc0878448826b051cb3240dd8a7202bc1b69743154102de1689264814b05fc00b408f86021b4a046c1b5132d01ee2a6971a80bf54847a94059a106425c1d28ea880ab23d41504039838e1d84101402f805e0ed41128e76805f39ec01b8ffe8057001c873402982de170402f861510c621ac36692c6802f005c7d080a51cd20374001c0030ea2029473480171f4204dc78f8f9900523e740158fab0eaa491c7d68fa9117a0d4c12f886b1f1e285c15c826f036248c2015c029014a39a400b8fa1026e3c7c001802b1f460f141f4402b805600a47ce8003016e005c7d080a51cd204d47a78f991f1e171c1c788bd10d60a2c09b8f1f0ea23eb41a982b71f3e06c430281ab041648747d392e700be3aec0468ef48053005c7d080a51cd204d47a781371e3e03bc7cc80291f56129c145954a805302947348dad180e005c7d0802b026e3c7c09a8f4f1f3201cc02a8ebb0052000c3a887570eaa3e8c7d68fa907a20d4c12f8f9b1f3e0ae420081b106d646ac03d402b814a39a402c8f8e8007029473480031e9e005c09a8fa08007029473480171f4204dc78f8f99011e0294734802f1f3a000c7cd802b1f46005c7d08485090e3eac2e5877504123ea491a88ad123600e43a586bb24fa08fc1c1408f805e3e747c785c7014a39a402d80171f42000c7cd824d006d00be00b8fa1014a39a40018f9b180e36b40398f9f026e3c7c7cc80551d761004017405581de011466a801d011e093c20e91e8805f029473480171f42000c7cd80371f3e00bc1e382151191000e0528e69002e3e8406e802b1f460f447ce80551f1e171c0bb80a51cd2005c7d08f9904ee3eac14581371e3e03bc02d88b7117222f442088db106a0f0403d8485000604a493c814b01763bd213bc0171f42029414a8e6880ab00ac7d185a1014a39a400b8fa1036209dc1e88f9d1f323e3c2e3805524d23eac14ad247090e0e2202ac0a51cd2016c7cf869300aa0e3213bc0a51cd2005c7d080dd876a3e7a015c02b0bae029400b804e8057029473480171f4200ac23b81371e3d00ae7d4858d00563e7403980a51cd2005c7d0837d0bae3e3c73f80590b7653f447d890111e2236c949813704de3c7c8a18485078100ae0528e69002e3e841be85d700b616e473f802b29f9029600b8fa101ba0b8405283df07a63e8c7ce85b9052a09dc7cc80dd014a0f7c7d180171f421d643ab8fa91f5611dc1458f1f02663d3a13bc0dd014a0f4c7ce83df1f4616e417080171f4209dc45c88db078203747cc87511f5a0d4c04382b6878b1d6423b8fa8852b3e3c033824d87120e3a052cf9f01ba005c7d08f9b014a09341ec8fa31f5a163c3ac87571f323ea47d5876b1e9e3e3c2dd81331e3e097c3138fa507fe1a6c1e281b107920a5447f43c5802e3e8405280dd049a0f647d187591f523eb43ab8fab1f321dac7a781331e3e))) (q (ReplayFast.packedGroup 6 0x7c1ae83ef0abe42aa07fc4dd07c903f63fc8da281db03b41c083ab1d2d03b675083b920f5035e09d8ca681ab18c40a8403b9f3e5d0401d8e9081a3098c00786310af5033e1e7846f08760e82064c2f5001d03162af90a68163029c84590a907723ac2053c0a7210a0ed474b40a7844a00dc75540a18a3a00ca04bc4031db5024e197951a811f3c2c78482251e1900e60179001202a0ee473e4033800a0cc400084c505ee00cc25b94e300722264067817901a2250c467826d08d2386c089831f29ca0cd434e82c50e0a0e1c12c4033800a05ac019800f014e0004262800506620d2c19680d103c60a0c4c68311023a045c2c8812b04ea2984101939f0c4a3562019c005066200cc18f83150002079401c834b050615448d082f91132250c0bc9733079a11a2019c001098a00cc25b80050662023c14180d5069611a46fc8448811f00140b5808f059e00042628033096e001419880cf019209b4163824505f1023e049808f04da00cc25b800506620bd404b828304fa11a41a594930891025e049808f04da00141988001098a0b1c0c882f88127001400084c506620c7c047826d08820be41a28038811f023c16280050662000406784c5018a1122047c00506621a4c01984b70002033c26284490c5e023c39a820f10220cec1418c2d05120b0a047c0050662380c23440338ce600cc01cc00502d500ce002833106960a0c019826d058e06b2019c62f000a0cc43d38799061e0bd418395791ab2226444d84e109d2146c9cf887710e243243d58039011e0a0c0f681d1157a085c019888d04321664045822d0cd219ac40c88370141023e0028331061e55e444c894301260014198830f2af22264862869305ea023c94d8469280e570c224408f800a0cc418f8967036900e61838005066200e4141862f061e55e444c89431ab2138404780938cce1f2c347831e811f0c1c002833100720d9414140398c5e0c3cabc889f10525a3c17a889b21921eac4388d5909d2139444c879903da0cec0e88abd034e00cc4468599045a061c42b88190cd22372002c005096e00042628039001e0fc404782830696112404982cf012e0b1499e831f2a7e043c99e831f01ae24d4136862f00ae02c206bc319218a053405a93c481634cf418f87a106324e0c3d587af05f21b2c28a84e109c645f442788d3064e11a411a853f08a20bc4acb913f07760fd4254802101f6104204bc08f05060d2c2248005096e024c167810f064a0004262803907e2003c72087ef063e5644a8794b3126a11a4333938301a64b2c17c4093811e0a0c1a58449012e580c18f85350125025e00284b7045608fc0478283069611241928001098a00e41f8800f0f320b141a684692c4a0c7c482826d03be24d45634093800a12dc115808f05060d2c224831909e20c9400084c500720fc40078799060e043c53a917d03be2134427885310fe207c444894d039e07540e982790b8a087c049866705864e8c157831f0fde083c0948f7c812708ac0bf84910352091c36780ff01fa208a047c005096e023c167822b0072003c0e88317000213141f8879901260b140b184f1089259e49918947126a4d8456383f3063d024e04782cf0002131401c83f1001e1e6400284b70126058c22440938456074418b8143069e59e4234884d041e53a418f408f800a058c224808f058a024c72088050fde09b418f81771355024e194831f05b6023c16282ab02c6112417f8039001e074400084c507e2001425b950f04e611a449a80972a5a4e0c13682f9100a057415d408f82c6112401c800f03a2000426283f1000a12dc0478329063e543c1398469126a4e0c17682f8811f1d440b1844905fe00e40078001098a001425b808f06aa052c104826d02b618bca4380571fe644a416186611582197409481db0c3a44b2047c20b000a12dc15480928073058c00284b7011e0b14224933d063e00e49b78282807300140a58449096e023c1628001098a1e6401c82cf04560bec368946510fe24d49c588a50f5605f4338939e807302c415480388163082c00284b701270b0c0f7835f1fb500e60478449000a082416284b7267a0c7c1949487058600e4049884e807312dc16294870586062c224933d063e45f4294936701ca021c01c4093858a052c424936700ee021c0c7408f860200140b184490296023c0588a6d055609b414189ab0a960c7a047c00502c6052c22484f1000213143cc84b7059e08ac17d808f05060c5c049831f01ae53a4161884d109e214c157881f1112253413c93a5041a09b478386031a81035e25b8449029653a49ad8dcc8127023c14182cf000a12dc0ba820f02c60b0c23481150891023e047831f295e0b8a047c34b08920c94a7c40058002023c0028282811f058c262808f04da112419180ed0126003c1f880d7059e0bfc41d8231053a065c04b87ef26260c7a06bc093001e03b41618163098a023c11f8153054a165a049c163098a023c13680ed05861124191816705f218b402b81ab059e0becb2185e1127624f418f8827105252142a182c50da2176c06b809283570c040b184c5011e09b40768449064606aa0b3c30102c61314047826d01da112419180af2e86059c16781ab84620a74a5581970e2e52a418f81850cda294ca594197853a0b0c0b184c5011e09b416282612a71059e07682c302c6) (q (ReplayFast.packedGroup 6 0x9b61f58032813b0274019426b8a8200ca132c43b0065098e142803284c31754019425fa35a00ca12dc4ef0065008e011803284b337a40194025804a00ca127c9bb006509361b6803283d707ac0194019803200ca124c8790065091e4f68032848b281c019423786ae00ca11ac907006508b649880328457272c019421f9e6600ca10cca5d0065085e4c58032842b275c019420d9b1a00ca105cd87006508265eb8032840b2a8c01941f1985200ca0f7d273006507b64f4803283cf354401941e3a19a00ca0f0d76b0065077e967803283b7376c01941d5a57a00ca0e9d1e5006507469aa8032839f14dc01941cd89ae00ca0e5c4d1006506f629c8032836b1ff401941ad8fe200ca0d5c53b006506a64018032834f2024019419d8ff200ca0cbc7ed0065063e2b080328317157401941878aae00ca0c2c51f0065060e1129040805700ac3c0417f8aaa00ca06fc0330a3e448406f893082f300cc29c806d02f62a820bbc0330a3a381a0b2c165006505d615682a9101905b6496814e82d7157c0194169899600ca0b3d76d0065058e26c803282b72a4401941538066157c0db414b9b0200ca096c6110002182208cc54d2dad012e0e281cb00964eca06ac1830719031629087fd0ac102ae6538296814b0ed41d382251d1d028e05180a51c4e0df46b140a5876a0d9c6b540a38296359a04bcf4d03e211fa046c1dd030a4ab2033c067044a0ef480b40679ffe0d9c80140598a3a135c237845d08da51a201dc19d0149002e20a922280030004005809720b90006000855f0076000600585f900b2025c2d0859d0b3e00048a48abb0156039423f86650c79000682c80011f2a13b202cc5f90bfa15dc04b800b0b3e416c046806700b21fa42d180971f3e17e4136800b0b3a167c2ff85fd014609a479881e106b20c04100862d09be0ba41a840a38b4216742fc846b1eb213b40729148811b168c00581c480cf025c005859d20b101662fc85fd00ce157c2cf859d00b1019e2ce859f0bf217f401d80599016204c18195ce8077002c04b85a10b3e17fc8219055006e0e540bf904a806f410c82a80371d0d00be0339258805300a483e8e91075e41ca014c029006e0e9484840299d320e5475140178936493a005c1c3012e16842ff8fff005e374c80a8e7b1baa01649008f6502623ca400584270161002e04b85a1038617fc01790151ba63ffc02c85fd0362168c00b859f203a39ec9008f6502623ca42c4859d1f9a11ac6ea80a3011a3c2c80c803b135e406c110802900163222058c42108c1028e2d081c30bfe00bc04b90151ffe39ec02c92011eca04c4794859d08d63d6202cce7b074a4022005c05900160aa42cf859d05be03142ff80970b4217f4051862d16be0594058859f0b3a0b7c5af85a30b424ce407d8b9515d227a42d840b193d2035202cc5fd0bf2002c154859f0b3a0b7c04b8815203d002e019815b018a070c04b859d0bfe17f40d8800b00020164051c1c31d4e00dc05840598ad615bc2cf859d0002054c3a2800707fa168420286310c52028c02c8ee52e4e24b2051c59f0b46005c0b780a310ae3f342c485c510321af480e400b812e16742ff856b0016070c08c9095074a3a9a08cc92d2e3a08cc7c2812d1d4d002e0b1800b0386025c2ff856b023224b4b8e823300a2157c80f41198bfa058c15980c50c6209bc2ff81c3012e168c0d88f9f0146215c4789009074a48c473940d587fa03242bc949301a9002e2fc85ff0bfa2054005811882c7031404b85ff0bfa0b9c151812902d2137c00585171f0503162fc80c502c5056e2d0815a82c7167c2d085f904da17f44f4840682a71f9c7aa40c582d209b2058c0c52159025e2d0859d0b3e17e42ff815302ce2dd404b826d044a0ffc1c0816d02c605fc13640978bfe167c2d081530bf205dc2fe8097038605ac076409782ee054c2fc85ff02ce2dd42d0859f0bfa025c0ba817901ca02c20bcc0e502d505d62d185a10b3a26548a483cb077631aa0b5c26d02d605e204bc17702a617e42ff816716ea09b42d185a10b3a0714072855f012e05d20bbc1530bf209b42d0859f02ee05fe4f4926e82ef17fc2fe85f90b3e16840a9817f076a05dc136417f9d2e05e6136855f1d260ecc1dd89e91a6d05de803855f200105d683c908f074e157c844416da13a157c851416b87560ed4076855f20e9059e2ce85a10bf2054c2c2826c82c708941dc8eb50abe3aba0a9c5a10b3a3e542fe85ff003e2ddc2ff801f05f217fc2ce8153077640d42af902282a700140a985ff003e16842cf862f001e05945aa82f708360cf44f48899218a19ba002c1690009054e2ff801f02c6054c00084c882a705a40a941638b4216747ca4153806617fc00f85a30b4216742cf85fd0b0a0b9c0a98b5f19ea001c7aa83bb18a2157c0b184b282a7161429c8167000e3d544c187e70192003c2af816305aa05b41a0803907964de42598899010249bc1dd845902a5059e5f08ce9292627a469141638abe039401c40d58d2603520aecbcf021e32f20a8c36f02a1056e2cf89e882a734c48b38bde82a33d1c0988f88829b09ac15c414b9c460dbc71a4143a19204ee9c1800e822b0454746905d07560dbc829924120d504760f3800e822f047408b83b9076e3a2a08ed0431d0e0efc82b41179d060dbc82341159d1a41241dc905c8227) (ReplayFast.packedGroup 6 0x39401b8043001644ec1c28f690ad6080c0dd83cb001d01c6005800d006e3d4493782a88017003401b800b05da3d42031c0072ba246a2005c037001a002c17682828017073c01b800d008611441728165011204e4031913b038e283cb8f800d006e010c0e78451042a0b9404481650272018c89d81c7141e45bc7b480e5040605ec00581950d66003c25983bb171d018e0e782e502f6010c1bf829502ce048c8924015ab42003a006c037001a039c0248063002a02840de818f02721efc132839f070a090c00e80ef1c9a1084459913b02023d340ca86b308a200140e48071057218f40cc836f061901c68b796b715f1018e0db822d1e99005601b800d01ce02840de818f11660124002806322763d341c281c90ad616acb8e83a12e4e0054b8b9339015210d415c82b1041609143b8886123a9005600680e700c600dc02483850ad60e84b9380151e9a028c89d81c9037a04e44598475020a10849f881950d6601c41d9973126ee300a038c1c91cfe30da031c037001a039c05081bd031e04e40b281df06fe018c0aa807125ea1e14054863d0582375c1da8d5a80e300dc00680e7081a06f409c80a308ea0562033c80d2ba20ae2031c14708aa104a006c00d0846031c0de80e100e202140b28037014204e4289847504b6115410d801c801b02940708165006e06dc2d080cd00ce02141c2800d04d6028410290b90b96018a028d2c50eea357a006c1b70b420e140c0800d134e01441da83a71cb604cc7324067806e06dc2d0823525aa07541f686a700cd02960528e7c818b115401140a5814a01c40b2901506de03140818997024e38dc0508455034d040e0708071010a00dc21181030b421bd412d41038846038403880851c6e096a062d01501c202940388085006e03140508451152503160388997074205442b581bd0581029680583ab2029025e10291d6811f1aac11540678b92186401c80210356065c0f381db262d00e66f39158806f00dc01c80e3011d00de0338097006e07b2033c10300ce0294062819f006e039475e811f0449040e01b9026818b02d40f94097806e4052033c0b500ce029402780290b9a0aac02780a50052173409680e707420a1411980a1012e119c0579765014f35940ef4067814a013c0628028806f0294033804f0052173409680370f0a029a062c5cd0211019e03380c5014a060c08181b90f0a0782062c0a50189042623f827d25ee0272062c5cd055649ba05cc0b90212042c32240b982e2208440d8869107e06bc08780b8814b031407282970149031613380c5042e0a92052c0c5014a00a210bc44d042e03840de81d51f2a077c716803311bd099e13380c4852f0314152809684cf025c01441ed852e0edc80040c5818a013c03681ed01ca021409c822b023e002c359422b837a02840c741ed809e039475e40c195ce102c5ca40978b9a025c060821503da099c08f86ab0b3e04e422881cf01420e7c30b80210dda1afc2568cd501de0214af6852e8183025c05085cd125a49bc4cb81bd03de082c115801300124c3435580b3086a0304bb7827d0b3e49ac11996d10da9025e05085cd025a0aac496926f132e06f4009800901ce063c059811f25ee1e1423c809701822aec2f8978e8557085497b81ec84c31724096421b934e0562100c9a7015107ee16b82e923460804b9341f58a9a0e120dac1f5025906a603b8f4506de191a078c215000a0e84911892d03be00ac0ca8221043603c20d3c071105e4a1208bc2b9022d033e6f880ce833b3ffc80183a91ff9054e80483991ffd047e08f81530b3a1ab40c3929d0cbe001c32d411f833a3da403681a9034e189402b8187031605ac09c845104ce503408f86272c8d06760d3819d031605ac09c81b48353069c0ce818b02d604e40d481b58146013c45984630a5d06a60d387b3030e062c0b58625027201b47b483a12446439c0d4849900ae047c07180c0823f144ca06827d07f6047a0d3c19d02d6069c2b585a7009e01b40f683a0834f06740c5816b0556069c0d481b50d5209840fd9411074201b4b93930c83f70ab4027913b2632438c0e4826d081218cc0fd42ad9ed2038c0608478855706740b582ab009e438c130800900560e82028d27900a10aae03680e300560e8415580070cbe15f487942ab8cb6489c868419d830e17342ce86ad25ee04b40ce865b0452186c15581ed125d0aae2ce90e304c20024496415382d603147b48152844b12cc101800e818b089406242a981c608b2152c185083e10643568503031d0a860b284ba814b038c02f40298052029401482a11d260e0474d42a180520eac1dc9074853b12bcb8f4225844a0d9c14e422585420e9c1129076854341fc1ca9092853b03141d683bd20e50a560c2814921e9099e228827c82cf059c11b85d3061100de01b82950772099a14ace83076a41120c1c295053a0e9c0c1429da0860e54825429780ce408214ad04d20aa0e0482240c5818a41f483a83a9210d0316062909107324292062c381076e426a019c0c50065033e06780328227044c0194291a22200ca144cf550065002e005803280b3016401940fd81fa00ca07fc0ff00650a166f2803285070f9c019427f87ee00ca06ec0dd006509f677f803284f30f8c019405f80be00ca13bc5a5006500460088032828b05140194275923e00ca139cf530065)))) (q (q (ReplayFast.packedGroup 6 0x17ec30380c30eda1de413a80c52da20404010861f03ba02c409580c7819a097a062c275014204140a3823b0042061c9f640c382c601c4050815a817702840b180710c0e0f4423c930b02b502e60b180710b92006411485fb0c0e142422a84530042077405780b101c2223c09540b181ce080c1d1842b25a603fa057c0e501c608ba055c0b32e4e4512053c1ad0356087a052c5070a0a0a3c14682ee813f146c5bd409b85ee2e52044cd4f1fee5914355809c80ab0154148407988a61afc13a40539d2e0dbc846403f9f2a3af412680e1014d00de01f816b006d01060b4804e805700ac305403f82d600fc1c083b7214100de1238113215500be0b5814e804f00bc01b802707563aca017d0ab21320ec47554027875200da006c163039a05fc006800502d6009c017846d08de04cc02986111892172435a97870081014e00681cd027203740e6816902c600340b5802f02660014029813908de11b40bf922f029a0b5c06d805d84ae101a029c00d005e04cc237846d004e05ac002817f02c61ae4b208041a7f248bc06d82d9029900fe123803da0f60ea4846402f801a3af4013c005001a05fc0b181cd015e009c236846f245e04cc0a6813905ae3b8a013c00d01423d6401381cd02c603840b5817f001a00bc09180f100e604e40728625081e015c2308f450c8e06a41db8e96805f1844716819124ba45647ca4027801a03840bf91ec803f05cc0a380c4801b05ac0e6801f001a04640728053007a0e0476181cd02d6007c029800d02d20a8408c803d07023d840b581cd003e003408c805302d203440448027007e01042b4803d01c6035c01783811e1100be0e6816f0d2602940458065070203ac113881b118e20fc45a82a701760e442018111005e3f8c7f2859d194d00f60b4800d011201042b4816f007e009c0e6816b003e046406880e501c60a84029803d018e06741db859b1e263b747c0840101160174075878906e100f60b4800d011201042b4816f007e009c0e6816b003e046406880e501c60a840298165000a058c05c8079007a3dfc7888ed51e6e017404580eb102e20dc04f403d839a058c0b5801f001a03940b480d101120104002816500a60a8408c80b900f215a4058803d0156062411f82b880f3079460f859d00f100f60b1800502d2059402981cd001a0a84072801f02d6034405880ab0572046405c808907fe100401e809a815700340448041039a05ac00f816901a2039415080ab2292167460f800e81630adc7b880b11da102e60b18169039a23ac6ef82b91ee23b4405580b8811307340b5801f001a04640b480d101c6014c0028163011223ac15c81211bbe030a05cd041016310040d04089801a07340b5801f023205a406880e501c6014c0b18089016202e4061c0c30c1d02e605c90a101af0e040ce40b9876e0ea483d40b18c9645b2044c1cd02c605ac00f8079001a04640b480d100a602242ce819d07020edc80640898232034407286b925b202242b4409b9db20e0476f40898112047408740899d860e04762407980f2473412840798d6e24ac35a400d803e05ac002817f02c60734050800d08da1174237913b026601ec2a682b9056e053407388eb0c1a0b5c16c8513084a55ac35a400d80a605ac0e680ed039a058c002816b02d205fc00f8079132e1734900892d01ce183cb93859d0b4636fc6e280d7001a0452029c00502d6007c0298089039a05a40b1817f00f2026c05c89970b9a480449680e70c1e004c059859d0b461da435a81fb01623d1205cc16b00a60224051c1cd029d026e0b481cd001205b2044c053003e05ac0b28169039a11bc04d81f480a7007c0b581cd0232073407280d900a6022402080a3122a02e2051c1cd00a602240b4816b0542028c0028163021623ac80b803d82c607342ce8ca70c1e504401e916505ba0032029c01f02d6058c0e6805301ca1ae435a85c90c1e168c8a480b98a8e003a029c053039a05a400f816b01a2039407182a10146405c7b28f0b1d8e3ffc7e690090d4e022c01a85c7135e02e2085c00502150346036811e8147175c00f816b0d7207340b480d11ed2028c044806d048e044e1cc90988147175c004811f014503460b5801f0bae1ae40b2800502fe058c0b481cd00f211bc871809b934e3d1203cc6b90c4a015c70c86b701420c6c0c681170842488c2e880e700260024059864b0426198cb68401f82d6407c0b181cd0c2205ac0b4813f00f2007c04d83c3205d026e0b48163000a101a00fc00502ca026c00f8406813733a46159493173501e60b181cd0c22001425a8079183630540898c1880f300140b181cd0c2205ac0b2816900f2026c00f83c319e22f340888eb305423e3204dc1cd00f2058c002816502d212d467d8bd10136340409e87bb06c2211468180d1218a4dbc7e28c7c827f058c0b5800511d60ae409940d182c607340b58133000a0ae4475866101a2184485a413382d63fea091c6b90d6e189402b813e824304841c083b7209d048682383a92081047e93792230d6d043e80783812009042e15c8fec821305ac35c4103820605ac81a4103826e408a077c0491e9a048420940cf80da010c06740c7818e0ea41db8f36818f3cec1c08f38814b3c941c08f268147054c80b4037a1420dbc750400d8572195c15b400b80160034071803703be27341164037801a) (q (ReplayFast.packedGroup 6 0x38c0938f0f01d2018401e908d1dda00d4200808b00f6010c1e3404581c600dc7b7801707ba0f84072901f00ca3c3c01e908d1dda00d4200808b071601ec1e3810d0087159c0b0403d8b721e3403d4037802e0f5c8094017800200dc80f80170702404a00bd01f000200dc09c8017007a00dc035817b0085005e000803700d604e4803817b002e3d4201bc06b02c6128406880e301e1008e10a924880130834000c00901c60024000821500da002c0b180d101e1000600581630046002410a803701c6404c00081b4804708540048139008a008c00581630002001407181b500b901160058179019d008e09c8e1d0046010e10a800b00861174002817f00ba0a0435c402380b2070c829400980123a0200bc5a10045002680f805300120ee480340098756002c09c8f6f08de168400480171c3a008e0b18235004609842298346802f0eac23780090262058c00b804508de04e46cf807d02c6005c02281850d4e03bc94f40099e9a002410a8131125a3cfa029c3b90016014c23781a880fb036c35a407b80c20352034c261046901760b18139006e1174006817f02d6009c021807d02f60a0402e402f8b862b6a000c00b00f60e1c000831b02fe01a40408c2501060ea46b1802f1f3d020e6128d6b005e39b2040c00100f6002c006817d039101a61c3800100f6002c18d800d02fe0eac1d88e291c4e0724017c00b2276036c084400180160e1c000807b005d0006005800d00d205fc22e80010bda08440af90e30d5a05944d3846f00f65492034c00b010200c403440818016003400085ed042205fc1c392d51dc61034063805480f7038c005808102fe0e1c8f6807a81030e1c06f8081006200de01b800a81030e1c951407b82d6046203bcaeb23e208f2020c277000a010456d407182020c143728e7480830224020808f062a002c03d91f1067e2fac44c84511286020450e831522d21f1a020c08f0082022418a82f7067e2274424889b219247c40058ae1042a020403880e5010601dc1cd9521036d020e2288101017e046c13a8adf0a8a2b6203bc6fd0256050c56f407188a20284005808301ce1b2c03b807f08fa11e404280fb06f250f40b340418112023c56b86d105ee0c5400581e915c2085419f889b21922294b3b91930106138456f862501ca164cacb8373015a0104a228ad906d21444038408f8016029c575408984322b9a040c0e304fe072c04780810111023e10c816515ce072c0b2807b01c20c5419f889b2192028422880830d961b44135959708fa2b5c56f81010aea050a041c07b23261eb4312851b291e2b7a040c15715d101ee06481d109fd01c60c281cf036501a60b586b480c7113c0ae405987be00340054055828e142a028c1ab032e0962025c1cd03cd00a61f28028808f3f3c09b8f22808b17340964031803608a404781cd001a000401881c3008e011435584390cfa0144b6840478b920034000821102fe073405086ab008d0116047800d0d5600c40e181cd029e1aac002803100320acc047800d037e070c0198001039a028400d8229085624b4073843904665c9c22982391b8a1204618829a806300cc04781cd0d560114018892d24de08cc68a4031808a1724047800d000208440bf81cd0d56028400d82290062028c023cf4d00f6117400480850cb2039a018cf51034600c2022c033011e0a64022808f00b200340e686ab014610ac496936711ad01162e4800d000208440bf807d038203940718081010a37cc4ed826901321bb430f839c8067006c11486ab011e07340069201000205944d38385029e4b8c018c0e501c600c41018033008a04747734045823a3b6c1c08ee0806742b48518381211d006e00c85c9043a001c938801b0d5601a402a8289221e0b4c16882d505ae01140258047028a13ec30f807100660274935860508f6430409480b1015203e4057404b80361aac10a4045800e49c410e801b0d56443c16b85c900aa074c00c82b90c0a0514005401b8032172409681cd0096006400392710b92018c096801b003b079c3cf8393008a1a4463a861f019a02ea00dc1e70096006400392710b92018c096821d037a006c1f280450d22187c13c80c704be0dec00e882f061501161f281bd01a602dc8bb84732b9d006e1cb842b01ce059400d89a7008a056200dc165000e02cc00d81272ba2020c0ac406383a6070c8a882df0571012e003804b23a60312025c5c9003204b402581cb000e49c406b81c500c6532206bc5c9025a46642d08248817720bc12d404b800e49c4ae885c9003204b400381cd02ca02ec0d185a31eba06940258200818b001c93880e5002902ee2e48019025a073405d80c507be021caf940c582ca001c05489a7018a02ac07340c5843a1e7c21280e100de49e40428455018706f428940bb800e49c4058c0150107011407980b28033020c00c927101f9020e00c808302c601c430080b102ca07fa058c01924e202c481a40b988a24b22058c7851fe5020e0b18083041a01c2041c16300e207ac300801924e21db43c28163000a020c33380d3144602c45b085c3296502c6064836302823fca041c66706ee020c064836317262dec4858b9881072d7c1f88b5516b62d842f08b1a8033172400c822902c601c430380a1017202c41ef808308ce05dc61e40b182c601c42e48019045202e405d80ff06f6) (ReplayFast.packedGroup 6 0x227c41480290036003400b8b96803700040e581cf000600144068b99013a459a006c0230036001c006401b8012005c5bd400d802a003c4a180230c62006c00081cb072652dc7fb80e30019006e00081cb002a000c004866700364e8c34f85db2c8a021c57e40298006226486297211286005401181651706095400393a5019227fc59040238006007400c80231706009e682972080470074010c0150012059401088991136431486491890cdd008655a8002803b0004393801c802b000c004800500022d6c5ba8021080e072c00a81e717222ad444d814326de007200ac001000a008420381cb16b6000c18980148043000c0028b5b0626058c0118b3900a22e4c01081cf082e5a22010c00516b6008c59c82f30041008e011800516b6058c0018313041e0052011c00516b60b345c882f70043000ca498b7e803f00140b2820f0412065c03181291edd007600081cb0726007411585ef01c6003414e8ff6802f000c00b8000803b00043938393039645fc3a08def0bde499c2b782228033012c0004011901a0852001c00902ca00040e6804100322b9456f8003000e13fc574939b128220ac6c5914715b22acc56a400382ca002456f8001039a0104572801901420324007863100ae000c00e8ae70686226c864918915d2079cae880770022169c8c6401d8006003c0b2800915be00040e6804115ca00640508245059a2bac57483150a364d72001c001039a059400e808700062b9c88391a9003d000e000801d010e00640048165039a010457280c915be0d0c44d90c923122ba40f3807708a2353c1c98002803f000433b801d82ca2b5c0078001039a00ec568401982ca001456d401786420092004c019002e00040e6837300ea0afca66800901ca1ecc3eb4019800200640728bc0803300041b981cd007e013a00bc43f00010056000825d1725004e78181fc801b000c006806f04590036001822d006e059409380f7000601540db818501c210dc11a8039253d000e0068165036e081400c80030f0a1dfca1781f0800706dc00a805f01ce00140068019002600a40248165040a02ac00381e5025209bc2d080a1003a06ac9228021244e06c40df8001000639e4b558e6e800700040018047003e00b42ca801703f21714808401f820640cc79e8f4904e23c8200ec1b700be001400f4019802a00a4073804902ca003400082050156001c0db805f000a0064303801d003f2034139401d836e00a40b2800d040a04a42d096550b01006600a8029000206dc02f85a10a5a00540db80190865005600681b7005205940378035006e049c05080f708fa00543bc81ee802b007c006801d01c201bc0b28037024e03d407b8001134e06dc0508027005617ac01981ef00460a4c3568e4706720052015c1b700521684015829303ae032c00a401f805200340378165006e049c07b8147036e16840508027000217cc108801f084a030a00fc001036e17cc3028607001a00c200ec029036e059401b80a100de049c07b800d006a11f4013877f003e0a8c00e401f800a06dc3bf800d057206dc000801f03de17ac3558022806f003410240218002029c1228092801b00340c5822a801b003401b84a5039e01bc0db80290b4200047fc8211105e144c04a895d0b4200047fc80792172008201bc06f036e00a42d080011ff208440b2812723ae028407b807908fa008495f81ab07f200da006c03d00023fe40db80290b420594073800d00be01240508045025202ac146828f00861404284850d013a094ca55820703ee0712021c5a10142010c3b3876d011a04bc0c783050149010e00385a1014200047fc860b00864d9c8ed81f0808b039c0008ff90422073c10a84a5040e010c05981490121010e073800726ce335427e403d82960002013c1292ab603dc964401d800206dc2f98605003a009c01182b2803b06f40db80290b4200042f982110c0a01bc21280372592027422b80e10e8e00e400e880c806f049c0508134804706f40db80290b4242dc125401f800244d415b9245036e00a42d081bd046a53840158067031d004e0b2800119aa025c05c814b025250bcb93829f050e001c00f9135101a061c3f0400d82ca00a40738049000a06dc2d080011ff20a2c3ba802302520adc159800d0c0a00dc47c8a0f0026052c059800702ea1cdc3e9873304f607740c94037800206dc3ba800505160adc30281650252008c00682b30bde088405b91cf28aa470201ac04d01720492018c005004f49140db80290b4206f485b94e1031e0904406400d837e0032011c165042a04a200bc05b002e000200fc20d0001005e9829230801b001415b400b839a00060058023001605ac00b8001001605ac00681d8800348040004017801605ac004814f001b002c006801f2276005c0e4800b004705ac004401f804604e400f8017001605ac0048026804705fc005401f8016117400f818502c605ac0d380f100e6000200fc017001605ac0914017802e1684005800d0bda08440b4845d02fe007c356815f02ca3d344d38000803f002c0b58017001605a435a80310b4205fc004800d0bda084422e801f01ce104c8f6800b10be000200bc00b02d2005c7a6816b04da000200bc00b02c648e40344009802e002c0b280e30012008c04e827307a609f200bd01f01ca011401b801707ba072c1f0807f02ca))) (q (ReplayFast.packedGroup 4 0x1c0008cf7000a029c001800d170618ac5c28ab50a6a0cccad688990e0a199c86296d1282a02d4533400d801600140008007014e000ca49956106e9002e00081cd000a001c10c80a7000605940058b971702044413b80c0801700040e68003000a0c4c0038219014e073c131845101360cfc44c9167172d001600080070432029c001800516c22d74ab0801716ad001e0048005000e2d5400a800302ca00040058b61064200945ab802f10025584a8794b3135621345ae8b410cce2c6c8648163050a0cac0698b5f223e04ea005c007003e007400a8009000a001c5aa800d165e002c0f38b5f2c8624d4862801f16ba000c5ab82bd1f8a1c149438b1a801b00040e68007000a007c5ae800d16ae12fc0b2802f002604a47b34013801a001c002801f16ba00245ab84bf16aa005400c8b5f0c5a015c0d587a100020cbc118801b060a437c77794ab0142408c944865b0b52004c22a819b0dca02f200dc009000a001c5aa801516be18b43309022801b001c00f801c800f00540018009000e0034107801b0042136c5bd4021802e003200dc007001a093c1078011802e2e62006c003004e00840038163050a2e0a003c00d0042001a006c0050046001c3d38010800f008c0018005001a27f40078007101a2e545cc9561042a2e0a006c0231132) (q (ReplayFast.packedGroup 3 0x29ca00889b001a2e648648001000e029c004938316f50036001800500160324004940111324314006800f0a6a0cccae98705020e08dc008844116e100460068b82801700440068013001600040e6800500062e0c59e81cf08a222fa005c0030a6a0014004800b02ca0bdc55a840b0666226444d81070e0a431486482370cde59dc59a4013800a00240058001000e029c0018013013e26cc59f40138002001c0538b988023004c0028001000e029c0018015156a004200ac01308a2073c0038001000a00240e680a70006226444d916721922e645bd8a490a361894a6e86cb03c6040403880e502560e6c01b934c8027) (ReplayFast.packedGroup 0 0x38001039a09dc005800f000a03240018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38998 : (runProg 6 (evenMask 217) (s38998,get4 s38998 0) p38998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R (R Z7645 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),Z4332,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z5329,Z1937,Z1937⟩,⟨Z2671,(R Z6538 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u72 Z179 72),Z3564,(R Z7743 u104 104),(R u72 Z179 72)⟩,⟨(R Z1385 u28 28),Z4580,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2187 106),Z5542,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u103 Z2823 103),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z495 106),Z3797,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1528 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z5747,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2992 106),Z7092,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z901,(R (R Z4165 u14 14) u78 78),Z901,Z901⟩,⟨(R u106 Z1756 106),(R (R Z5180 u14 14) u78 78),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2517 113),Z6062,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3094,Z7364,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R (R Z7667 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R (R Z1197 u83 83) u88 88),Z4380,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u103 Z2015 103),Z5377,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2720 113),(R Z6600 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3618,(R Z7786 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨Z1443,Z4619,Z1443,Z1443⟩,⟨Z2224,Z5593,Z2224,Z2224⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6855 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,⟨(R u29 Z1569 29),(R (R Z5109 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z5804,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3021,Z7210,Z3021,Z3021⟩⟩,⟨⟨Z932,(R (R Z4184 u14 14) u78 78),Z932,Z932⟩,⟨Z1815,Z5210,Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R Z6242 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7505 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,(R Z7688 u28 28),(R u65 Z64 65)⟩,⟨Z1316,Z4448,Z1316,Z1316⟩,⟨Z2047,Z5411,Z2047,Z2047⟩,⟨Z2768,Z6660,Z2768,Z2768⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3660,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1471 29),Z4710,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2259,Z5660,Z2259,Z2259⟩,⟨(R u113 Z2927 113),(R (R (R Z6971 u24 24) u28 28) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5127 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2421 109),Z5870,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3044,(R Z7265 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z1031,Z4219,Z1031,Z1031⟩,⟨Z1833,Z5248,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6432 u83 83),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3209,Z7536,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R Z7715 u28 28),(R u1 Z101 1)⟩,⟨Z1353,Z4506,Z1353,Z1353⟩,⟨(R u106 Z2166 106),Z5495,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2784,(R (R Z6767 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3756,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1492 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z5703,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2972 u42 42),(R Z7008 u64 64),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z776,(R (R Z4136 u14 14) u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5147 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u104 104),Z5996,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7333 u24 24) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4262,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5283,Z1864,Z1864⟩,⟨Z2649,(R (R Z6476 u24 24) u88 88),Z2649,Z2649⟩,⟨Z3263,(R (R Z7584 u28 28) u83 83),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3310,(R (R (R Z7652 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),Z4350,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1949,Z5352,Z1949,Z1949⟩,⟨Z2675,Z6546,Z2675,Z2675⟩⟩,⟨⟨(R Z191 u76 76),Z3575,Z7749,(R Z191 u76 76)⟩,⟨Z1393,Z4598,Z1393,Z1393⟩,⟨Z2198,Z5556,Z2198,Z2198⟩,⟨(R u103 Z2830 103),(R Z6832 u28 28),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z513 12),Z3806,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1535 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),Z5759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3002,(R (R Z7108 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z908,(R (R Z4169 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1786 u39 39),(R (R Z5184 u14 14) u78 78),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z6084,Z2522,Z2522⟩,⟨Z3098,Z7377,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R (R Z7673 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1254,Z4399,Z1254,Z1254⟩,⟨(R u103 Z2021 103),Z5381,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2737,(R Z6608 u104 104),Z2737,Z2737⟩⟩,⟨⟨(R u72 Z277 72),Z3633,(R (R Z7802 u64 64) u104 104),(R u72 Z277 72)⟩,⟨Z1450,Z4682,Z1450,Z1450⟩,⟨Z2236,Z5620,Z2236,Z2236⟩,⟨Z2868,(R Z6861 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z561 u76 76),Z3859,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,Z5811,Z2382,Z2382⟩,⟨Z3029,(R (R (R Z7230 u24 24) u88 88) u104 104),Z3029,Z3029⟩⟩,⟨⟨Z944,Z4190,Z944,Z944⟩,⟨Z1821,Z5220,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6288,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3179 u64 64),(R (R Z7509 u24 24) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R (R Z7696 u28 28) u64 64),(R u65 Z68 65)⟩,⟨(R Z1329 u28 28),Z4462,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5434,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2772,Z6673,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z331 72),Z3690,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1476 29),Z4720,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2263 u42 42),Z5674,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2942,(R (R Z6975 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3883,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1639,(R (R Z5133 u14 14) u78 78),Z1639,Z1639⟩,⟨Z2435,(R (R Z5907 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3048,Z7273,Z3048,Z3048⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z4238,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1837,Z5256,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R (R Z6452 u24 24) u28 28) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3234 u64 64),Z7564,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R Z7721 u28 28),(R u65 Z115 65)⟩,⟨Z1357,Z4538,Z1357,Z1357⟩,⟨(R u106 Z2174 106),Z5501,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2791,(R (R Z6794 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨Z406,Z3761,Z406,Z406⟩,⟨(R u93 Z1496 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),Z5708,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u106 Z2978 106),Z7017,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4142 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1733 u42 42),(R (R Z5153 u14 14) u78 78),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2505 49),Z6004,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3081,(R (R Z7337 u24 24) u88 88),Z3081,Z3081⟩⟩,⟨⟨(R Z1117 u24 24),Z4276,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1868,Z5300,Z1868,Z1868⟩,⟨Z2659,(R (R Z6484 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3294,(R (R (R Z7633 u24 24) u28 28) u88 88),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3314,(R (R Z7658 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1164,Z4358,Z1164,Z1164⟩,⟨Z1967,Z5360,Z1967,Z1967⟩,⟨Z2679,(R Z6572 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R Z7769 u104 104),(R u65 Z227 65)⟩,⟨(R Z1407 u83 83),Z4606,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2212,Z5573,Z2212,Z2212⟩,⟨Z2835,(R Z6840 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z519 12),Z3827,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1555 29),(R (R Z5099 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z5779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,Z7128,Z3006,Z3006⟩⟩,⟨⟨Z923,(R (R Z4174 u14 14) u78 78),Z923,Z923⟩,⟨(R Z1791 u39 39),(R (R Z5188 u14 14) u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3102,(R Z7491 u83 83),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R (R Z7678 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),Z4410,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5388,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2750,(R (R Z6626 u64 64) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z292,Z3641,(R Z7822 u64 64),Z292⟩,⟨(R Z1460 u76 76),Z4690,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2240,Z5643,Z2240,Z2240⟩,⟨(R Z2888 u88 88),(R Z6868 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z567 12),Z3866,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1593 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2394 45),Z5815,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3033,(R (R Z7240 u28 28) u104 104),Z3033,Z3033⟩⟩,⟨⟨Z989,Z4200,Z989,Z989⟩,⟨Z1825,Z5226,Z1825,Z1825⟩,⟨Z2574,Z6368,Z2574,Z2574⟩,⟨Z3183,(R (R Z7521 u28 28) u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z87,Z3464,(R Z7701 u28 28),Z87⟩,⟨Z1341,Z4475,Z1341,Z1341⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5455,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2776,(R Z6712 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3718,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1484 93),(R (R Z5057 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z5678,Z2273,Z2273⟩,⟨Z2959,(R Z6983 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R Z747 u16 16),Z3927,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1648 80),(R (R Z5137 u14 14) u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5956,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3052,Z7310,Z3052,Z3052⟩⟩,⟨⟨(R u29 Z1044 29),Z4243,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5264,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3243,(R (R (R Z7572 u24 24) u83 83) u88 88),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R (R Z7731 u28 28) u64 64),(R u65 Z127 65)⟩,⟨Z1375,Z4552,Z1375,Z1375⟩,⟨(R u106 Z2178 106),Z5516,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2815,(R Z6809 u83 83),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R (R Z5077 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2305 45),Z5719,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2984 106),Z7054,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4147 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1737 u42 42),(R (R Z5159 u14 14) u78 78),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2509 113),(R Z6028 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3085,(R Z7344 u28 28),Z3085,Z3085⟩⟩,⟨⟨(R Z1121 u24 24),Z4302,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1879 45),Z5304,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2663,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2663,Z2663⟩,⟨Z3298,(R (R (R Z7637 u24 24) u28 28) u88 88),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),Z4370,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1972 u104 104),Z5369,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3614,(R (R Z7775 u64 64) u104 104),Z244⟩,⟨(R Z1411 u83 83),Z4612,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2219,Z5582,Z2219,Z2219⟩,⟨Z2846,(R Z6848 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z551,Z3843,Z551,Z551⟩,⟨(R u29 Z1565 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),Z5785,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3012,(R (R Z7176 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z928,(R (R Z4179 u14 14) u78 78),Z928,Z928⟩,⟨Z1799,(R (R Z5192 u14 14) u78 78),Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),Z4422,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2029 103),Z5405,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨(R Z321 u8 8),Z3647,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1465 u76 76),Z4696,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u12 Z2249 12),Z5649,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6946 u83 83),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3875,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1606,(R (R Z5123 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5863,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3038,Z7251,Z3038,Z3038⟩⟩,⟨⟨Z1005,Z4212,Z1005,Z1005⟩,⟨Z1829,Z5236,Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R (R (R Z6404 u24 24) u83 83) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3205,Z7529,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R (R Z7707 u28 28) u104 104),(R u1 Z91 1)⟩,⟨Z1346,Z4492,Z1346,Z1346⟩,⟨(R u109 Z2122 109),Z5475,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,(R Z6753 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z344 103),Z3726,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1488 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2280 106),Z5698,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2968,Z6996,Z2968,Z2968⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4126 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5143 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R (R Z5984 u24 24) u88 88),Z2473,Z2473⟩,⟨Z3066,Z7318,Z3066,Z3066⟩⟩,⟨⟨(R u93 Z1070 93),Z4251,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5276,Z1854,Z1854⟩,⟨Z2645,(R (R Z6468 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3258,(R (R (R Z7576 u24 24) u83 83) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3538,Z7736,(R u12 Z161 12)⟩,⟨(R Z1381 u28 28),Z4568,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2183 106),Z5528,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u103 Z2819 103),(R (R Z6820 u24 24) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z455,Z3774,Z455,Z455⟩,⟨(R u29 Z1505 29),(R (R Z5084 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5724,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2988 106),Z7085,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4152 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1752 106),(R (R Z5163 u14 14) u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2513 113),(R Z6050 u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3089,(R Z7348 u28 28),Z3089,Z3089⟩⟩,⟨⟨Z1139,Z4322,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5309,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2667,(R Z6516 u28 28),Z2667,Z2667⟩,⟨Z3302,(R (R (R Z7641 u24 24) u28 28) u88 88),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3307,(R (R Z7646 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R Z1144 u88 88),Z4334,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,Z5336,Z1940,Z1940⟩,⟨Z2672,(R Z6540 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u72 Z180 72),Z3566,(R Z7746 u104 104),(R u72 Z180 72)⟩,⟨Z1389,Z4582,Z1389,Z1389⟩,⟨(R u106 Z2188 106),Z5547,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u103 Z2827 103),(R Z6829 u28 28),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u106 Z505 106),Z3799,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1530 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2319 109),Z5749,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2994,Z7093,Z2994,Z2994⟩⟩,⟨⟨Z905,(R (R Z4166 u14 14) u78 78),Z905,Z905⟩,⟨(R u106 Z1758 106),(R (R Z5181 u14 14) u78 78),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2518 113),Z6066,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3095,(R Z7370 u104 104),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R (R Z7668 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z1198 u88 88),Z4382,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2016 103),Z5378,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2731,(R Z6602 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u8 8),Z3619,(R Z7790 u64 64),(R Z270 u8 8)⟩,⟨Z1444,Z4620,Z1444,Z1444⟩,⟨Z2225,Z5604,Z2225,Z2225⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6856 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z3855,Z558,Z558⟩,⟨(R u93 Z1580 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5805,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3023,(R (R (R Z7215 u24 24) u83 83) u88 88),Z3023,Z3023⟩⟩,⟨⟨Z933,(R (R Z4186 u14 14) u78 78),Z933,Z933⟩,⟨Z1818,Z5213,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7506 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R (R Z7689 u28 28) u104 104),(R u65 Z65 65)⟩,⟨Z1317,Z4450,Z1317,Z1317⟩,⟨(R Z2051 u39 39),Z5412,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z328 72),Z3672,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1472 29),Z4714,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2260 12),Z5663,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2933 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3880,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z5128 u14 14) u78 78),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5871,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3045,(R Z7267 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z1035,Z4220,Z1035,Z1035⟩,⟨Z1834,Z5249,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z6434 u83 83),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3211,(R Z7538 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R Z7716 u28 28),(R u1 Z102 1)⟩,⟨Z1354,Z4510,Z1354,Z1354⟩,⟨(R u106 Z2170 106),Z5497,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2785,(R Z6768 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3758,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5068 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z5704,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,(R Z7009 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4137 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5148 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5998 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7334 u24 24) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1091,Z4266,Z1091,Z1091⟩,⟨(R Z1865 u104 104),Z5284,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2650,(R (R Z6478 u24 24) u88 88),Z2650,Z2650⟩,⟨Z3291,(R Z7592 u83 83),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3311,(R (R Z7653 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z1148,Z4352,Z1148,Z1148⟩,⟨Z1956,Z5353,Z1956,Z1956⟩,⟨Z2676,(R Z6566 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z195 1),Z3578,(R Z7753 u64 64),(R u1 Z195 1)⟩,⟨Z1396,Z4599,Z1396,Z1396⟩,⟨Z2209,Z5557,Z2209,Z2209⟩,⟨Z2831,(R Z6833 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z515 12),Z3813,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1552 u78 78),(R (R Z5096 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2323 109),Z5760,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3003,(R (R (R Z7110 u24 24) u88 88) u104 104),Z3003,Z3003⟩⟩,⟨⟨Z920,(R (R Z4170 u14 14) u78 78),Z920,Z920⟩,⟨(R Z1787 u39 39),(R (R Z5185 u14 14) u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3099,(R Z7382 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R (R Z7674 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),Z4402,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),Z5384,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2742,(R Z6612 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z285 72),Z3635,(R (R Z7807 u64 64) u104 104),(R u72 Z285 72)⟩,⟨Z1452,Z4683,Z1452,Z1452⟩,⟨Z2237,Z5621,Z2237,Z2237⟩,⟨Z2871,(R (R Z6862 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z562 u76 76),Z3860,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z5812,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3030,(R (R Z7231 u24 24) u88 88),Z3030,Z3030⟩⟩,⟨⟨Z959,Z4194,Z959,Z959⟩,⟨Z1822,Z5221,Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z6290 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3180 u64 64),(R (R Z7510 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R (R Z7697 u28 28) u104 104),(R u65 Z69 65)⟩,⟨(R Z1330 u28 28),Z4466,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5438,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2773,Z6680,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z332 72),Z3691,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1477 29),Z4722,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2269 106),Z5675,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2946,(R (R Z6976 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z724,Z3884,Z724,Z724⟩,⟨(R u80 Z1642 80),(R (R Z5134 u14 14) u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2456 u64 64),Z5938,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3049,(R Z7282 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z4239,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1838,Z5257,Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7567 u24 24) u28 28) u83 83) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R (R Z7722 u28 28) u64 64),(R u65 Z116 65)⟩,⟨Z1358,Z4540,Z1358,Z1358⟩,⟨(R u106 Z2175 106),Z5503,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2794,Z6797,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R (R Z5072 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2302 45),Z5713,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,(R Z7021 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4143 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1734 u42 42),(R (R Z5154 u14 14) u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2506 113),Z6006,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3082,(R (R Z7340 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z1118 u24 24),Z4277,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u104 104),Z5301,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,(R (R Z6486 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3295,(R (R (R Z7634 u24 24) u28 28) u88 88),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3315,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z1165,Z4362,Z1165,Z1165⟩,⟨Z1968,Z5362,Z1968,Z1968⟩,⟨Z2680,Z6574,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R Z7770 u104 104),(R u65 Z232 65)⟩,⟨(R Z1408 u83 83),Z4607,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2213,Z5578,Z2213,Z2213⟩,⟨Z2840,Z6841,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z522 12),Z3829,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1556 29),(R (R Z5100 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),Z5780,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3007,Z7139,Z3007,Z3007⟩⟩,⟨⟨Z924,(R (R Z4175 u14 14) u78 78),Z924,Z924⟩,⟨(R u103 Z1796 103),(R (R Z5189 u14 14) u78 78),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3103,(R Z7492 u83 83),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R (R Z7680 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z4414,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5389,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2751,(R (R Z6628 u64 64) u104 104),Z2751,Z2751⟩⟩,⟨⟨(R Z298 u78 78),Z3642,(R Z7826 u64 64),(R Z298 u78 78)⟩,⟨(R Z1462 u76 76),Z4691,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2241,Z5644,Z2241,Z2241⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6873 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z569 12),Z3868,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1594 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),Z5816,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3034,(R Z7241 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z992,Z4202,Z992,Z992⟩,⟨Z1826,Z5230,Z1826,Z1826⟩,⟨Z2575,Z6388,Z2575,Z2575⟩,⟨Z3195,Z7522,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R (R Z7704 u28 28) u64 64),Z88⟩,⟨Z1342,Z4476,Z1342,Z1342⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5460,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2777,(R Z6720 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3719,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1485 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2274,Z5679,Z2274,Z2274⟩,⟨Z2961,(R Z6985 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4122 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1651 80),(R (R Z5138 u14 14) u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5958,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3054,Z7314,Z3054,Z3054⟩⟩,⟨⟨(R u29 Z1050 29),Z4244,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1848,Z5268,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3244,(R (R (R Z7573 u24 24) u83 83) u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3530,(R Z7733 u104 104),(R u65 Z129 65)⟩,⟨Z1376,Z4554,Z1376,Z1376⟩,⟨(R u106 Z2179 106),Z5521,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u103 Z2816 103),(R (R Z6810 u83 83) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),(R (R Z5079 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z5721,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2985,(R Z7082 u83 83),Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4148 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 Z1749 106),(R (R Z5160 u14 14) u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3086,(R (R Z7345 u28 28) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z1128,Z4310,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5306,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2664,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2664,Z2664⟩,⟨Z3299,(R (R (R Z7638 u24 24) u28 28) u88 88),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),Z4374,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1974 u104 104),Z5370,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3615,Z7776,Z247⟩,⟨(R Z1412 u83 83),Z4615,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2220,Z5583,Z2220,Z2220⟩,⟨Z2852,Z6849,Z2852,Z2852⟩⟩,⟨⟨Z554,Z3847,Z554,Z554⟩,⟨(R u29 Z1566 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z5786,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3016,(R Z7177 u28 28),Z3016,Z3016⟩⟩,⟨⟨Z929,(R (R Z4180 u14 14) u78 78),Z929,Z929⟩,⟨Z1800,Z5199,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R Z6192 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7502 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R (R Z7685 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),Z4426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z5407,Z2041,Z2041⟩,⟨Z2762,(R Z6651 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3649,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),Z4698,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2250,Z5653,Z2250,Z2250⟩,⟨Z2893,(R (R Z6947 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3876,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z5124 u14 14) u78 78),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 Z2411 109),Z5864,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3041,Z7259,Z3041,Z3041⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4215,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1830,Z5242,Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R Z6414 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3206,(R Z7530 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R (R Z7709 u28 28) u104 104),(R u1 Z92 1)⟩,⟨Z1347,Z4494,Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z5476,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2781,Z6755,Z2781,Z2781⟩⟩,⟨⟨(R u103 Z345 103),Z3729,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1489 93),(R (R Z5062 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2282 106),Z5699,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z2969 u42 42),(R Z7000 u64 64),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4130 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5144 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),(R Z5986 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3073 u64 64),(R (R (R Z7320 u24 24) u83 83) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4252,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5279,Z1858,Z1858⟩,⟨Z2646,(R (R Z6470 u24 24) u88 88),Z2646,Z2646⟩,⟨Z3259,(R (R (R (R Z7577 u24 24) u64 64) u83 83) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3540,(R Z7740 u64 64),(R Z164 u8 8)⟩,⟨(R Z1382 u28 28),Z4574,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2184 106),Z5531,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2820,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z459,Z3793,Z459,Z459⟩,⟨(R u29 Z1507 29),(R (R Z5085 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z5739,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2989 106),Z7086,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4154 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1753 106),(R (R Z5164 u14 14) u78 78),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2514 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3091,(R Z7351 u28 28),Z3091,Z3091⟩⟩,⟨⟨Z1140,Z4326,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5310,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2668,(R (R Z6531 u28 28) u64 64),Z2668,Z2668⟩,⟨Z3303,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3308,(R (R Z7647 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),Z4336,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,Z5341,Z1943,Z1943⟩,⟨Z2673,Z6542,Z2673,Z2673⟩⟩,⟨⟨Z183,Z3572,(R (R Z7747 u64 64) u104 104),Z183⟩,⟨Z1390,Z4586,Z1390,Z1390⟩,⟨Z2189,Z5549,Z2189,Z2189⟩,⟨Z2828,(R Z6830 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3800,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z5750,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2999,(R (R (R Z7095 u24 24) u83 83) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z906,(R (R Z4167 u14 14) u78 78),Z906,Z906⟩,⟨Z1761,(R (R Z5182 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6074,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3096,(R Z7372 u104 104),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3331,(R (R Z7669 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z1199 u83 83) u88 88),Z4384,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u103 Z2019 103),Z5379,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,(R Z6604 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3620,(R Z7797 u104 104),(R (R Z271 u8 8) u14 14)⟩,⟨Z1446,Z4678,Z1446,Z1446⟩,⟨Z2231,Z5605,Z2231,Z2231⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6857 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z3857,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5807,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3026,(R (R Z7228 u24 24) u88 88),Z3026,Z3026⟩⟩,⟨⟨Z934,(R (R Z4187 u14 14) u78 78),Z934,Z934⟩,⟨Z1819,Z5216,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7507 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R Z7690 u28 28),(R u65 Z66 65)⟩,⟨Z1327,Z4454,Z1327,Z1327⟩,⟨(R (R Z2052 u8 8) u39 39),Z5416,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z329 72),Z3677,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1473 29),Z4716,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2261 12),Z5669,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2934 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3881,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5129 u14 14) u78 78),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5872,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3046,(R (R Z7271 u64 64) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z4231,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1835,Z5253,Z1835,Z1835⟩,⟨(R u49 Z2590 49),(R (R (R Z6450 u24 24) u28 28) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3232 u64 64),Z7553,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3501,(R (R Z7717 u28 28) u64 64),(R u1 Z103 1)⟩,⟨Z1355,Z4516,Z1355,Z1355⟩,⟨(R u106 Z2171 106),Z5499,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2786,Z6770,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3759,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5069 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z5705,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2975 106),(R Z7014 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4138 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5151 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6000 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3079,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3079,Z3079⟩⟩,⟨⟨Z1095,Z4274,Z1095,Z1095⟩,⟨(R Z1866 u104 104),Z5298,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2651,(R (R Z6480 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3292,(R Z7595 u83 83),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3312,(R (R Z7654 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1160,Z4354,Z1160,Z1160⟩,⟨Z1957,Z5357,Z1957,Z1957⟩,⟨Z2677,(R Z6568 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R Z7758 u64 64),(R u65 Z221 65)⟩,⟨Z1402,Z4600,Z1402,Z1402⟩,⟨Z2210,Z5558,Z2210,Z2210⟩,⟨(R u103 Z2832 103),(R (R Z6838 u28 28) u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z516 12),Z3823,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1553,(R (R Z5097 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z5774,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3004,(R (R Z7111 u24 24) u88 88),Z3004,Z3004⟩⟩,⟨⟨Z921,(R (R Z4171 u14 14) u78 78),Z921,Z921⟩,⟨(R Z1788 u39 39),(R (R Z5186 u14 14) u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3100,(R Z7387 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R (R Z7675 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u29 Z1267 29),Z4406,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2023 103),Z5386,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2748,(R Z6616 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z286 72),Z3637,(R (R Z7811 u64 64) u104 104),(R u72 Z286 72)⟩,⟨Z1454,Z4684,Z1454,Z1454⟩,⟨Z2238,Z5622,Z2238,Z2238⟩,⟨Z2877,Z6863,Z2877,Z2877⟩⟩,⟨⟨(R Z563 u76 76),Z3861,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),Z5813,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3031,(R (R Z7232 u24 24) u88 88),Z3031,Z3031⟩⟩,⟨⟨Z960,Z4196,Z960,Z960⟩,⟨Z1823,Z5223,Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3181 u64 64),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R Z7698 u28 28),(R u65 Z70 65)⟩,⟨Z1335,Z4470,Z1335,Z1335⟩,⟨(R Z2056 u8 8),Z5450,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2774,Z6692,Z2774,Z2774⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3696,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1478 29),Z4726,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u106 Z2270 106),Z5676,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2950,(R (R Z6980 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨(R Z745 u16 16),Z3885,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u80 Z1644 80),(R (R Z5135 u14 14) u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5942,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3050,(R Z7307 u83 83),Z3050,Z3050⟩⟩,⟨⟨(R Z1041 u88 88),Z4240,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1839,Z5259,Z1839,Z1839⟩,⟨(R u113 Z2604 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3237,(R (R (R (R Z7570 u24 24) u83 83) u88 88) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,(R (R Z7726 u28 28) u64 64),(R u65 Z118 65)⟩,⟨Z1359,Z4546,Z1359,Z1359⟩,⟨(R u106 Z2176 106),Z5505,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2796,Z6800,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z420 1),Z3763,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),(R (R Z5074 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z5714,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2982 106),(R Z7026 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z830,(R (R Z4144 u14 14) u78 78),Z830,Z830⟩,⟨Z1735,(R (R Z5155 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z6008,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3083,(R (R Z7341 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R Z1119 u24 24),Z4280,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u104 104),Z5302,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2661,(R (R Z6488 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3296,(R (R (R (R Z7635 u24 24) u28 28) u88 88) u104 104),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3316,(R (R (R Z7660 u24 24) u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z1167,Z4364,Z1167,Z1167⟩,⟨Z1969,Z5364,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6576,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R Z7771 u104 104),(R u65 Z233 65)⟩,⟨Z1409,Z4608,Z1409,Z1409⟩,⟨Z2214,Z5580,Z2214,Z2214⟩,⟨Z2841,Z6842,Z2841,Z2841⟩⟩,⟨⟨Z531,Z3830,Z531,Z531⟩,⟨(R u29 Z1557 29),(R (R Z5101 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z5783,Z2329,Z2329⟩,⟨Z3009,(R Z7145 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z926,(R (R Z4176 u14 14) u78 78),Z926,Z926⟩,⟨(R u103 Z1797 103),(R (R Z5190 u14 14) u78 78),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2529 49),(R Z6182 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3104,(R Z7495 u83 83),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z4416,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5403,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2752,Z6630,Z2752,Z2752⟩⟩,⟨⟨Z300,Z3644,(R Z7836 u64 64),Z300⟩,⟨(R Z1463 u76 76),Z4692,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2242,Z5645,Z2242,Z2242⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6877 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z574 12),Z3873,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1595 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z5854,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3035,(R (R Z7247 u28 28) u64 64),Z3035,Z3035⟩⟩,⟨⟨Z993,Z4206,Z993,Z993⟩,⟨Z1827,Z5231,Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6396,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3197,Z7524,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R (R Z7705 u28 28) u104 104),(R u1 Z89 1)⟩,⟨Z1344,Z4490,Z1344,Z1344⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5464,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2778,Z6739,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z341 103),Z3722,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1486 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2276,Z5693,Z2276,Z2276⟩,⟨Z2964,Z6992,Z2964,Z2964⟩⟩,⟨⟨Z750,(R (R Z4123 u14 14) u78 78),Z750,Z750⟩,⟨(R Z1654 u88 88),(R (R Z5139 u14 14) u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2468 80),Z5976,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3055,Z7316,Z3055,Z3055⟩⟩,⟨⟨(R u29 Z1051 29),Z4246,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1852,Z5273,Z1852,Z1852⟩,⟨(R Z2626 u83 83),(R (R (R Z6464 u24 24) u88 88) u104 104),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3245,(R (R (R Z7574 u24 24) u83 83) u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3531,Z7734,(R Z139 u83 83)⟩,⟨Z1378,Z4556,Z1378,Z1378⟩,⟨(R u106 Z2180 106),Z5522,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2817,(R (R (R Z6818 u24 24) u28 28) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),(R (R Z5082 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2312 45),Z5722,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u106 Z2986 106),(R (R Z7083 u24 24) u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4150 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,(R (R Z5161 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u113 Z2511 113),Z6036,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3087,(R Z7346 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z1131,Z4314,Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z5307,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2665,(R Z6500 u28 28),Z2665,Z2665⟩,⟨Z3300,(R (R (R Z7639 u24 24) u28 28) u88 88),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3320,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1195 u83 83) u88 88),Z4376,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z1975,Z5373,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z6598 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z266,Z3616,Z7777,Z266⟩,⟨Z1440,Z4616,Z1440,Z1440⟩,⟨Z2222,Z5584,Z2222,Z2222⟩,⟨(R Z2861 u64 64),Z6850,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z555,Z3848,Z555,Z555⟩,⟨(R u29 Z1567 29),(R (R Z5105 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5787,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3017,(R Z7180 u104 104),Z3017,Z3017⟩⟩,⟨⟨Z930,(R (R Z4182 u14 14) u78 78),Z930,Z930⟩,⟨(R u103 Z1808 103),Z5203,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),Z6216,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7503 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u65 Z62 65)⟩,⟨Z1304,Z4430,Z1304,Z1304⟩,⟨Z2042,Z5408,Z2042,Z2042⟩,⟨Z2763,(R Z6652 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3651,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),Z4702,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2251 12),Z5657,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2895 49),Z6949,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3877,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5125 u14 14) u78 78),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5867,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3042,Z7260,Z3042,Z3042⟩⟩,⟨⟨Z1029,Z4216,Z1029,Z1029⟩,⟨Z1831,Z5243,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z6422 u83 83),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3207,Z7532,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u1 Z99 1)⟩,⟨Z1348,Z4498,Z1348,Z1348⟩,⟨(R u106 Z2164 106),Z5478,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2782,(R Z6756 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u103 Z346 103),Z3733,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1490 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2285,Z5701,Z2285,Z2285⟩,⟨(R Z2970 u42 42),Z7003,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4132 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5145 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2477 80),Z5990,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7323 u83 83),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4254,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z5281,Z1859,Z1859⟩,⟨Z2647,(R (R Z6472 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3260,(R (R Z7579 u28 28) u83 83),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3559,(R Z7741 u104 104),(R u72 Z173 72)⟩,⟨(R Z1383 u28 28),Z4576,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2185 106),Z5538,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u103 Z2821 103),(R (R Z6822 u24 24) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z462 12),Z3794,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1509 29),(R (R Z5087 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z5740,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,Z7089,Z2990,Z2990⟩⟩,⟨⟨Z883,(R (R Z4155 u14 14) u78 78),Z883,Z883⟩,⟨Z1754,(R (R Z5178 u14 14) u78 78),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3092,(R (R Z7352 u28 28) u64 64),Z3092,Z3092⟩⟩,⟨⟨Z1141,Z4328,Z1141,Z1141⟩,⟨Z1924,Z5312,Z1924,Z1924⟩,⟨Z2669,Z6534,Z2669,Z2669⟩,⟨Z3304,(R (R Z7643 u24 24) u88 88),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3309,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z1146,Z4346,Z1146,Z1146⟩,⟨Z1945,Z5347,Z1945,Z1945⟩,⟨Z2674,Z6544,Z2674,Z2674⟩⟩,⟨⟨(R u72 Z186 72),Z3574,Z7748,(R u72 Z186 72)⟩,⟨Z1392,Z4588,Z1392,Z1392⟩,⟨Z2197,Z5554,Z2197,Z2197⟩,⟨(R u103 Z2829 103),(R (R Z6831 u28 28) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z512,Z3801,Z512,Z512⟩,⟨(R u93 Z1533 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),Z5758,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3000,(R (R (R Z7107 u24 24) u28 28) u88 88),Z3000,Z3000⟩⟩,⟨⟨Z907,(R (R Z4168 u14 14) u78 78),Z907,Z907⟩,⟨Z1765,(R (R Z5183 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6080,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3097,(R (R Z7376 u64 64) u104 104),Z3097,Z3097⟩⟩⟩,⟨⟨⟨Z35,Z3333,(R (R (R Z7672 u24 24) u64 64) u88 88),Z35⟩,⟨(R Z1200 u83 83),Z4388,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u103 Z2020 103),Z5380,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2736,(R Z6606 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u72 Z276 72),Z3632,(R Z7798 u104 104),(R u72 Z276 72)⟩,⟨Z1448,Z4679,Z1448,Z1448⟩,⟨Z2235,Z5608,Z2235,Z2235⟩,⟨Z2867,(R Z6858 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z560 u76 76),Z3858,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2363 109),Z5809,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3028,(R (R Z7229 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z941,(R (R Z4188 u14 14) u78 78),Z941,Z941⟩,⟨Z1820,Z5218,Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6258,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3158,(R (R Z7508 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R Z7691 u28 28),(R u65 Z67 65)⟩,⟨(R Z1328 u28 28),Z4458,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5428,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2771,(R Z6672 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3689,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1475 29),Z4718,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2262 12),Z5671,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2939 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3882,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1638 80),(R (R Z5132 u14 14) u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),(R (R Z5906 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3047,Z7272,Z3047,Z3047⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z4234,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1836,Z5255,Z1836,Z1836⟩,⟨(R u49 Z2591 49),(R (R (R Z6451 u24 24) u28 28) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3233 u64 64),Z7555,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R Z7720 u28 28),(R u1 Z104 1)⟩,⟨Z1356,Z4520,Z1356,Z1356⟩,⟨(R u106 Z2173 106),Z5500,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2787,(R Z6771 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3760,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1495 93),(R (R Z5070 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2300 45),Z5707,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,(R (R Z7015 u64 64) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4139 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1712,(R (R Z5152 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u49 Z2498 49),Z6002,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3080,(R (R Z7336 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z1114,Z4275,Z1114,Z1114⟩,⟨(R Z1867 u104 104),Z5299,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2652,(R (R Z6482 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3293,(R Z7602 u83 83),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3313,(R (R Z7655 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1161,Z4356,Z1161,Z1161⟩,⟨Z1960,Z5358,Z1960,Z1960⟩,⟨Z2678,(R Z6570 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R Z7762 u64 64),(R u65 Z226 65)⟩,⟨Z1405,Z4601,Z1405,Z1405⟩,⟨Z2211,Z5572,Z2211,Z2211⟩,⟨(R u103 Z2833 103),Z6839,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z518 12),Z3826,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1554 29),(R (R Z5098 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z5776,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z922,(R (R Z4172 u14 14) u78 78),Z922,Z922⟩,⟨Z1789,(R (R Z5187 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R Z6118 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3101,(R (R (R Z7489 u24 24) u83 83) u88 88),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u1 Z39 1)⟩,⟨Z1278,Z4408,Z1278,Z1278⟩,⟨(R (R u103 Z2024 103) u104 104),Z5387,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2749,(R (R Z6625 u64 64) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z289 72),Z3639,(R (R Z7817 u64 64) u104 104),(R u72 Z289 72)⟩,⟨Z1457,Z4686,Z1457,Z1457⟩,⟨Z2239,Z5638,Z2239,Z2239⟩,⟨(R Z2887 u104 104),Z6864,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z564,Z3863,Z564,Z564⟩,⟨(R u93 Z1592 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),Z5814,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3032,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3032,Z3032⟩⟩,⟨⟨Z962,Z4198,Z962,Z962⟩,⟨Z1824,Z5225,Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3182 u64 64),(R Z7519 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R Z7699 u28 28),(R u65 Z71 65)⟩,⟨Z1336,Z4474,Z1336,Z1336⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨Z2775,Z6696,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z334 72),Z3716,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1483 29),Z4730,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2271 106),Z5677,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2953,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R Z746 u16 16),Z3886,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1645,(R (R Z5136 u14 14) u78 78),Z1645,Z1645⟩,⟨(R (R Z2459 u16 16) u64 64),Z5946,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3051,(R (R Z7308 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z1042,Z4242,Z1042,Z1042⟩,⟨Z1846,Z5262,Z1846,Z1846⟩,⟨(R u113 Z2612 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3242,(R (R (R Z7571 u24 24) u83 83) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R Z7730 u28 28),(R u65 Z125 65)⟩,⟨Z1360,Z4550,Z1360,Z1360⟩,⟨(R u106 Z2177 106),Z5508,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2802,(R (R (R Z6806 u24 24) u83 83) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),(R (R Z5076 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2304 45),Z5716,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2983,(R Z7030 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4146 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1736 u42 42),(R (R Z5156 u14 14) u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2508 113),Z6012,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3084,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z1120,Z4294,Z1120,Z1120⟩,⟨Z1871,Z5303,Z1871,Z1871⟩,⟨Z2662,(R (R (R Z6489 u24 24) u64 64) u88 88),Z2662,Z2662⟩,⟨Z3297,(R (R (R Z7636 u24 24) u28 28) u88 88),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),Z4366,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1971 u104 104),Z5367,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2705,Z6578,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R Z7774 u104 104),(R u65 Z239 65)⟩,⟨(R Z1410 u83 83),Z4610,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2217,Z5581,Z2217,Z2217⟩,⟨Z2843,(R Z6847 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z550,Z3842,Z550,Z550⟩,⟨(R u29 Z1564 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z5784,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,(R Z7157 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z927,(R (R Z4178 u14 14) u78 78),Z927,Z927⟩,⟨(R u103 Z1798 103),(R (R Z5191 u14 14) u78 78),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),(R (R Z6186 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3105,(R Z7497 u83 83),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R (R Z7682 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),Z4418,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5404,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2754,Z6632,Z2754,Z2754⟩⟩,⟨⟨Z314,Z3645,Z314,Z314⟩,⟨(R Z1464 u76 76),Z4694,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2248,Z5646,Z2248,Z2248⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6921 u28 28),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z580 12),Z3874,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1604,(R (R Z5122 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u109 Z2409 109),Z5857,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3037,Z7248,Z3037,Z3037⟩⟩,⟨⟨Z999,Z4210,Z999,Z999⟩,⟨Z1828,Z5234,Z1828,Z1828⟩,⟨(R u49 Z2577 49),(R (R (R Z6402 u24 24) u83 83) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3198,Z7527,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R (R Z7706 u28 28) u104 104),(R u1 Z90 1)⟩,⟨Z1345,Z4491,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5472,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,(R (R Z6752 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z342 103),Z3724,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1487 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2279 106),Z5696,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z2967 u42 42),Z6994,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4124 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5142 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2471 80),(R (R Z5982 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3060,Z7317,Z3060,Z3060⟩⟩,⟨⟨(R u29 Z1057 29),Z4250,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1853,Z5274,Z1853,Z1853⟩,⟨Z2628,(R (R Z6466 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3246,(R (R (R Z7575 u24 24) u83 83) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z7735,Z141⟩,⟨Z1380,Z4567,Z1380,Z1380⟩,⟨(R u106 Z2182 106),Z5527,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2818,(R (R Z6819 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),(R (R Z5083 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z5723,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2987,(R Z7084 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4151 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R (R Z5162 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u113 Z2512 113),Z6038,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3088,(R Z7347 u28 28),Z3088,Z3088⟩⟩,⟨⟨Z1138,Z4318,Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z5308,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,(R (R Z6504 u28 28) u104 104),Z2666,Z2666⟩,⟨Z3301,(R (R (R Z7640 u24 24) u28 28) u88 88),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3321,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1196 u83 83) u88 88),Z4378,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R Z1976 u104 104),Z5376,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2719 113),(R Z6599 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3617,(R Z7781 u64 64),(R (R Z268 u8 8) u14 14)⟩,⟨Z1441,Z4618,Z1441,Z1441⟩,⟨Z2223,Z5587,Z2223,Z2223⟩,⟨(R (R Z2862 u24 24) u64 64),Z6853,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z3850,Z556,Z556⟩,⟨(R u29 Z1568 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z5788,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3018,(R (R Z7203 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z931,(R (R Z4183 u14 14) u78 78),Z931,Z931⟩,⟨(R u103 Z1809 103),Z5208,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),(R Z6230 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z1307,Z4434,Z1307,Z1307⟩,⟨Z2044,Z5409,Z2044,Z2044⟩,⟨Z2764,Z6656,Z2764,Z2764⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3652,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1470 29),Z4706,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2252 12),Z5659,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2921 113),Z6953,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3878,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5126 u14 14) u78 78),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2420 109),Z5869,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3043,(R Z7264 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z1030,Z4218,Z1030,Z1030⟩,⟨Z1832,Z5247,Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R Z6428 u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3208,Z7533,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7712 u28 28),(R u1 Z100 1)⟩,⟨Z1349,Z4502,Z1349,Z1349⟩,⟨(R u106 Z2165 106),Z5480,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2783,(R Z6766 u83 83),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z380 72),Z3735,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1491 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u76 76),Z5702,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2971 u42 42),Z7004,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4134 u14 14) u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5146 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2480 80),Z5992,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7332 u24 24) u28 28) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4258,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5282,Z1860,Z1860⟩,⟨Z2648,(R (R Z6474 u24 24) u88 88),Z2648,Z2648⟩,⟨Z3261,(R (R (R Z7580 u28 28) u83 83) u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3563,(R Z7742 u104 104),(R u72 Z174 72)⟩,⟨(R Z1384 u28 28),Z4578,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2186 106),Z5541,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2822,(R (R Z6823 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z473 12),Z3795,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1527 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z5742,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u106 Z2991 106),Z7091,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z894,(R (R Z4156 u14 14) u78 78),Z894,Z894⟩,⟨(R u106 Z1755 106),(R (R Z5179 u14 14) u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2516 113),(R Z6060 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3093,Z7353,Z3093,Z3093⟩⟩,⟨⟨(R Z1142 u88 88),Z4330,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z5316,Z1936,Z1936⟩,⟨Z2670,Z6536,Z2670,Z2670⟩,⟨Z3305,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38998 ok38998)
