import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s37722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 747680004065902600) (lf 57349)) (node (lf 95119098552453) (lf 1144019866924613667) (lf 8560181064089500958776) (lf 95119098552453)) (node (lf 16980123837) (lf 783718699239850024) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 137998641618964) (lf 843811) (lf 843811))) (node (node (lf 1006739467) (lf 3490133) (lf 1108015258624950280) (lf 1006739467)) (node (lf 127555698237604) (lf 702645109585575960) (lf 9003074085033454960744) (lf 127555698237604)) (node (lf 1026937276495052932) (lf 105564659515436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040680) (lf 1130494775464869902) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 86321931657349) (lf 810731500307120152) (lf 7305586274501646270484) (lf 86321931657349)) (node (lf 12148170899) (lf 711654508132024348) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 11677581358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657969263) (lf 882796796832153638) (lf 8657969263) (lf 8657969263))) (node (node (lf 3825410057) (lf 878307491996762156) (lf 7305658340891777351716) (lf 3825410057)) (node (lf 35737953558553) (lf 756691603649003550) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 117660629778496) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513900345131228) (lf 1130533263338471512) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204363) (lf 3211569) (lf 1062939679260966920) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 117653516156995) (lf 9445624786226239815748) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 864783494948585512) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 138001057775624) (lf 1990819) (lf 1990819))) (node (node (lf 11610988683) (lf 3195235) (lf 8707745985290935238668) (lf 11610988683)) (node (lf 59926403915789) (lf 756688307798474776) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 963864885774172204) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 1130504671472320532) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 878288799225069596) (lf 8781541973183208931348) (lf 1237015)) (node (lf 101716973740181) (lf 9297915703657241051164) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 9372080992216517935150) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936101522781798484) (lf 891813891691561016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286299) (lf 1144008871808360492) (lf 8560181053094384680996) (lf 1286299)) (node (lf 106115288703145) (lf 783713204097630238) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 917576) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 1153059508886437992) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 1044936275599491080) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 139646433083459) (lf 9445831951809099235396) (lf 8486322021408760414342)) (node (lf 8657575993) (lf 116559507521576) (lf 8657575993) (lf 8657575993)) (node (lf 16443613413) (lf 138005219033096) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3482023) (lf 7231862345302922264590) (lf 11745222791)) (node (lf 3154436111) (lf 819738702581776408) (lf 3154436111) (lf 3154436111)) (node (lf 12249052438445024641036) (lf 7084369475098456277038) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016824868412175078228012) (lf 1153059503249293332) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118208171548823) (lf 1144000075715338268) (lf 7969741119849947774998) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 9371729701549977747484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 138550545711156) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975260759) (lf 1044942876092203076) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 1144009971319988270) (lf 9445804912619148918820) (lf 1302559)) (node (lf 516123) (lf 864777997390446622) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 139646433361996) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1153052355081388059) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 1062958370958917640) (lf 10134610055)) (node (lf 31338833158153) (lf 139648916504688) (lf 9003083073541012045894) (lf 31338833158153)) (node (lf 1663171) (lf 783720900679024684) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1130512367516958732) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496403) (lf 3539325) (lf 7969885230639977381902) (lf 15944596496403)) (node (lf 4362461229) (lf 1134990677303214104) (lf 4362461229) (lf 4362461229)) (node (lf 7718215763) (lf 95662746697774) (lf 7718215763) (lf 7718215763)) (node (lf 69826438291535) (lf 747687708499165220) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7896026205551422750854) (lf 1144001175226966046) (lf 8560262110191096102934) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 85769423781916) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 9371909859828724056118) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050110474928310) (lf 1044943975603830854) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 303139) (lf 100066497790006) (lf 8781623047872106397734) (lf 303139)) (node (lf 2056363) (lf 10604118046) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 9371909876321398472788) (lf 1826975) (lf 1826975)) (node (lf 3211535) (lf 1062927584632881160) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 972859988789870600) (lf 548871)) (node (lf 125905424130181) (lf 117660831105096) (lf 9445705844422462865464) (lf 125905424130181)) (node (lf 12684992669) (lf 9371729708147047514152) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 137998104625160) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3473751) (lf 1153052355081388040) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 6198817661073102192664) (lf 9445804950002544263272) (lf 90068884478223274941366282)) (node (lf 43435608825863) (lf 94565516771372) (lf 43435608825863) (lf 43435608825863)) (node (lf 13282160193960214593576) (lf 1130512367651176462) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117108257235077) (lf 83567716098072) (lf 7969732111551181389844) (lf 117108257235077)) (node (lf 8929043885775664726162) (lf 711654510547943452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 954858786031042606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8657969257) (lf 1130522264866586662) (lf 8657969257) (lf 8657969257))) (node (node (lf 101715094462613) (lf 107213927055404) (lf 9002758795676143108132) (lf 101715094462613)) (node (lf 35737953443865) (lf 92369580261406) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441764505) (lf 1144019866925006912) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089087) (lf 1130537661385048152) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3375413) (lf 828753594659684360) (lf 1089541)) (node (lf 100617059377319) (lf 1597516) (lf 9002983993249698086980) (lf 100617059377319)) (node (lf 12953575599) (lf 954855485617012776) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 138001997414408) (lf 7852597349) (lf 7852597349))) (node (node (lf 11611119757) (lf 3211625) (lf 9076689873965052117004) (lf 11611119757)) (node (lf 130303739125901) (lf 7822194189957278826520) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 11543642156) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1130512368053829652) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327059) (lf 878297595318222876) (lf 8781623037976501747732) (lf 30238650327059)) (node (lf 103916265447573) (lf 774704903049543708) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 98963563282484) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1130531062167699512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 107214061273134) (lf 9445624768634053771300) (lf 1286173)) (node (lf 7084382990303170461848) (lf 7084360459103108497438) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1826971) (lf 17046683720) (lf 1826971) (lf 1826971)) (node (lf 70927023743041) (lf 1099008061853302892) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 882795696851353733) (lf 3350935) (lf 1107986671322202120) (lf 882795696851353733)) (node (lf 31338833174565) (lf 1135023662652096579) (lf 9002983994349209714758) (lf 31338833174565)) (node (lf 106115624304824) (lf 11275206696) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 698139315498287116) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171597) (lf 3252619) (lf 7231871352502177021966) (lf 1171597)) (node (lf 61026049777679) (lf 7822284261949826400280) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 7822239238048180518958) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554371817700) (lf 882790749182656534) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 100615985488019) (lf 819741998096760862) (lf 7969822184643240591382) (lf 100615985488019)) (node (lf 65424767508503) (lf 819740901605031964) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 9371810780636921724982) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 1062957272454234180) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 855771350710796430) (lf 98966985883700) (lf 7969876236634862157862) (lf 855771350710796430)) (node (lf 1548467) (lf 86866653708318) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 116555749425230) (lf 1810589) (lf 1810589)) (node (lf 3482023) (lf 1153059509691744372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3440973) (lf 1044953867785797640) (lf 13355901063)) (node (lf 7046897705) (lf 16913031292) (lf 8707908156658962727000) (lf 7046897705)) (node (lf 42336097181701) (lf 810742496027377708) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257831) (lf 1130531059214909452) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3441023) (lf 8560262105793049591822) (lf 46731190542357)) (node (lf 7583834159) (lf 963853890657894424) (lf 7583834159) (lf 7583834159)) (node (lf 14295916691) (lf 11677532206) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 891802896575283236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301653) (lf 864783498371137576) (lf 8707908120375079010326) (lf 31337759301653)) (node (lf 135801968418967) (lf 10469621788) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 138550679928886) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 1071965573368102982) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 13087719478) (lf 9445777892120896274470) (lf 1351843)) (node (lf 4362575925) (lf 139648580960286) (lf 4362575925) (lf 4362575925)) (node (lf 1827033) (lf 138552693194836) (lf 1827033) (lf 1827033)) (node (lf 3277077) (lf 675621309442588680) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1098960780235292680) (lf 1138821)) (node (lf 8412526040113757855906) (lf 589891) (lf 9076861034940148318264) (lf 8412526040113757855906)) (node (lf 1564735) (lf 7084369471799921393704) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 137998641561608) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 6789140486433576091660) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 711652309242986520) (lf 9445840980998586548332) (lf 11745452171)) (node (lf 127008023044231) (lf 94565516804140) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542568) (lf 1062927584632987662) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117110136348821) (lf 963853888912908312) (lf 8781397857995132813332) (lf 117110136348821)) (node (lf 64325255864357) (lf 6420223628153316507676) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 117659421818926) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 1130533259983028262) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165338640532) (lf 94568939651116) (lf 8707691955289546227748) (lf 101165338640532)) (node (lf 11511056563710617518104) (lf 7084324430306089467934) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 761939) (lf 622664) (lf 761939) (lf 761939)) (node (lf 115457138711704186097745982) (lf 1130533264412213352) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 1044926379994693640) (lf 4630585349)) (node (lf 127005875314855) (lf 117653516173379) (lf 8781695121958818873412) (lf 127005875314855)) (node (lf 12819292319) (lf 1144006672785145896) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 138004279394312) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863536651) (lf 3342697) (lf 9076842996352382992396) (lf 43433863536651)) (node (lf 846771849111306380) (lf 783709903281045528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532535098123534404) (lf 139649520484396) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 68727060930637) (lf 1062934734143586324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84022336846697872777953286) (lf 85767007789084) (lf 8781713109969049321492) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 7084333436405832597532) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 1135006070465986612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 1130537659237564472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 95665028186147) (lf 9002983975657512042532) (lf 85837127663780156267462668)) (node (lf 864792845495894168) (lf 9371756724247253647390) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056395) (lf 963886874261880908) (lf 2056395) (lf 2056395)) (node (lf 17249067261) (lf 1108015258960576620) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 1044942872669356040) (lf 2617319431)) (node (lf 2751782921) (lf 1135024762163740739) (lf 8781695123058330501190) (lf 2751782921)) (node (lf 140750441922744) (lf 139649252048936) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 738675560435449868) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3187075) (lf 9445480641351349747726) (lf 10134659219)) (node (lf 131403384938639) (lf 963853888912949272) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 9371765740242601426990) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598572) (lf 1130522263792844822) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171532423) (lf 86866653634590) (lf 7969876227838769135638) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 864776895597117468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 100063074943030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323415) (lf 1098986071620747332) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8191210140077751713934) (lf 12080930868) (lf 7969885243834116915238) (lf 8191210140077751713934)) (node (lf 1564851) (lf 86868935426078) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 1144031961552699470) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 972854491231649800) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 1108004263508508680) (lf 40134926082057)) (node (lf 128104447402149) (lf 1144052852273938499) (lf 8781713147352444665944) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 9297969755648862617644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1098963530625744908) (lf 16577781959) (lf 16577781959))) (node (node (lf 83417800140907063963435012) (lf 3178881) (lf 8781695092272004923406) (lf 83417800140907063963435012)) (node (lf 7583834153) (lf 1143997876692451352) (lf 7583834153) (lf 7583834153)) (node (lf 1744981) (lf 963865983540887598) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 1044925283906158628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301641) (lf 107213658914856) (lf 9003074039953478221846) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 10469900316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 12885524544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 1098987168984891462) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 105558217089088) (lf 9445840942515679576102) (lf 1351717)) (node (lf 4094074909) (lf 774711499716657192) (lf 4094074909) (lf 4094074909)) (node (lf 17248788697) (lf 1144031961552912470) (lf 17248788697) (lf 17248788697)) (node (lf 3490077) (lf 882786895388639240) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 882795691481792520) (lf 1138823)) (node (lf 1368103) (lf 139646433034307) (lf 8707755023276515573828) (lf 1368103)) (node (lf 8523358271) (lf 100066832859176) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 137999715434504) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3490139) (lf 9076545758776975998988) (lf 42334217805837)) (node (lf 3020251173) (lf 9297870665461944008728) (lf 3020251173) (lf 3020251173)) (node (lf 1035945575395639430) (lf 94565516820524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1153059502846640142) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 7969876226739257507860) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 7822176177757792567324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237829) (lf 1135002771931398190) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056519836713138) (lf 1130538757541249062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118759605084308) (lf 13087637548) (lf 8707745998485074772004) (lf 118759605084308)) (node (lf 101717107974297) (lf 94568603549726) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 139646433083464) (lf 1827037) (lf 1827037)) (node (lf 140204310388959) (lf 1130537662458789992) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 1153012772662198280) (lf 4630683653)) (node (lf 127005875298439) (lf 639043) (lf 9076861041537218084932) (lf 127005875298439)) (node (lf 17114325151) (lf 92366493564968) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 138004682096648) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593105864873598982) (lf 3309933) (lf 7969669057857863204878) (lf 9961593105864873598982)) (node (lf 8707709974640019669132) (lf 9297942723055982067736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 810743595673223214) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1130534358286712852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834835) (lf 10940022812) (lf 7231862349700968775702) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 9371909858729212428340) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 1130512371275055172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990878240020267148) (lf 11678277678) (lf 8781695104366632828964) (lf 990878240020267148)) (node (lf 499739) (lf 864777994974527518) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 14362001484) (lf 6241820749) (lf 6241820749)) (node (lf 141304291885248) (lf 1130537662861443182) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 1107993268392067080) (lf 4764852231)) (node (lf 57727112241161) (lf 917571) (lf 8781713137456840015942) (lf 57727112241161)) (node (lf 614467) (lf 783720898263105580) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1130504670935449612) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 3416479) (lf 8707745986390446866446) (lf 14161207443)) (node (lf 1071961176664260750) (lf 1143997876692156440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879339945998) (lf 864786793483468846) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826572574767) (lf 1130533258909286422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 10940039198) (lf 7969885235038023893014) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 105563585773596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 12214452278) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365782) (lf 1153029267149291588) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 4362313753) (lf 1135006070465912884) (lf 9002902911963730853926) (lf 4362313753)) (node (lf 1466539) (lf 954849989938020382) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 16912449614) (lf 6375989279) (lf 6375989279)) (node (lf 3391755) (lf 747675606019325960) (lf 3391755) (lf 3391755)))) (node (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 1099005860212703240) (lf 79791760605869319544422404)) (node (lf 1044936279962468516) (lf 6420169582758764707864) (lf 9003083083436616695896) (lf 1044936279962468516)) (node (lf 125358554259650) (lf 9297978762848117375020) (lf 125358554259650) (lf 125358554259650)) (node (lf 1908841) (lf 698139315632504846) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 878288798956634136) (lf 9076861011850404134926) (lf 117108257235091)) (node (lf 1369155863667130408) (lf 6198817663272125448220) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 64327403610181) (lf 1144009971320061998) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 1130534359360454692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825410069) (lf 783720897659125804) (lf 9445804904922567524374) (lf 3825410069)) (node (lf 1515577) (lf 139648446742556) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1144019866924728384) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 1153059506604736582) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88255274378863047984037892) (lf 12886237248) (lf 8707746009480191049784) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 9371720700947792756776) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 16912449648) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 1062930883167813640) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 828744798566531080) (lf 286725)) (node (lf 125905692598437) (lf 5100863555) (lf 9002902921859335503928) (lf 125905692598437)) (node (lf 12685058221) (lf 783718699374067752) (lf 12685058221) (lf 12685058221)) (node (lf 942115) (lf 138003205521435) (lf 942115) (lf 942115))) (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 1153051255569743880) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 702645109988229144) (lf 9076861061328427384936) (lf 3154485291)) (node (lf 1630279) (lf 94563100852268) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 882790748645785614) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339658901) (lf 819744752580083736) (lf 7969669061156398088212) (lf 99516339658901)) (node (lf 16308936883) (lf 711654508266242076) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1135002771931119662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186217) (lf 1130511269750145062) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5972893705) (lf 107213927022636) (lf 7969741127546529169444) (lf 5972893705)) (node (lf 31339772715033) (lf 756691603917439006) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691760790363645214744) (lf 9371909865326282195008) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513900345000124) (lf 1071975465952673819) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1071946878649925640) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7516815427) (lf 8560262135479863541828) (lf 88859811084653856798556166)) (node (lf 8523341871) (lf 105564391079976) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 107762541953032) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3309923) (lf 9076680866765797359628) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 92369177608216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 117659287601196) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 882790749048438804) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650343447) (lf 756694358065217564) (lf 9445624759837960749076) (lf 30238650343447)) (node (lf 134702591025331) (lf 9371702679952213475356) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 100067638165556) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936101522781667380) (lf 1130512370469748792) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1302683) (lf 864786796906020910) (lf 8707755005684329529380) (lf 1302683)) (node (lf 106115288703129) (lf 95668115193886) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 138546787516488) (lf 1827027) (lf 1827027)) (node (lf 2105473) (lf 1071986461069115419) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 1062950674377408520) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 14228414548) (lf 8560262136579375169606) (lf 8486322024707295297670)) (node (lf 1056833) (lf 963862686750916648) (lf 1056833) (lf 1056833)) (node (lf 15906676933) (lf 140747891277832) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745353871) (lf 3195253) (lf 7969732108252646506510) (lf 11745353871)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (node (lf 12249124496039062568972) (lf 819750794525327406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824881924623227781164) (lf 738675561106538518) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 100615582834823) (lf 756694358199435294) (lf 8707610882799672016918) (lf 100615582834823)) (node (lf 1499191) (lf 7084360458003596869660) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 139650057355316) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260727) (lf 1044942873944719428) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2080563215) (lf 1144021519413788718) (lf 9445840941416167948324) (lf 2080563215)) (node (lf 417835) (lf 105563719991326) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 16912449612) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1153059509289091182) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 1071965570347876360) (lf 11208351879)) (node (lf 57728185999397) (lf 139646433361987) (lf 9076870049835984470086) (lf 57728185999397)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 972862741059141644) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004465171) (lf 3359103) (lf 8560181040999756775438) (lf 29139004465171)) (node (lf 7583686701) (lf 1143997876692172824) (lf 7583686701) (lf 7583686701)) (node (lf 5704933395) (lf 954858784151896110) (lf 5704933395) (lf 5704933395)) (node (lf 69826438094895) (lf 828752501791981604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 774711505823563816) (lf 8707836062781040951318) (lf 1253401)) (node (lf 135802102669479) (lf 10469605404) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 12214730806) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 1130531063107223622) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 319523) (lf 107214598438966) (lf 9445705834526858215462) (lf 319523)) (node (lf 2056347) (lf 1134993975838375966) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 14227996756) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 1071934784021839880) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 1044917583901540360) (lf 155659)) (node (lf 99517413499013) (lf 7516782627) (lf 8707908139066776682552) (lf 99517413499013)) (node (lf 16980091053) (lf 810740296735686696) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 85221680726024) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3490135) (lf 1153055653616320520) (lf 11476787339)) (node (lf 11745468587) (lf 6346391613663047041048) (lf 9076870070726705397868) (lf 11745468587)) (node (lf 98531217821735768226848834) (lf 11543314476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638249700) (lf 972862741193359374) (lf 15638249700) (lf 15638249700))) (node (node (lf 117110136316053) (lf 107212584845336) (lf 8707601874500905631764) (lf 117110136316053)) (node (lf 1482805) (lf 86871887822876) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 116559910174766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 1044926383417786406) (lf 1990771) (lf 1990771))) (node (node (lf 119307280507029) (lf 94568939372588) (lf 9445480653445977653284) (lf 119307280507029)) (node (lf 94298575369917379513745432) (lf 9297915704756752678942) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564384921) (lf 138551351017536) (lf 14564384921) (lf 14564384921)) (node (lf 70927023792239) (lf 1130538760896692312) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 872488965) (lf 3391797) (lf 882796790993436680) (lf 872488965)) (node (lf 96218610196615) (lf 138546787221571) (lf 9076770969544670511172) (lf 96218610196615)) (node (lf 12953575583) (lf 92366493515816) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 118757658394632) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907278172292) (lf 3228009) (lf 9445624755439914237964) (lf 774704907278172292)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 1135001672419770412) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722712141) (lf 1130522263658627092) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47830836371475) (lf 864776894858919964) (lf 8781695095570539806740) (lf 47830836371475)) (node (lf 101716973625493) (lf 774704905331245084) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 12080185396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 1062950677531951160) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946329101) (lf 95662746656814) (lf 8560262117887677497380) (lf 1946329101)) (node (lf 864792845495992488) (lf 810734799580200990) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728715) (lf 7516831820) (lf 1728715) (lf 1728715)) (node (lf 70926889525313) (lf 1130537662727225452) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1153022668266995720) (lf 1105927)) (node (lf 22542605918217) (lf 14362632278) (lf 9076770970644182138950) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 1134999473396514856) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1130484879725854732) (lf 15369543845) (lf 15369543845))) (node (node (lf 1163404) (lf 3277175) (lf 7969741115451901263886) (lf 1163404)) (node (lf 131403384971431) (lf 864774698855563288) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 7896026214343152943150) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598572) (lf 1130511268676403222) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171532435) (lf 878307491057238046) (lf 8707691947592964833302) (lf 118208171532435)) (node (lf 30239992635415) (lf 100066027552796) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 963870381587365942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 1130533261996294212) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999886538786652302) (lf 98961281540148) (lf 8707745999584586399782) (lf 999886538786652302)) (node (lf 1548459) (lf 86868935409694) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 14227767374) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 1153059509825962102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 1062968266563715080) (lf 13356032135)) (node (lf 7046766601) (lf 17046986878) (lf 8781695132953935151192) (lf 7046766601)) (node (lf 46734412128261) (lf 7896017206044386557996) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 1062934733606715404) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3473791) (lf 8707836058382994440206) (lf 46732801155093)) (node (lf 4362444841) (lf 117657945423896) (lf 4362444841) (lf 4362444841)) (node (lf 16309215443) (lf 1135002771931070510) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 1130512369127571492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 107213658587176) (lf 8781695096670051434518) (lf 1677910025)) (node (lf 135801968320663) (lf 954848890426392604) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 139650191573046) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 1130534361642156102) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 1135007172595253302) (lf 9003074048749571244070) (lf 1368227)) (node (lf 4362575901) (lf 6420241649148895789096) (lf 4362575901) (lf 4362575901)) (node (lf 17248805081) (lf 139652204838996) (lf 17248805081) (lf 17248805081)) (node (lf 3162391) (lf 738671705165299720) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1153003976569045000) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1597512) (lf 9445795916415010439224) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 819747495990444072) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 85222217662472) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3391835) (lf 7305649320498383061004) (lf 1155085)) (node (lf 15772016811) (lf 7822131139562495524888) (lf 9445840982098098176110) (lf 15772016811)) (node (lf 126458200121538) (lf 11543347244) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638249640) (lf 1062934733740933134) (lf 15638249640) (lf 15638249640))) (node (node (lf 117110136283269) (lf 89620399128600) (lf 9076545763175022510100) (lf 117110136283269)) (node (lf 64325255864341) (lf 7084306414808068325404) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 9298122879135705120814) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 1071947981182058534) (lf 16577880275) (lf 16577880275))) (node (node (lf 118757524684948) (lf 107213927350316) (lf 9445561718239270469668) (lf 118757524684948)) (node (lf 11511056563710483300376) (lf 774706002426953758) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 138546787221576) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 1071984265065775208) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 1062940778772611080) (lf 2483134469)) (node (lf 127004935774343) (lf 10939662414) (lf 9445777908613570691140) (lf 127004935774343)) (node (lf 17114325175) (lf 11274911784) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 129752774836232) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 3178861) (lf 9076861010750892507148) (lf 43433863667727)) (node (lf 1062952877763674276) (lf 7895990173451506008088) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 9372080991117006307372) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1071938082556829716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517438318590189256710) (lf 85767142006812) (lf 9076861015148939018260) (lf 84023517438318590189256710)) (node (lf 134702859460773) (lf 783712102170083356) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 98963563331636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 1130538758749208632) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 103914386137229) (lf 95668451278894) (lf 9076770951952484466724) (lf 103914386137229)) (node (lf 864792845361676440) (lf 819742001116659742) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1663131) (lf 116555749425228) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 1130538762238869612) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 1062957271447273480) (lf 4764803079)) (node (lf 7046766631) (lf 1144031961552699459) (lf 9003056051943247773766) (lf 7046766631)) (node (lf 140750441906360) (lf 9372080988917983051816) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 747682759690207244) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3219847) (lf 7305793436785970806798) (lf 12013707411)) (node (lf 855780147877691534) (lf 10201137176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879339946054) (lf 864786790799114286) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 138554371768492) (lf 1044920335768289302) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 118209782210711) (lf 963857187447791646) (lf 8560172038198548529174) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 7822284264148849655836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 12214435894) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323383) (lf 1130537660042870852) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080612377) (lf 12080144436) (lf 8560181054193896308774) (lf 2080612377)) (node (lf 1564843) (lf 10603839518) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 917582) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 1062926485121237000) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098481635332) (lf 3408207) (lf 1153040260453302280) (lf 9740061028098481635332)) (node (lf 128105521160359) (lf 5829873772398985314328) (lf 9003074076237361938520) (lf 128105521160359)) (node (lf 97926681115941660810297348) (lf 7084369473998944649260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1130537656284774412) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 3211649) (lf 9003056021156922195982) (lf 83418980840614172431630340)) (node (lf 1369129474180087848) (lf 138548666662936) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 64327135158341) (lf 95665028431918) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654017663150) (lf 1130531060825522212) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 48929945346057) (lf 11275624488) (lf 9076861016248450646038) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 1134992876326748188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 954868679756595264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 1130537660177088582) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 105558351306816) (lf 7305793459875714990136) (lf 29140078370853)) (node (lf 8389107765) (lf 774711499985092648) (lf 8389107765) (lf 8389107765)) (node (lf 2105565) (lf 138552827412566) (lf 2105565) (lf 2105565)) (node (lf 3522845) (lf 891794094777597960) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 891802890870751240) (lf 1204359)) (node (lf 30239724216359) (lf 139651063988296) (lf 8781541999571487998020) (lf 30239724216359)) (node (lf 4228309039) (lf 864783492264230952) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 91269867290632) (lf 1925315) (lf 1925315))) (node (node (lf 9887652997285959254020) (lf 3318163) (lf 8707691942095406694412) (lf 9887652997285959254020)) (node (lf 3020201997) (lf 6420223625954293252120) (lf 3020201997) (lf 3020201997)) (node (lf 1035945575395639430) (lf 11543363628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 698140415546802196) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 1134990677303123992) (lf 8707745989688981749780) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 7895963154052764991516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007239381) (lf 1144009971320356910) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 1153059504457252902) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 1135001675037114412) (lf 9002893903664964468772) (lf 237595)) (node (lf 106115288719529) (lf 9297933719155262193694) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 116555749425224) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 1108013062084804712) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 882806686598234120) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1597518) (lf 9445795923012080205892) (lf 6715398561535624495238)) (node (lf 9371810785588483047582) (lf 11274928168) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443580645) (lf 134150821412872) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 3342701) (lf 8707538820807587446798) (lf 10671480971)) (node (lf 1062952877763625100) (lf 9371729699350954491928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128656485138570) (lf 7822230230848925761582) (lf 128656485138570) (lf 128656485138570)) (node (lf 110016824881924623630630988) (lf 1098963531162615828) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118207768879251) (lf 10469531676) (lf 7969732112650693017622) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 783712104586002460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 12080513076) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298262528114529304756) (lf 972885282054144068) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990895282651873428) (lf 11677491246) (lf 9003056033251550101540) (lf 990895282651873428)) (node (lf 1007677) (lf 864777995108745246) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 1144031961552699468) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 1108016358136594459) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 1153029265336860680) (lf 2617434119)) (node (lf 3825541157) (lf 1597552) (lf 9003074066341757288518) (lf 3825541157)) (node (lf 680003) (lf 783720898397323308) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 882790748511567884) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161436819) (lf 3441021) (lf 8781532962685419290638) (lf 14161436819)) (node (lf 1071961176664227982) (lf 954846689524039704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879339913230) (lf 105564793733166) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856700463) (lf 1130534358420930582) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551489900690) (lf 10603749406) (lf 8560181045397803286550) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 954848888547246108) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 954863184077553718) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365750) (lf 1153059506470518852) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1297071879068287000) (lf 100066497462326) (lf 9445624769733565399078) (lf 1297071879068287000)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 17046683726) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 882783596853706760) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152083657170950) (lf 3391829) (lf 1153049056546455560) (lf 9740205152083657170950)) (node (lf 127554691580068) (lf 6641530511643681980440) (lf 9076870059731589120088) (lf 127554691580068)) (node (lf 116561454579844) (lf 864785691555921964) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731139051561) (lf 698140415144149006) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516339626131) (lf 756688302966595608) (lf 9076870019049658892302) (lf 99516339626131)) (node (lf 1466419) (lf 6420178592157042720796) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 954858784151945262) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211053) (lf 1107975678689460260) (lf 7584211053) (lf 7584211053))) (node (node (lf 5972893717) (lf 878297596391964716) (lf 9445840933719586553878) (lf 5972893717)) (node (lf 35737953558581) (lf 6346436652957855711262) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 954868681635692608) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852565098911132447113276) (lf 1044953871208480856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 12885450816) (lf 9002893914660080746552) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 6715398561528040243240) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 17046683760) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 1071938082556772360) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 882787994900283400) (lf 90119)) (node (lf 99517145063557) (lf 13086851144) (lf 9076689898154307928120) (lf 99517145063557)) (node (lf 12685058205) (lf 783718701655769128) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 138005084799003) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3408215) (lf 1099009158747635720) (lf 9597722763)) (node (lf 3020251147) (lf 7895909108658213191704) (lf 9445795942803289505896) (lf 3020251147)) (node (lf 47834058006599) (lf 954857684640268332) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 1130511268139532302) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525703317) (lf 819738699561877528) (lf 8707538824106122330132) (lf 117108525703317)) (node (lf 12282388627) (lf 7822131141761518780444) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1144009971320078382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 891803996086911014) (lf 7584194665) (lf 7584194665))) (node (node (lf 5973155865) (lf 94563100622883) (lf 8560036937906308562980) (lf 5973155865)) (node (lf 35737953542169) (lf 756691604051656734) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549287205720621080) (lf 12885819456) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 9445872513899808129212) (lf 1071975468972752984) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3309873) (lf 1098968476816801800) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 13087146060) (lf 8707836088069808390212) (lf 88859811120682653817520134)) (node (lf 8523341855) (lf 9371810772940340330536) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 138001863180296) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3342691) (lf 7969885229540465754124) (lf 10537246853)) (node (lf 95119232770189) (lf 774702703623634968) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 9298122878036193493036) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1130511268542185492) (lf 15772246187) (lf 15772246187))) (node (node (lf 47830836387863) (lf 774704902311346204) (lf 8560262109091584475156) (lf 47830836387863)) (node (lf 134702322573477) (lf 6641602571436743295004) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 7822284277342989189172) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 1130522266074546232) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269907) (lf 95662612267043) (lf 8781541981979301953572) (lf 1269907)) (node (lf 101716973658265) (lf 9297942726354516951070) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827019) (lf 139646433361992) (lf 1827019) (lf 1827019)) (node (lf 70927023841393) (lf 1071986464089030764) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 1071957873766367240) (lf 13221666949)) (node (lf 1384489) (lf 14227767363) (lf 8707836089169320017990) (lf 1384489)) (node (lf 141300197744825) (lf 117659019165736) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 140754333728776) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3277173) (lf 8560027918612425900046) (lf 96217938911367)) (node (lf 7449468943) (lf 864774696171208728) (lf 7449468943) (lf 7449468943)) (node (lf 12249124504285601153036) (lf 819750794793762862) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 1130494776001740822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879239) (lf 878296495940796446) (lf 9445480645749396258838) (lf 118207768879239)) (node (lf 31339772698647) (lf 98966515908636) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 105565330604086) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 1130531062973005892) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 86441664369572064459407374) (lf 819754099167117364) (lf 8560118003799113007142) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 86868935376926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810645) (lf 17046683724) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 1130538762775740532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 1098987168514752520) (lf 13355835527)) (node (lf 57727112224777) (lf 16912769148) (lf 9445804931310846591046) (lf 57727112224777)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1130522263121756172) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190509587) (lf 3383707) (lf 9002902898769591320590) (lf 46731190509587)) (node (lf 4362461225) (lf 116558433779736) (lf 4362461225) (lf 4362461225)) (node (lf 14430150867) (lf 963865983540854830) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834670) (lf 882795697320525860) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1677910037) (lf 783718705078321192) (lf 8781623039076013375510) (lf 1677910037)) (node (lf 135802102669463) (lf 1134992876326453276) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1135007169977909302) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1062958374113345606) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 12215148598) (lf 8707908129171172032550) (lf 352291)) (node (lf 9224227824150015983770) (lf 1144001175227334686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1135023662652325972) (lf 14967038111) (lf 14967038111)) (node (lf 3260687) (lf 1098956382188716040) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 1062931982679457800) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 13087146056) (lf 9445777902016500924472) (lf 125906229502117)) (node (lf 16980091037) (lf 7822230227550390878248) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 137998238859272) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3178841) (lf 8707529812508821061644) (lf 13624270987)) (node (lf 11611234443) (lf 6420178589958019465240) (lf 9445804952201567518828) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 954857684640301100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542568) (lf 1044920335231418382) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626117) (lf 83567984533528) (lf 8781388850795878055956) (lf 99516339626117)) (node (lf 64324987412517) (lf 9297870667660967264284) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 9371900848231422787630) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 1130531060959739942) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007063) (lf 107213927071788) (lf 7231952429390097743908) (lf 119309428007063)) (node (lf 11511056563710617616424) (lf 6420241643651337650206) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14564368537) (lf 139650862661696) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 1153059507812696152) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 891803990382395400) (lf 1409359877)) (node (lf 127005338443943) (lf 138551552344140) (lf 9445705851019532632132) (lf 127005338443943)) (node (lf 17114341567) (lf 11274879016) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 138003205521416) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3260777) (lf 8707836057283482812428) (lf 1171471)) (node (lf 130303739076749) (lf 9297933715856727310360) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1144008871808729132) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 1044920335634071572) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47832446984211) (lf 878307490923020316) (lf 9076843000750429503508) (lf 47832446984211)) (node (lf 134702591025317) (lf 94568469331996) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 98963563315252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 1071957876786708536) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4093878285) (lf 107214061289518) (lf 8707836070477622345764) (lf 4093878285)) (node (lf 864792845495992472) (lf 98966650126366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 639052) (lf 2056403) (lf 2056403)) (node (lf 14167680482238421401664) (lf 1108015258624950299) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 891820483057057800) (lf 1006706695)) (node (lf 57727112241189) (lf 14362001475) (lf 9445705852119044259910) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 1144006672785473576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 698140415009931276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3342711) (lf 8560036925811680657422) (lf 1204243)) (node (lf 131403384971407) (lf 105563317338136) (lf 131403384971407) (lf 131403384971407)) (node (lf 61029271330887) (lf 819750797209681966) (lf 61029271330887) (lf 61029271330887)) (node (lf 130307833233580) (lf 891797948437413910) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118209782145171) (lf 86866250981406) (lf 8781478923887937257494) (lf 118209782145171)) (node (lf 34638307581975) (lf 864776895194464284) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 100063074910262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310421719) (lf 1071964473856475204) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 999903581552459926) (lf 963869287243235380) (lf 9002893904764476096550) (lf 999903581552459926)) (node (lf 1548443) (lf 10603823134) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 117655261069390) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 882782497342062600) (lf 3178761) (lf 3178761)))) (node (node (node (lf 891803995751956615) (lf 3490125) (lf 1071975465952673800) (lf 891803995751956615)) (node (lf 57728185999369) (lf 17046683715) (lf 9076843038133824847960) (lf 57728185999369)) (node (lf 97926681115943860034904130) (lf 810742498443296812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 1071941932861472780) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 3506559) (lf 8781623034677966864398) (lf 29139004465157)) (node (lf 7583670313) (lf 9298122867041077215256) (lf 7583670313) (lf 7583670313)) (node (lf 14430134419) (lf 1144009971320029230) (lf 14430134419) (lf 14430134419)) (node (lf 139654017663206) (lf 972867689868099620) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3825410071) (lf 92366493253667) (lf 9076843001849941131286) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 116558702215196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 12885491776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 1098987168514752539) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 1144014371850010678) (lf 9076861025044543668262) (lf 1400995)) (node (lf 8389140541) (lf 6641602578033813061672) (lf 8389140541) (lf 8389140541)) (node (lf 2105567) (lf 14362214486) (lf 2105567) (lf 2105567)) (node (lf 3277079) (lf 747678904554258440) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 747687700647411720) (lf 1335429)) (node (lf 8412526037914533249156) (lf 138546787188803) (lf 7969885260326791331908) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 7896026211044618059816) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 137998775795720) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3440987) (lf 7969732107153134878732) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 711652311524687896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117661100425350) (lf 1144008871808434220) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638233256) (lf 1071941932995690510) (lf 15638233256) (lf 15638233256))) (node (node (lf 6641530511650192507012) (lf 10939990040) (lf 7969822183543728963604) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 756690504405811228) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 9371909855430677545006) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 1130534359494672422) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 11544059948) (lf 7305793448880598712356) (lf 972878684850667668)) (node (lf 106115288719541) (lf 7895981169550786134046) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 7516831816) (lf 680011) (lf 680011)) (node (lf 141304358953199) (lf 1130534363923857512) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1071947978161569800) (lf 4630618117)) (node (lf 100617059360903) (lf 7516831811) (lf 8781713136357328388164) (lf 100617059360903)) (node (lf 12819226783) (lf 1134999473396219944) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 138004547862536) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879698046982) (lf 3195245) (lf 6124994650483552600078) (lf 9961448981879698046982)) (node (lf 1062944631225090188) (lf 783709905562746904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 810743595270570030) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 1071941933398343700) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517546404981246148614) (lf 963856087936163868) (lf 9003083046053221351444) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 783712102304301084) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 12080234548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 1153059505665212472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121506572181645) (lf 95665028358190) (lf 9445705833427346587684) (lf 121506572181645)) (node (lf 516157) (lf 100066161770526) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 14227767372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 1153059509154873452) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 1071964470836232200) (lf 1543626759)) (node (lf 31338833174537) (lf 917539) (lf 9076843028238220197958) (lf 31338833174537)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1130494775330652172) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3375485) (lf 7969876223440722624526) (lf 14161191059)) (node (lf 1071961176664260774) (lf 83570400526360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322848423038629232654) (lf 864786791201767470) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1957999) (lf 1130531059885998102) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145159) (lf 89620801781790) (lf 8707745990788493377558) (lf 118209782145159)) (node (lf 93696104730989123407855638) (lf 7896071240443822080028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 963870381587415094) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 1107993270875504708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 4362330141) (lf 13087703092) (lf 8707755006783841157158) (lf 4362330141)) (node (lf 1564827) (lf 1134993975838097438) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 138546787516494) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 1098955282677071880) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143286557491204) (lf 3457359) (lf 1062977062656868360) (lf 9740205143286557491204)) (node (lf 128105521160357) (lf 6198808653873847435288) (lf 9076861052532334362712) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 819749697698054188) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1130538755796418572) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657363) (lf 702645109250031640) (lf 9445777878926756741134) (lf 86321931657363)) (node (lf 1369155862459154472) (lf 139648178307096) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 46734814781461) (lf 11677564974) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654017630382) (lf 1062939682415673380) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 48932092846103) (lf 783720896249823267) (lf 9445795897723312766998) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 1144000075715706908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 105560633098304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558125) (lf 1130538759688732742) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88253503491431971867082756) (lf 105564055928896) (lf 7969876246530466807864) (lf 88253503491431971867082756)) (node (lf 4094009373) (lf 774711502401011752) (lf 4094009373) (lf 4094009373)) (node (lf 2105561) (lf 139652339056726) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 972858889278226440) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 972867685371379720) (lf 1335431)) (node (lf 30239321546759) (lf 5235114051) (lf 9002902928456405270596) (lf 30239321546759)) (node (lf 4228309023) (lf 864783492532666408) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 137999849668616) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 9002839847275296391180) (lf 9887797121270128132100)) (node (lf 7315234853) (lf 7084306412609045069848) (lf 7315234853) (lf 7315234853)) (node (lf 48933166964805) (lf 954857686519414828) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 738675560972320788) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 1143997876692082712) (lf 7969885233938512265236) (lf 7822230220957683957892)) (node (lf 93091568025198314593222676) (lf 756690506821730332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237781) (lf 138550143057966) (lf 121510599237781) (lf 121510599237781)) (node (lf 64329148440629) (lf 882806692436803640) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 253979) (lf 1135014320024813612) (lf 9445615761434799013924) (lf 253979)) (node (lf 106115288719513) (lf 7084333437505344225310) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 14227767368) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 1130538761970434152) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 891813885987192840) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 138546787237955) (lf 9003083072441500418116) (lf 8486322024707362447522)) (node (lf 1581121) (lf 1134999473396236328) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 138005084798984) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222795) (lf 3162479) (lf 8781325797102559870990) (lf 11745222795)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 810743597954924590) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 1130537656821645332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87421443301511) (lf 13087506460) (lf 8560027923010472411158) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 95667980976156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 1135006070466281524) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041811574325428) (lf 1130522266879852612) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990895282651873420) (lf 1135002771931029550) (lf 9445777891021384646692) (lf 990895282651873420)) (node (lf 516147) (lf 7822284265248361283614) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 917580) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 1108016360619688046) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 972886377069330440) (lf 4764917767)) (node (lf 2751766537) (lf 138546787516483) (lf 9076861042636729712710) (lf 2751766537)) (node (lf 1614019) (lf 7822203208151649861676) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1130511268005314572) (lf 7986798663) (lf 7986798663))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 9002893891570336563214) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 83570400542744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9371810776238875213870) (lf 1728595) (lf 1728595)) (node (lf 69826438324303) (lf 1130538756467507222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7896026202252887867526) (lf 13087522846) (lf 8707754997987748134934) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 85769423749148) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 963870383332311094) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 972886381565771846) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 158331687895064) (lf 100060390514742) (lf 8560262118987189125158) (lf 158331687895064)) (node (lf 2056371) (lf 963857189192777758) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1144052852273938510) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 972855590743293960) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083657170948) (lf 3424597) (lf 1071986461069115400) (lf 9740205152083657170948)) (node (lf 1044936279962468516) (lf 6715317487938654404632) (lf 9445804941206451241048) (lf 1044936279962468516)) (node (lf 125357547602052) (lf 7822284272944942678060) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129453998121) (lf 738675560569667598) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670547) (lf 756688304778575896) (lf 9445804900524521013262) (lf 117108525670547)) (node (lf 3691421747) (lf 7084261378811794538524) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 963865983540903982) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202601) (lf 1153059504323035172) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 6789149506826970382372) (lf 31337759285257)) (node (lf 31339772813353) (lf 6420223629252828135454) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603545) (lf 116561118134336) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719085) (lf 1130531064315183192) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 13087801408) (lf 9445615772429915291704) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7084333443002902364200) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 1144052852273938544) (lf 942181) (lf 942181)) (node (lf 3244321) (lf 1153002877057400840) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 891795194289242120) (lf 155655)) (node (lf 125906229469349) (lf 117653516124227) (lf 9445624779629170049080) (lf 125906229469349)) (node (lf 16980091061) (lf 95668786282536) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 85221546491912) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3424599) (lf 1108016358136594440) (lf 11476770955)) (node (lf 3154468875) (lf 85772107743256) (lf 9076870068527682142312) (lf 3154468875)) (node (lf 56630151028807) (lf 963864884029227052) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282160193960348811304) (lf 891797947900542990) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 99516071190661) (lf 878307490654584856) (lf 9445408587055846572052) (lf 99516071190661)) (node (lf 16308953267) (lf 7895918118056491204636) (lf 16308953267) (lf 16308953267)) (node (lf 102762974708232082422267924) (lf 7896161322331974303790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8657969261) (lf 1130512369261789222) (lf 8657969261) (lf 8657969261))) (node (node (lf 48932092846089) (lf 94568939356204) (lf 8707610890496253411364) (lf 48932092846089)) (node (lf 31339638497305) (lf 756691606333358110) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564384981) (lf 1135012667536048192) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 1130534362850115672) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 1153011673150554120) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 622659) (lf 8781623064364780814404) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 92364211814440) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 108862053597192) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3178857) (lf 8707754992490189996044) (lf 11610988677)) (node (lf 130303739125925) (lf 774702704026288152) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 9371909854331165917228) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 891797948303196180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447000599) (lf 878296495806578716) (lf 8707836061681529323540) (lf 47832447000599)) (node (lf 103916265447589) (lf 774704902915325980) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 105565196386356) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101521842143284) (lf 1044936279022436408) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1269899) (lf 95662612439086) (lf 9002902910864219226148) (lf 1269899)) (node (lf 106115288604825) (lf 9371729702649489375262) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056415) (lf 16912449608) (lf 2056415) (lf 2056415)) (node (lf 70927023841345) (lf 1130534364192292972) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 1098979471933243400) (lf 13221798021)) (node (lf 2751782949) (lf 14228676692) (lf 8781623065464292442182) (lf 2751782949)) (node (lf 141300197728441) (lf 9371909852132142661672) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 698136016963354636) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3162487) (lf 8781388847497343172622) (lf 783713206178758790)) (node (lf 61026049810447) (lf 864774696573861912) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285601103884) (lf 819750794927980590) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590573) (lf 1130504671606538262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 810734798842003486) (lf 7305739397988488773654) (lf 118209782161559)) (node (lf 65424767508519) (lf 7896026204447548293148) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 9298023804341949300790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975162423) (lf 1062957274601717828) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 105014031999119) (lf 98966985867316) (lf 7305793449980110340134) (lf 105014031999119)) (node (lf 1564861) (lf 10603790366) (lf 1564861) (lf 1564861)) (node (lf 2072797) (lf 1144052852273938508) (lf 2072797) (lf 2072797)) (node (lf 3449251) (lf 1153055655428358260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 1153030364848504840) (lf 11208417415)) (node (lf 3825541129) (lf 16912449603) (lf 9445831952908610863174) (lf 3825541129)) (node (lf 46734412161093) (lf 810742495758942252) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1044920335097200652) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3408255) (lf 9445624756539425865742) (lf 29139004497941)) (node (lf 7583686697) (lf 9298113859841822457880) (lf 7583686697) (lf 7583686697)) (node (lf 16309199059) (lf 95665028399150) (lf 16309199059) (lf 16309199059)) (node (lf 110620845065368920025317422) (lf 1130511269615927332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13745439023113) (lf 810740295393411107) (lf 9076770944255903072278) (lf 13745439023113)) (node (lf 100617327796375) (lf 85769423798300) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 1144014369366868022) (lf 135804116164759) (lf 135804116164759)) (node (lf 1024123) (lf 1130533262130511942) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 12214362166) (lf 9003056034351061729318) (lf 417827)) (node (lf 1548349) (lf 138549069316126) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 1144030862041284692) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 1152999578522468360) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1071939182068416520) (lf 1106053)) (node (lf 6641602578041397330052) (lf 1335368) (lf 9003074058645175894072) (lf 6641602578041397330052)) (node (lf 9298023808193998979228) (lf 98967321215016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876131) (lf 85222083428360) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3277145) (lf 7969669056758351577100) (lf 13624500363)) (node (lf 15772000427) (lf 711652308840333336) (lf 9076897092324469669996) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 963864884029259820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 1130531059349127182) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108525670533) (lf 83568118751256) (lf 8707610881700160389140) (lf 117108525670533)) (node (lf 31339638464533) (lf 6346436651858344083484) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 963865985285799982) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 1062940781927301158) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007061) (lf 963864889196724268) (lf 8560118002699601379364) (lf 119309428007061)) (node (lf 11511025036863824265240) (lf 6641602572536254922782) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311374647448) (lf 7516815432) (lf 119311374647448) (lf 119311374647448)) (node (lf 115457138711704186634616894) (lf 1062977065811017832) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 972868784883023880) (lf 2483101701)) (node (lf 100616656707719) (lf 139646433067075) (lf 8707908145663846449220) (lf 100616656707719)) (node (lf 12819292335) (lf 1134999473396187176) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 127553751547912) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789794827) (lf 3309929) (lf 9076770938758344933388) (lf 43432789794827)) (node (lf 130304812884109) (lf 9371720692151699734552) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333745161) (lf 138550008840236) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722662989) (lf 1130531059751780372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832447049751) (lf 85766739353628) (lf 9445777882225291624468) (lf 47832447049751)) (node (lf 134702591025301) (lf 9371720694350722990108) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 12080218164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 1130534360702631992) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6241361933) (lf 963865983540813870) (lf 8781623046772594769956) (lf 6241361933)) (node (lf 833265998702641304) (lf 9297969747952281223198) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728667) (lf 139646433083468) (lf 1728667) (lf 1728667)) (node (lf 1729453183866896448) (lf 1108015261108060268) (lf 1729453183866896448) (lf 1729453183866896448)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 972885277557686280) (lf 1543577607)) (node (lf 3825541159) (lf 14362894422) (lf 8707908146763358076998) (lf 3825541159)) (node (lf 140750441922748) (lf 138549740404776) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3449251) (lf 8707610878401625505806) (lf 1543675923)) (node (lf 131404458746023) (lf 954846689523990552) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 100067235512366) (lf 52232104501263) (lf 52232104501263)) (node (lf 138554371817644) (lf 972862741730230294) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 100615985488007) (lf 86866519416862) (lf 7305793441184017317910) (lf 100615985488007)) (node (lf 65424633159703) (lf 864776895462899740) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 12214403126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421687) (lf 1130534361507938372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 999903581552459918) (lf 963869282075697204) (lf 9445615762534310641702) (lf 999903581552459918)) (node (lf 2056381) (lf 1134993975838081054) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 14362001486) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 891789696731021320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209157) (lf 3539277) (lf 1098997064119549960) (lf 40133852209157)) (node (lf 101716168335525) (lf 17047249022) (lf 9445777919608686968920) (lf 101716168335525)) (node (lf 97926090784102505085681668) (lf 98967589650476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1130534357749841932) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 3539327) (lf 8707908115977032499214) (lf 46732801187861)) (node (lf 7583834157) (lf 10201464856) (lf 7583834157) (lf 7583834157)) (node (lf 8929188018558074372242) (lf 95662746730542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 1130522264732368932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5972893719) (lf 92369916395560) (lf 9445777883324803252246) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 117658213859356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 105558351380544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 1098987171132375110) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 1144014369366499382) (lf 9445804913718660546598) (lf 1466531)) (node (lf 4094074925) (lf 7084324435803647606824) (lf 4094074925) (lf 4094074925)) (node (lf 1810649) (lf 1135024762163953750) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 828743699054886920) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 828752495148040200) (lf 1597573)) (node (lf 8412526040113556504708) (lf 138551552344136) (lf 8560181070686570725444) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 819747498674798632) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 90170355646472) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932933) (lf 3473755) (lf 8707601870102859120652) (lf 42333143932933)) (node (lf 1417261) (lf 86871619387416) (lf 1417261) (lf 1417261)) (node (lf 126457193447558) (lf 963864884029276204) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 1130534357884059662) (lf 1925227) (lf 1925227))) (node (node (lf 7822122132367603810436) (lf 10201096216) (lf 8707691946493453205524) (lf 7822122132367603810436)) (node (lf 93089501971846011145191444) (lf 756690504540028956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 11677859886) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 1130537658029604902) (lf 16309182643) (lf 16309182643))) (node (node (lf 118759605084310) (lf 11543273516) (lf 7969876235535350530084) (lf 118759605084310)) (node (lf 101717107974313) (lf 774706004842872862) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608356753915930) (lf 639048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953151) (lf 1099005862830047336) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 1098969576328445960) (lf 2483200005)) (node (lf 127005875364007) (lf 1335374) (lf 9003074065242245660740) (lf 127005875364007)) (node (lf 17114325167) (lf 1144006672785178664) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 130852286480392) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 7231799294908138962958) (lf 9961593105863866925062)) (node (lf 1062952877763674252) (lf 95667712540696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302214667) (lf 810743595539005486) (lf 5302214667) (lf 5302214667)) (node (lf 68726792429645) (lf 1071938083429924884) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 87421443301523) (lf 89620667564060) (lf 6125057705276382412822) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 7822203199355556839452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 891820488761327684) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 846763051944411276) (lf 107214061568046) (lf 8707908128071660404772) (lf 846763051944411276)) (node (lf 499763) (lf 864777994706092062) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 117655261069388) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 1099009161364930670) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 1098986069003108360) (lf 2617368583)) (node (lf 57728185999399) (lf 1335408) (lf 9445777909713082318918) (lf 57728185999399)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 828747552983023628) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3391869) (lf 8560172033800502018062) (lf 12013723795)) (node (lf 1071952929991475342) (lf 10201169944) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920480632667160590) (lf 7896071250339426730030) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 69826572574799) (lf 1062934734277804054) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6715326495144419672198) (lf 86868935335966) (lf 9002893895968383074326) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 864776897878818844) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 100063074959414) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 1130538759554515012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 4362330137) (lf 1135006073083625524) (lf 8781541983078813581350) (lf 4362330137)) (node (lf 2056383) (lf 1144001175227056158) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 139646433361998) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 738668406630367240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152082650513412) (lf 3539279) (lf 1071984262045827080) (lf 9740205152082650513412)) (node (lf 101166412513444) (lf 6346382606463792283672) (lf 9445795934007196483672) (lf 101166412513444)) (node (lf 125908377182341) (lf 100067101294636) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 1153059502712422412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 8781713106670514438158) (lf 99516071190675)) (node (lf 1369155863667130412) (lf 9372080980121890029592) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 64327135158293) (lf 1135002771931103278) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144045712696983726) (lf 1071946881670430756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677893641) (lf 783720904101576748) (lf 9076870023447705403414) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 138548935098396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 12885540928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 1153030366660919366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274414894044227608610) (lf 105560633008192) (lf 8560172056890246201400) (lf 88255274414894044227608610)) (node (lf 8389107757) (lf 9297933724652820332584) (lf 8389107757) (lf 8389107757)) (node (lf 140752388325592) (lf 9372081014206750490710) (lf 140752388325592) (lf 140752388325592)) (node (lf 3473695) (lf 1044916484389896200) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1044925280483049480) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 116553870311491) (lf 9076689904751377694788) (lf 88858040197222780681601030)) (node (lf 8523341879) (lf 864783492666884136) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 101165472088072) (lf 1990851) (lf 1990851))) (node (node (lf 10537246859) (lf 3162467) (lf 9445561705045130936332) (lf 10537246859)) (node (lf 7315234829) (lf 756688305516773400) (lf 7315234829) (lf 7315234829)) (node (lf 57729259987013) (lf 9298113870836938735660) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1130494775867523092) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 711654507528044572) (lf 8707754996888236507156) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 92369446043676) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 139649654702126) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 1130511270958104632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221195) (lf 1144008874291871788) (lf 7969885242734605287460) (lf 221195)) (node (lf 101717107875993) (lf 783713201815928862) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056413) (lf 14362001480) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 1153049058358591592) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3309881) (lf 972878680487821320) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 139648916504654) (lf 9445804930211334963268) (lf 8486285992611741450374)) (node (lf 532537) (lf 1144006672785195048) (lf 532537) (lf 532537)) (node (lf 15638241445) (lf 135250333057032) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 3285391) (lf 6125057700878335901710) (lf 10671480967)) (node (lf 3154468903) (lf 98966247473176) (lf 3154468903) (lf 3154468903)) (node (lf 12249124504285601153092) (lf 98967723868206) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630434348) (lf 1130538756333289492) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 100615985504407) (lf 1134992876326379548) (lf 7305658333195195957270) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 9297942725255005323292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 1144013269855240244) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 1044942872669356059) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 1144009973803499566) (lf 9076861023945032040484) (lf 8117414155484147122316)) (node (lf 516139) (lf 7896071241543333707806) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 138546787516492) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 1130538762373087342) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 1044943972181000200) (lf 4765048839)) (node (lf 7046766629) (lf 138551552344176) (lf 9445795924111591833670) (lf 7046766629)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 891797947766325260) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 3506557) (lf 9445615749340171108366) (lf 1220629)) (node (lf 3154485289) (lf 10201186328) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 95662612480046) (lf 5839167571) (lf 5839167571)) (node (lf 61030076637231) (lf 1153059503383511062) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7896026205551489900678) (lf 1134993975838007326) (lf 9445624760937472376854) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 10469572636) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 117659958689846) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1130522267014070342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 158333969596440) (lf 107214598111286) (lf 8707836071577133973542) (lf 158333969596440)) (node (lf 1400987) (lf 117658348077086) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 117661971955796) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 1044913185854963720) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138699) (lf 3473749) (lf 1099008059235991560) (lf 1138699)) (node (lf 127555698237606) (lf 7084252369413516525592) (lf 8781713156148537688168) (lf 127555698237606)) (node (lf 1026937276495052932) (lf 864785693971841068) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040712) (lf 747682759824424974) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136283283) (lf 783709901133471768) (lf 6789077440436839301140) (lf 117110136283283)) (node (lf 12282405043) (lf 711654507863588892) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 95665028448302) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 1130504672680280102) (lf 7584211049) (lf 7584211049))) (node (node (lf 48929945329673) (lf 864785697394393132) (lf 7231871364596804927524) (lf 48929945329673)) (node (lf 31339772813337) (lf 7084306415907579953182) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 963875880890449984) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719037) (lf 1062968269717995608) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413531813) (lf 1135012667535679552) (lf 7969885253729721565240) (lf 99517413531813)) (node (lf 12953559197) (lf 783718698971414568) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 139654889193596) (lf 843843) (lf 843843)) (node (lf 3277089) (lf 738672804676943880) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p37722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc2d18574a7cf01ac98d53e58b124f8e2728570a7c313ec23952ab88ba4aaa9efc16b00f14f761a7881295a305cc29d8ad0a7b719742a2848ea7b34f1402993d7915e01e41bac89b0fa90dce1b983d106e904ce02a81c302654d860f093609027078c40953d590221f8e46487e2a7a7004c0078156a7a3003c0ac53cf83c60954111938b00f1204e32b805b0449124e22f84928fdb04d440988bf0fd90d060328496867b0d041e4833ca5eb01ac97a53cd828217942b853cb820a173429753c98aba124a0afc63d0d15056e0af801b02b54f1e0f4803f041d1cf655f83891a4d1cde06881148da71cf430587368d9f1b4c30486ce9037230440d481d909620729e2c6550d094f0e3258216a78314542da53bf8e1e1cd29dec6470e69073e1e683c70bc2073a121c431086a090a9ddc42f06d922c642488b083f3078401982a103f14ee6068811aa76f03440428026a76b4b3c1f2871506111d8638787388ebb1d743098760a58f068c96385b4a75703f49d553b383d619cc12153b188524c2a477c3cb07a6113a423c8ef078a212c42353af86aa23a441ac8cf10694eb633587950eb5120622e8647090217342949294a757173494a53a98eb61d641b5856ea74f0d942b741bd834206f2461c8d311854e963ca86eca74707b41468026a6ff014c9bf53a1868e08929cfc42908914e7615e86f0803b0074311539b8cc2123622b848ca733117423e801109754e5e22b805f091d4e56028805f20c9231640388bf11894e4e17f83e4a7230f341ef82b0a71f07ac3378622a71b078c0b5834f00e608949c5c6f50f994e2606c855709dd4e1e03b88039006234c3e748ab9156208e4648822a70b1a0c11193838dea229a9c0c8d1103d4dfe22b848d26fb01dc9bdc85911a21f329bcc8db10fb233c43e53778c461dbc38985b4a6eb198c346537383c24bbc0fe447188aa11c29b8c45709154dbe4688858969b0d1c6094aff83c207e2540cb4d15fe075c54050ff82ee05ac0c090fea6db0b4c378536b9d5a05dc7174e9b9d36384c0b28e0e9d3705dc0b58e9aa6d3198c34553638ede4d8a9b3c7dd10094d9614583e4a6c71c442da5361861e18b401b81faa6bf18ac254868490730e3c40688d110714d763988782a6b7179c21c879e827f10c409f53598eda178c3aa879c8e5b1cb439486228f0b0fdc35c8778839b068c0e644c78eda10b42ef87b50f3a19ac20085c70f0a1a6c08f44538bbe114a261c4c30b26131a229c76d0f6a10b43cf411f8ed61e0c3c2870f0c82188a08cc1190026047a228c453078e11429abc04508f51f0600687c10f7d15ae35084ba893701a422f856b0ce2126a9aac63d08f14d4e31f82710d1d4d460f5836104e609029a7c6ff0ca21a1a9a6c62d03f14cd622f93348933157424c45258a2614942da534b86d64cea997c63b0d1900260048001265d0c1e18383e4a6930114294811a90774cf441d534791a2229a9a2c0d102b91e863b687a0907b22fc41e533988be4ce29a1c45d03d2011c0135341864a0ccc1f24e9785160ac23f3c8d30fcd22f646888bc9d2b3a5c74a85b4a67f192c023847c90ab226c42a533d91a6200a99dc70f0ebd4ce62af8494a66f199c99553358abe1262567c4fb159d4cce06983e4a6630344405c043066a046a3e2c7c5101502460d38090a65f18ac34292e908e5223e45f888ea65b117c24a532b88be125a994c66d264f19d416a531b88be4c6a992c3cb05b14c8e0108160a55313543fbc7c90fed21d69548874a6431a6c376531f90e2235298ec76d048619bc33987a0a63719d424b53198ce6090298bc1eb04854c5606b8156a62703440ab47f18b921fc2988c10f01fa009a987c0f90212009a986c6190e694c2e14582d8837717340dd530988be126a983c3a725a94c1622f867509354c0e0f5867504854c061ff844e90a321443eec8c90fb94bfe200844ea5e30684978487191ca21c23f4c8bf0fd122de46488b6a5fb1c3c39952fb8b8e4be620392f78ed61e12427c8d3109d4bd633a82409107239444147c98f9221d2445c89d11151f1e3e38886a5e7222c44e8836a5cf068497352f187fe06f2977c85511362022976c3fd25994b9e2e792e6a5d70024000862b08e21a14974c84f11a622a2973c40d03794b9641688cf11b54b8e14582d4a5c3199434552df8c761cd4309868a8d2b181c3ad46938d26181c34a52dd8c26186437652db8c0e182437652d98cd61d6a95fc3f5257d4b5e47188d48f1b1da42eb86d70f194b561fe8448a5a70e9c22452d187464a6a967c1ed03de0f92966c28b056d4ac63b392b0a597064c1908196a59307fc20182b0818b03140e752c781b20732415c8d910554b1623084630b694b0e26f854aa5831c6c29752bf8b861acc3bc52bd85fe4aee145840307c94ae6202810325294ade20182b6a56b06f40dc840502354ace1cf8196a563170c3bb52af8216066209fc1a3027e0732956c63b0d154aae323847e913f200437ac8d110191bce37986110de91ef63de889f0c094aa646088eaa54f353c1bd8d2aa54b034401352a38346073a950c4e50a5d235e46c88d6a53f23b43fcc89d0ff1238e47288e2a53b0e8494dc3fb08914a6620182b28fe310240de47cb8f961fc20ddc1a1020a06ea94bc6190c22068c0e68141027e1d7a94ac1a103751a9e35383df0b69) (ReplayFast.packedGroup 6 0x229602894049147017ca18489d88ae4f6a44dc05f28a922660f0934c8f0b1d9c3c248978ed64d72263c4c708a51dee3b3877a83ef07840fb41fd83c207f20fac1e103e907ee0f081fa8363066c0d8446d88aa11b2237c45508dd11d622a8474838b06740e2422783c6089a10fc1e3043d123e22b848e8447078c111422183c60882062c43501891e4e3b487928f1f1da43c748818ece4afa3bbc7670eed1de63b387788f231da43c8484b89524f823fdc84b0ff51fce42587f290872274421486d913a2202424c89d10d90a264248288904f212441347d790921f5a3e1c89b0f85217e44d885e90d72304435482d919e20b240cc8d910311eee46c87ba90cf2364433484591ca2112418c8e51061225645f88ca8fff22fc3ff47fd91921ff23edc8d30fb50036468800c8c0b22943024893914618122cbc8950b2d224644b8596908b22442cb48439132165a40cc8930b2d0f1642283c48f77210c1e2428990320a22006c7bb00191f0e3e1800ca89b0684a2654b38cda124aa2cc05928b1501e02f9406a8531294a14434188be0d02121c1eb04854f0e0f493c283f318c40fc538988c64e229cdc05f273515ae230856aa6c3098c9b0535788ba4d5aa58c42925a94ce60349338a6ab11749aa533580d24cd29a9c66926a51fc60d087f081bb069406e47198ede1c6214ac1ed05291e6e3b6879a8f3b1db43ce479f8eda1e7a11fc1eb047d08f60f5823c8977118425d41b7834206da0dcc1a1037106fe0d081be842f07a410b421583d20852108c1e90421084e0f48212847707ac11d447b88ba11ea3c1c76b0f051e063b58780861307bc18444ef88c613ba107c1e9041d072e0d181ca83a3068c0e841c9834607223c3c76b0f0d4ac61fc92b088fb117423e447988ba11e298cc06726314d460339350a6b310cc9ac535b8eda4d6a981c06b26054cfe22e933ea95f0f641e9836e8917195422b93ed091552a6272856ca93f04dc013549b8176009a15dc4a9293d089632b81e32936089215ac2b507960aea463c597078a52a444c47bf8ce24caa24ac45f0a6e1252301c8a9114e234c46887bf118e0034301874aa7c300e49f0538584a64e12a56c66d26554d1e34d86c8901b19544069347278952ae321942ea57b10bc95e54a9913a2112a53c29701355296185811aa947070c54448179092205aa37c26928dd21662cd856c901b078c22b880d10b2089424783430a6e0572a50c35b07c952161299484907f19ac41f538583c60b0c37f9384a7074e0c341549f80724d7c97493e0910f165c443854aa93b095c9d0949ba7061a1298cc1eb06d64c62a4cc1eb04860722a4bc62b278952560f583630ce608f23ecc1eb0fb14f2633893c890f7236443d53e188aa18ac9f0548788ae521aa49d3630b6a036427753c180d64c12293c527278152460f182c90445523e27f847388aa11caa46c6290d09522e0f18224a803078ca2c82c9280152263359418907f1e543ac47d58faa226c41f9414a8ff07aca3f54878a76123aa42c7090d0d4fae0f193eaa90714840c7858ea5eb07ac1b192f4a903165c443c887119e2252a3fc36125e951f632b9404a8f702242da547980ca4c22a3bc62b0ca21bfc341541d8c524f123ecc6732839020e26c808310e623643ec53a58d364e92a3ac69d0b6951ce3ba8df891631f5c4588682a8e322c43eb546f8e0a1a0aa36d38b00e550b62b4942ca86f01a4a1b546b8a2216d224bc45f00d6125a45ac8d3116920e612a834710724e823efc8d10fbd1af614f862f097a1af2a34c17700e51fb60298167019e1fb29c0d38105e951060c69440a8cf008406347ed869e15143f69406a88b078ca2254658a3e163aa04c63d2811518e0058130a8131484a04484191ca21041e254618cce057aa2fc1e3058201ec9c5821ea8bb13ec01c80f2a80b078c1289404a8b71c3c3ac54518a765142a2cc65909a21232a2bc6190de1514622b82550cc25144a2ac345280d223642c88d1111a160a466c1eb25e914d63a588cd102d14c6298859b0a69514e332933a88ff117423f5451a7de123aa27c0b70fc62172a26c5cd0371512e34694498c121bc2a23c3d905a5511611182f927034e04406544387960b4a3f5c8d10fd550be22e942ea88315841b2815aa87f0cbc2918738a87b0ca419083e4a743078c9d046bd8d321af2a1dc5370eb950e60678134a86f199c99a543589d216d2a19c6150c2e009aa18c457069e4f6ca0393efa7de217aa17c04108f950b62b185b48933117c3328498a857051c0cb542980a64ffaa13c18300f5233642488cc9143234c4508604a84b1b6c6fd424183d60902a11c8d1118d50863c58dfaa83f008405553a18cbe4e8203ec69b0d9901ee03d800100f950761b18240a83711540188472a8331a6c378541783124d12a0ac43f0721502622e9408a7d34fa4364541385260f92a08c14715a5503e0d9811ca81b00c42ba540b83c6197c1a78224a813011423f540783c6198411253518cd24d42a02c2c10445500e15e80c6a803217c9f78222a7ff115c32e8539091d4ff621c93fb8bce07329fcc8af0d094fde007801f0c8e147c23f53f5909e216a9f9c523065e046a9f8c75d0ebe19ac22953ef913620522adc6270d09155e2ad85570b694fb6342936f114d4fae1618222a7d31864399457588aa18cc27c84728ae7)) (q (ReplayFast.packedGroup 6 0x54ec8409511094e12bc256925d24ea48e4020942f267e11ec31286070c8e46fc2788521266a4a3c017913322e60c540b380cf01e703cc0fd5511a51602e494186512a764204a8891bf0c5a55cc37f86832af322bc1ba807aa7f30dd49fc5573aae64974840818302d649d499c9172aaef05dc8405511aa2244cc94580b9250654ec840817700f60dd4457934eaae309bc9085511aae200fca889081009a4a2c05c92830ca254ec37f82c500ee1f441ba8823115e0bd4a5b8683052e48e431493c3066a4a3aabac2c92a0d55ce94580b925061944a9d90812ae654449bf557389a255c606490f8aac718acab155658a424d5aa88d081005e00c48df923927d7192ca1752bd8a5249d4460928e899318f4a1740b9817254ec94590811f663ebca88925d00a61324a9f84a5094242cc93a92390056502489995650f9e1f3499e86f527aa47b43348063257a46fc14d953303ea18d4187928f27d64842ab2d40922664204859802b28d11326945951124ba196484080532a76132491c863d2aca47b41618223102a0dd4a178077005642caab2c4c92472544492e908100a602e4a9d8fb31f5e018cab292bd808e4af2ab2c63d285e42cc84091bf005e01dc3e7933d056a0a6ca9981f517e218d4139928f24220c3c89984cd808a530a264d28b2a22497432c908100a654ec7d68fb100624dfc03b84c9099a1f3c3e6884f267a1bd49b793d5091e47b49a991bf0c6e54ccab1c47308e216e426f9561898a55164358890aa23556c05c53eb84e64cba95ec27125794f5632d93ea81734a2c84090f9058a558c90893d50dea1f7cab091ed26a245cc05c84d12ac94f56ab192112ad64204026953b25161f3403b80732a2242cc04095452266551c0b3925d22e61964268935127aa47b2aa2d0812ade48e425084ab2a8a4972ab7c63d2adb011423e5511aa7e4974aa39133007a5444a9f925d210212acaa2d275286e5512ab5d081005200bc01691bf226655a613a863f2acf0cac10a5563a102558c014802f006246fc91c863f08f9559692e806b266d558e840928b009a54ecaaf87cf0f9a4cf437a956123da19a49a991bf255a556494755618cb62292aacc3112ab1557e840807700e6061c0b8817d24ea45cc8999437281249742509238aabb01a499b555b8cce0d02aacc63503f5555e0c1807890770bfc1b847e990760e3a079c7e901e555560c19274aa7f4204a9f84a1008248e2aa9c219242245cc1b983451825554631e9238aa9f01dc9c58222aa9b0914349554b8c7e1a42aa4c6670d21551e840816702fe45cca1b9274a91f523c947554582d645caaa1d08102e2059c908832b2265550633a823eaa774204a9d825d237d54fe84084a12a2154f60b59080aa774204a9d825123d954ee122908104d64a0c31f95398cd21a32a9bd37b00e954d63499282aa6700cc14d8afeaa63016c1a2948aa5231c242fa9290aa5f21f42cb552d8c920852a95c669265d0e4e21f8392900f201c45448ab85ea22ac34455298b3215c2a93c6072655549608592a0aa4704ec06e5521a67e48e2a8fc63f04255476214929caa374cf44548682aa3322bc344546380aa1f7c3f594630169545601d86372a2a0c3c42b87c503f5545e02f866127d5545627d8472aa27015c160865728895446a699238a57b19a431f8241047e085495e8212aa1f192c10a550d87a60adaa85c64b0425201e99e81fa8fd31fa440355098a46046aa52c03b08e607ec27894a4aa0f195c12c8222aa0b20cc1aa545f8f2a517a237c03908dd51ae168866f262d4f6e16893da8a3b1474a355487819e05a4098534b80ba521a44ac6732695214e38685750e9622544295503873a1122a80c2a929ff1a7c0435459884e112aa27c05928b20b14a2754fd8e96225445654fb8526188a3ffd2e90d111f963ff87e4a9f314a423f54f78c221b22a7ac6a3010f021c14a40b980aa02e2a79d2e90cfd53c6216844ea9df10ac227547d8cd651f2a76c663283121463178081006a0a7c04e885108e153ae96d9374918f198ca5f40b9838602e2237c4fb08dd06be21983e4835b06b40d788c6a9d3171c3c054e78c861b22a72c32f0a55538e3369308825704ac3e053ed8caa123431593eca9c310e4a6fc5e7254553763158684a9b718cc23954d9a9164fbc24754d78582088aa6ac3c706ed534e31e847ca7ab0b049ea54d187fe4a52a67c30101b9533627d94bca8b71994a2d54cb84a645f2a64d3f5091d1a2634485f90d0d531e2f081caa98b229c33f54c38a524aaa0e8c5e703a153067748eeb0b6952fe31c868ea97b52dc31580391152213c23954bb8caa1232a5cc0570582195c11154b78c561a0aa5ad3ef280d527631c868aa7e74fcc9cd54998c521a22a49c64308f9521604f8026a8fb4b743ac546fa5b64da2a2fd2dd107d515647388d7110151462f092a2a863172420281bca80b0d0c3b154018b9206e29eac0b727aa088a9f9c861102e088a9f0c24f23094f6e337823ea7b3199c98453cfa58a524a9d4c67327514e36027938ca70b0944a2f535d80a24f3a9a6c4a727b14ad60d092b4a63b195c9c252bf8c4e51ba568c6572909239632b949c91b3068ca4c48d38cb2500241cc051107123462528ad0919f017ca2848cb83d64c72353c7710d4d23260c793f29183128ca0e48bf809a51f235ec6fb0d79) (q (ReplayFast.packedGroup 6 0x1a1e4b38045015e47b487c908125224a0c12c865729864a3c314937524ea12bc3435375aaca259a9b0c61328ad4d260348570a52355bc4b34a9b861e07d247dc0af23da420412a90f9009a23ec1114967a26642044b3921102fa02bc8f68255005a43e402682c1153601cc94187cd0dea535c47dc21f0cc20d1447d925c92cf44cc4b39283153702bc8f6908104b200b487c804d017252e440a837500e601dc0b3817f094e45cc93a925d0cda4cd24b3d081005a02bc8f690f9009a02e43318967237e092c54d954724ba1984a6b881506ea01dc54fc4a102be48e254dd08112ce46fc05c8663005a43e402688d9255a4a3a4b3c27511fb18fc9ba80b891f755748b948d984ba18d418a8073100607ea155c0432ad102be05792830556484424bc2730d250aae05792832102099c15591bf005e43e4026955f0f9e4cf4aac8497251d230631b94a4855702bc94182ab0171132e31f9374892f18ec05c866f0d150d9e01e94f8855718fc15542cb8c4a1a2a155c27126e902be84090f9017219bc13584972aea02bc0b1807b0f9a1f4c41e82ab047e090415e8343059645cc4688331a82a4842167c03d281d0b2e0e194628557420400782ab005e00c48df92390c9611f2155d0f900d6497432a95752102013413580af02c601ec3e6936f091a132c24785d100ce45cc9a592750f9e213c7d68fb12522230491c40e5909e420401580b10fb6084410a8297008e026c91c84550c5611cc07780e512ce1f02058c6250c961924a479238815f125c840826b017219bc7d98faf066244cc46c91bf015e019c468823f0482484416782cb06ce05f41f280cb087e00fc1558a9d07f6083a057d575210243e4026826b066244cc01680770f9e125c05c917302ce033c47d88fd0f822a7c05780b115122a6c16781c891b355d484090f9009a09ac1989133005a01dc3e7933d092e02e4337862d26c207ec44c9211061623448b9816715420b8c54d83af046a2362468c06706c20902198d575092e420413590f9017219bc0268fb31f5e234403380d1047e090416782cb06c20d9c1f29211066246fc017862d2ae201dc3e7884f267a5294aac81fb24724a3c18593488663010c198820f08121cda468d575092e420487c804d22e62344aa194a3005200bc01891bf2a1e48e2a51d08121f2013424b957522e62344aa1826b00ee1f3c3e8933d0ffa528c8df9571113223640b581c300362a8408a82ef0352076aa51d575210243e4026826b00ee1f3c427849722e62344aa1928f0c52010c10a864b247211cc27894a30235550e9478629210209ac18595870f9e4cf4ac581fb2a85562e840826b005e550e8df95431545561e840807700f600bcaa191beaaeb02e43379575210123468b98497210209ac87c804d2ac646fc017862d11a20c2c19781fb242220240b8837500e5234687c84972ac646fcab894a322e6420408d88d90a4601ac93a925d0ae62342ab8d08104d600f402290b324725624256880906ea1462ab1c0430c920cd410a54a3803623668b98497210209ac05c866f21f223640b594a28b0b22142a344978b0a125c92e52ab808211ea24bc0b90cde125a2c2d0810b0a49d49559239252200bc01591bf26ff4fac8595291a522189431686292b0e46fa948d081094e195487c804d04d601dc1ba88af25221a0a955c6552102129c13590f9009a3eb47d8803100ee4dfc3e787cd0996133c427936f091e2306ab1888f8126032a2c2c6552102129c13590f9009a55c41ba88af0b0a4d7c91c4585a102129c87c804d2ae20dd4457826b0b0a484413791bf0c5a4f122c2d08104d643e402684a72ae20dd445788c1251e1f4c447867906f2061c14092ab09e21612955c047255555c6122908100ee01ec01781872ae246faac4c62d2a6556163259584aafb02242b5551980f60dd4a8c46a38d460a52aa8d081094255443475575894e125c92e5555806201e2a3fc375115e420425393c4a7bf18643048738a51718b432886ff2a3654ca343d3f90a3300ac0268076892b0344195811a817302e4941928b0dfe12541ba88af0a324a2c05c92830ca254ec343458384de51fa24ac49522e61464a9d90810b06014402991ed00f64f7c92e55118abe4c129efc67521024cd4aaa45838a324204a8890b3005654ec03b44958a324204a8890b3005654ec02793df0f9a4dbc37a957d237e42040278519251602e494186512b1249d49a5817324ba55d42c184952471160e1ba88af251602e494186512a764d7a24ac7d3111e192c023847f09e2146424a8582ab130dd4457957d237e02e4941928b0dfe146494580b925061944a9d8683296e189431492392b0f4a3c28f9585808e11faac1c8af2b030dd403b557f916201daabec0b9250618b4840804f0a325444859802b2a7655ee03b87cf2a434cf4a99451981724a0cabd91732a4246fc3168518aa43420405c9283095a5482abdc0b925064204253925d095e4ce493a4519aa2242cc840802b2a76013c28c939982d601ca28cd08101724a0c2569239095e49d4253925d2a2242cc015953b1f663ebc3e787cd267a1bd40fd95752af61464ab9932b0c0e18449cc45198a3211e49ab864722660c54947557581724a0c945908100d60194aba557ba10202e494184a7265a4972abad1ed2aea43e2ab9c5590aa616d2a88c0b92506) (ReplayFast.packedGroup 6 0x1fc027805100a645cc8f6925d0b060b44aba930324220d0c40687d500f503361748ab68107034c184407f80fe20a492e407f91fa46fc941908100fe00c401692392266033494186552102129c03f8031247200b48998083091e54ec45388af0dea0dd45c0807a8107420494184a70caa217c4578082819b5614a9d85212579020e47e91bf250654eca46928f0a52561203fd0812506129c32a845711fa46fc058953b015e02e47d987cf0f9a1f441ba86f526de1fac41188af091e2e041b38121269649d4041950723da018c168826f035a48441a1948d251e192403f819100860cd421f8217052e0bca03fc0af00fe0704a43813122660334096407f91fe031c546807f025506b6031946a825b148c405408391fa46fc8409283094e3ecc3e6936f0caa1bd42478b810fa620f4058953b015e02e404191ed00c651ac13783430661020e94186552102129c7d987cd26de123c1b385410dea2e0424685d106ea22bc3e887fd08ae54ec05780ad01721b547d68fb103c6501c20d834b025e04b400684b7050e020c0d681da810712dc0414367815e4a0c32a9081094e3ecc3e6936f091e14dc8b9953b0dea0d9c8f694070686541c15e90f9038201843e887fd06ea22bc5c0838b2422505c8999291099642ca948c1ab03b543e6030946702c1076e8409283094e54ec0ed82e90d110e2e058837904fd0d9e057806111fa46fc8409283094e3ecc3e686f50caa4dbc2478b8106ea22bc3e9883d0fa21ff43e787db016202e4a3582d104de48441b3913311fa46fca9d90812506129c32a948d251e19241a180af00c210fc1c5830b21f2032485950f9887e06ac0ed81c1018e004403f94a7042d0d9e47e91bf2a76420494184a70caa0dd4457948d251e1924057806100860cd4068947f042e18ac91c845d06ce14a49d182b7081204725c0c53711fa46fc058908125224d048b98b8104de43e25c0c0b12a7647b413f94070686505c5c05341816254ec8408171024e4844a03826f23d94a46a9d80af00c601848f69173024e501a7d9d53b00ee42024b3c0d5022923f6941882924ba132c85990812a76014c25388fb805e4e1cac44829817219b41a080ae901b02bc03280b90cda4c24840818702e249d42af91728d0f061c03d44cb819202ba058c0b12a69071e2ef879c816302c48df862d038e420405891bf005e02e4057834d23da0144a9d833380ee03243e795212165071e05780b921020a9492e84a7038e4a0a152c0652959071e05c86632aa102c605c9081105202c4a56925d094e132c94140b1905202e405894ad24b902c605888fd250503c627f94da81cb14dc1a194d881634204a9d880d01e202c489980432ac60cac94782150c52259a058c0f1101a02e4057834d23da198422b908100a254ec01680790f9e1f349b7939b091e02c4196928f0c524d32058c5d1210200b442780b1017202bc1a691ed00a254ec05686d51f5a3ec410a8047007e48e4859862b08e6039426f800b11f503c640680b9015e0d348f6866110524204028953b1f663ebc9088687252244cc016807926ba1f3c3e68375057a213c3f386f526de22bc0589407091e0d0c29b948d251e4dfc3159239008e0854109830b064a0ccc07880212682071c0b040f1a10200b40578fb31f5e031c9a181c7019a0f9407882a5035642ca9bfd53b210220343439291226600b49a653418022022c9a08214a52320a4a9d80af2102558c068928f0c524d34018802b247242cc0429342901b420440690f983024842406d081101a0cac0bb9132901b058ca9e9173101a2e06abb9132901b20a484080b9015e0d348f680512a76010c06882150c4a2032414d081015e01848b9816b1051259e325923900624d32414d081015e019492e88fd2506129c05c834d23da1984030917300a254ec4148815280e01ec3e6936f091e04bc05f8b8091f7213c02881e3006218ac3e0847308e212dc2dc84d9117f1f244484829aa7642041ba8079006200ac9bf92388d0f02e4057834d23da54ecaa9434d80c64f6a057d081015e47b44b3834d04964a4402191be869b23eca07908121f201343439239006201dc3e686f512ce02bc8f6834d237e010cab488be869b420434392390062503c87c804d00ee1f3c42788fb12ce528c0c792750aea50540c4917302c60de499e80df015e47b47d68fb115fe07ec1f78299270a0d2c1a6884110520c62a52c6570d09528e05791ed210243e4026940f0d0e48e401880770f9a1bd4a6b88fb281e420487c804d0d0e48e401880770f9e4cf44278967015e47b42fc86610cae497494182ab237e54cc859803d1182006c99b548f807a0b3c08e92cf2909518e30c873891f74844a07908121f201343439239006201dc3e686f5015e47b416094b911f64a0aa13c3ff08915056a07908121f201343439239006201dc3e686f5015e47b42fc94d6a81f02e48408687247212b49418663094249742498537095649d4a1b9173015e47b487c804d281e1f343ef87eb02d6070c099800b058202d2a07c68724724204250925d095649d42569283286e45cc01890f926eb01349cc468792ce011494886872aca49d2948c967015e47b4840824b04aa09648df92112ad24a0a343c68721664a442649282a52342042579291284e4202948c0af23da420487c87cd0dea4a4445fc8bf2505)))) (q (q (ReplayFast.packedGroup 6 0x17249bfd4ef08a247b61d191eca2632bbc6d085811bc53eee35c8b729f47220c43244c7899603b41fd92a5098e3e8ca788dfa9f4736f47d18b81970232a27d1cda10f121bcc3b486cf195237e46e98d171bc60fdc2df85d7096a1b8c23384bf1f4648d4432886b26ae211446e913109ee1dea7aacdd50dc63462424c84911d9131e1fd876b0f064bdc395872f0e361aa436684790c361874308869d0d36131c3ad8fbb0bba17dc2bc858b26f636846e98de31b7a12d42dc8467097e21a443e850109ba16d47aa8f4d0f163d629bdcda51bae37046f38af1096a16e423384bf10d221f428580df01d24a545ba4fbb892637ec6b18fbb1b414d7642188ec9f77374c6f68749090a4d2c90f8cf308ce3422076c4cb01da358a423c485243503b607685c70f6e10043c192f70c821b3430d861d098e211c6fd4c8990fa1402423c0ed0f6e10042e3878325ee190436686190e7203b43db85c7242203b420087b70b8e1e0c97b86410d9a18442498ded099603b420087b70b8e1e0c97b86410d9a184430c861b0c3a131c3ad841f0ed24a9434d85d30e92374c9ae8d291912339c95e83ef05fa0a0c7dd88470f254d7668b934b8dc64d062429262a57b36543718ce6a54b10a4227529b88520b62947c50f0b6903b60768dbc903b175c24287490af6137c2a347ef8b925342076c0ed1bf10c363a4878e81db374c0768ca91a760fdc35c85bf096a1b3c18687ef103a1dec46e886b1d23131404c8b70903b12d438d8b7107ee1ae42df8099098a21bc43587f311ba06c43c280e70f46378c57785c50b1a17dc2d188f2878b066c0ce8b08861b0fdc35c85bf0ece17241ff81bd01260324262886f10d6212440e88dd0ef61e143d1844f082210a437983c507860c3415143c59a2e0a0c1e28fa3058a3a42908c5dd242123ce295852f08ca037c94784c281db03b46e947ef8b720fbc3f786b90e3e1dec46e88df10d61f2c25f883108ce2d723f7c5b91b462dcc233809910621fbc260483187de16e404c80ef036103b60768dbc8f5f030ca2843bf8b1a0df62e285f6850b0e9c22840ed899634ec6b184b5043a10b42ef87b50f3a1cfc3c48ca9087a37e452a8a5916e216fc35c80ed2536312210ec7b5085a4c02076c1f306fa1ae42df83ef05fa0264262886510d221bc4358831105a207446e831705461e1407680e3077e0a143d7835311e608743e0529b87de114422783a707fe2bbc5b8809901ce4a46262928f8fde06c2908c5870bed233e06182d88fef1fdc0e244cb884e233ca2884cb0bea11441ce92108fdf21ac3f7488b911623b2941c84911bd2a8658e8aa103a62e1a93ad0e903864582265c427119e51448009239073a0e6c2658d3b17c21c6c9088dd30bb206746de84b50f461ed43db85f30bda37ec6fc8769084a16fc1f9877711aa238c422879109ba1b543718d1705b20f7c1f082910526497625d85b4a473114422487a30f6e0ff41ff8dbd1ba637e46548b71096a16fc35c878501323ece46e886b0989132e21388cf28a2132c90887b71f6636f46d08df918922bbc65486cf00e21ae48355211884e113c1ff91ed96e242ce5f081d315dd3ece3d187b70be636f46d08dd31bf22bbc65485810afe12d42df86b90f0a378c6f688dd09ca21ac2958465097d132e21388cf28a20ff422785f317c2132c47ec0a90379233e80088cf084e03242c18dbd1f6617d43db85f30bda23f41fe8449073a0e6c8598da118922bbc03891ed2422094c265902f17c20d840e652119b4216042bf8de31bda1394295852f267e446415a51ed95de41a42bf84cb02de37b45f08153201546fe3219173856244fe14786c8a26714bc2959119808a524a4b3c04312cd43de0d59118a167420415b82b501160a3c32483df09764d8c39a50818c821cd4816c6190d913eb625a8dd491fb233c0648dbd1f661edc2fa85830d9e3eb41cd827f04620d0447e5001884e0e5494d4fad9f661edc36785831f5a0e740cb8147071623f27d9c583084e113c22883fd08020e741cd86cf1f5b2dc45778da11f5a01c46244fb18a461b4a7d6cca901323f4c5c0c6b91bf12a7e021820e919f109c4058451089217d43da87b70d260f2c1fe83ff119e0324aad8dbd0d9e23f247fc4a524b523f66d08ca916e237e404c86b91fa642b425290a6919f1b3ca288dbd10522f843798d171952374c6fc8dfb01661b8c35c90f6905308a4169480d8d7216fc3c288dd10d6131425f809908ce2daa405c39b0d251fa66ea80b31a311f5631f82108b071724978454181663012265caef03a62dc225bc5c903790e2e034932c86cf109c1ce844c86670ccc1b3805f00ba40021b3c333205a016c8034333809e0144029913e86630144252866100f24dec24742cb8c6e54ca143d55906221fa20dac63b0c7a48da069c04d00e502e6068818b007a5422058c59b0a2e4f3a057c03d023a06840da85b480ff02bc840953b01a60cc4058807f06660a1a03fc0b900fe198c165434b8de218243454331817202bc152925d00fe198c54f9080850f46fc05c807f03b718fc9b440b1817202bc152925d00fe02c48408029005e00c4016802b2ad646fc91c9133216648440f4827108ba5024042953f23da49d4467917302630184952412b8cc2088a069c0b9015e420402982a524b901fea9d80af0172420494188fd237e) (ReplayFast.packedGroup 6 0x1da42eb819b0b824a94a77844f0d5233345d9841101661b8c26c887310ee1f2443388190ff623ac25f81c50f26119c2a18d5b24223572144c0ed07fa06c447e80ff05120b1c3db8dbf0b822dca163c0ed07fa06c447e8289058e164c26392a529de113c208880d242217045b386b716110b1e1638b610b7a36ca163c5b90b822daa144c2891bc603b41fe80ff036223f414484f7254a53bc22784110dc211441bc83c5098e225c40692110fd2375c5b38bd119fe34cc6e68769270a176c1f882fd025e0d544198837106a1eec3fc88e9038a0b1c3c947e9896a1adc5f28bc517422f749c285d70dc612146d547cb90ea134a35bc6b70bb21fa43e58ce72552343a3f4cda5255237c23e5d3850dc636da370cdd51b7e368c6f28d1917c612d490880b3255237ba144c0ed07fa03fc144844f09ef1edc6fc428989e206c407f80ed07fa131c208842908560a246e08dfd1b4a375c5f28d1b096a1edc3c192f701661c6c35492a91be217742fb85790b164dea144c42b0852104407f82890f461edc6ea8dbf17c63d543f484f58bae13ce25a8aa0851310ac21480ed07fa06c447e80ff09e60a245f044f387fa4af47aa84f70f064bdc38d86a91ba61b8c67984b508ce12fc4328869110621f440e8d0f0bba17dc2bc858b0a1603a455a42899ba6176c076845107fa131c21486f308560f541e984f1036223f407f84cb0512024c06480a708f613cc27a86b78166345a27ac4b521b6136423388731b46219c97b86a9098913ce5b08d8f0bba17dc2c581d315a90a262ed88fd078a13c415882b70d52191418c8289096612d46df8d8f0f061774196831ba6c61ce2144c76909b221cc1448dbc863302b4065428983e20de44158867103212fc23384f509e6368c3c1832d1a520bf418d41b181fe03b41fe84c70b6e17cc2e285c729de4a942278de51baa36fc6d18dfd17c63d541e985d7096a119c3f484d910e6219c25f86e1098103fe07683fd098e132c07f85b70be617142e492a508a2113c379837907a60a2435b8d3f16ea359c6f382fd07e61c7c0778319105e20b43e588db03621dec370c0930d520ada35bc7730da634ec5b88dd31b4236f46f18d170e3e03bc23386e3226a4d5c91e428981da03fc2f9845107fa53bc2e491ec81ff03b41fe84c7099603fc8bb87a30bea17b46fd83fd098e23f435b8d63083e0ff447e9131052e34ec5b88dd314aa29646d08dbd17c20bf40cd85d7096a10ac14494511bc6030c5ae8d1711ce1b7637187908d6f07040ce8dfb084a176c35b8d631b7a4e143c788e711d21f1c5b88dd31b4237b425a881d16ba378a35bcd631b7a374c8988297096a4dfc69d8b7114aa29646d08aef05fa0a246f18b5d09ca239c3c8878f0daa1b8c39f8d170ada10a4a58828b05aa0e9c466428987e612d43b3871f08ce4ac446a88dd11c62104422886b0f22138425f84c10dba1b8c37086b7012a0a24302517781da0ff447e84c709964a94a7791771bf54aa62ec812f090a4aa40e2517787fa113c20884c726fe4fc46c7917717662f145e88ba117ba121425a85d70dc61d246d5cdab09a54fc62ee85f70b162bba8bbc6f30eba358c9c29177025e37b29c2c7491bd945de6e98d170dc602cc8bb90f921f51fde3fb84d8a6ff2dc40e98be0a473184434551318b7e170c5b050f7a5ca0c6207fc0ed07fa23f407f937e89ef4e145b340ff8996358c26580ed1b7a1e8c2fa85ed01fe0ff447e84c71ba612d46f18dfb16e2175c20f84f722620e8c96894b10856345c5f086e301662a863c8887509b113de1fc819b07fa131c6fd85d71b42119c25a85bf0ece4fc4550886510de21ac47188450fe623743c884f70ef21b8c0d886a91a2e024c9664aa187fa2a8426084bf012643dc35482b5056e0cac1e99238a7e316fc95888db11ba21f4435850b1542130406f90f681ff03fc6e949e3867e0f6415940ff87fa23f426384b501fe37ec5b885d7083e2d74473878f0f221cfc3a486d50dc637b468b84e50ada10a414582d5253a233207fc4b50b7e0ff447e8767098e359c5a485d703364fc407f852f0a621374aa28aa081ff278c4f0811301fe042c560940f03a62ecaa07c42b039a5144030949aa7e3066c2df876707fa1c6c95888d511ba211443584dd154214b4085832f158211240e9842b17653a461e982b29543119455086a9097d2d7646b88670b7e1d9c0cd83f9256220643bc871b09ba1aa42958aa188ca4cfc26080930569203607683fd098e132c95294ef2422363a263c42d0f6a113a076c0ed098e1e8c2fa87b70be61b3c6fc8dbd07f616fc4068b8119521e1446e886b1ba61ae42df84b51d21203640681bd252a024c9ab8103226232a42df86b90f0a489446e886b098a12d46ca84671b9120366e98aa111ba21ac2df84b519521ae440684c501322d72550c5bf0f0a32a2263c0ed07f6132c95284c70b8a4844a778b8127e2114c5508d8e9b6f13646d5c8750f25363e6e08d511b1e36ac6798db7179610742eb86e3090a1d24059879310ea136a9f8c5c524221bcc21685df0f3a4f6e9f8866b28ad2e060889294954303b41fd94ef08a603b41fd92a5170232b468d845107460e8416f8aa09703131c2e280ed07f6225c36792a508a20e8c1d08b810d264f6c83e927f04d62a829edcdd30dc6345a9c2c6e31675131e07683fb098e)) (q (ReplayFast.packedGroup 6 0x546e3d892f6930f06940d389871312009a4c6c1a3131a26244a280b31d0612f47235403a806091c12e8e1aa8073b841288e16a7f30f341ef82b70d1e06940d38e6b1e1e500c01381e90c1e185c77a824726563d949fc880f267a56243458f8ea7f3069c0d1866100be4fe2a01c3cd07be0adc3478f0f1cd6069c0d1845d08be3d1c7b280350cc2017ca8d8ef5053618dc1238aff28062002a8dcf0f08be3d9402f866108ba3d1c01a860d034e068c10982451c66128403b87cd28071bd49fcd4d71307088ca018e928d1f06940d381eb004e117422f860d2a3639ac7a38f65006a1a3c77a8213048a09c47198f8f095a014c32a862b27f201da347c60d0cde0a6c4c18f8f2a860914347554388ba3d1c31b803508be3d9471984a12a8d260e22f8f6508ba3d1c24f8982aa37117422f953d053a18c44c495431cb6397c01d95511cce1c1432a849f04be546c44c55518b420a744c4866f079a5542aa1c29d08ba19bc1e685a1006612f4aa18f412aa3264c358899d255a1e1aaa3c0532af5550e14e845f08ba3cdc31887050caa097c44c953fa67a22a4340553d8c1a117c22e953d053e262425e8ee5042609c47a08705132554f60d281a11cb6397c728862f0426091413782711cae381c7338031095a014c38286550d0622a4457884f06ea11cc03c84f102c605f408b8e4892f706940d3897b12ee009aa9dc29d1ca152f6a5e826b1c0d52f60d381a52686396c32881eb297a009c22f8e5f093e1a0c70388af0062014cac054bd834e06949a18e5b0086381c72484ad297a1a0c27f88af1ce20dd4324807b02fa395c1379534912f172c2038896911b14e444693feaa6b0cb4108552182160e940ca55098c86190429555038ee21a842da54f98b9a023404285b5079e06f2a78d2e7007a0f12a77c14b02a2009a16dc33505b5536e14882d88e571cac397862282a710c42f281530399536630986070e71530e2f28141039552be26a94a78f922222a51c5e5028207322d2c5ab0b4a15c2a07c589281d51fe2dd871f0ef64de4a3f549b8d3a12eaa43c40d0f0551fe26f857d0a093ece2df8fb31b1d3d562128f549acb173c6b243c58b9e0f12a35c3cb078e08ac43b52e5a04246dc12c9186863b4b9418e42db8c92085a16bc2db07a60b5aa33c10528990fd620283f4a8c7137c422545789f23672a0ac4bd23f9503e082852ca7e308a4a5782d4a6ff1ee42fb52b98b924ae21e2c40d252901d603a83c51ada36841778c8aa26310b43da91309bdf171c6f7407580ea368211ec67304794dee27680dca5a710a496952bd88021edc1b352a988021edc22752378bee166c2b8502d8bb610943a4902c969317241ff9295085a1ed42ef8b49089944c61fd83a3089943be031823a9b2f45a40e190ee9a7f34fc46d4d938db21e4621285db0f2123ce2ef85f687eb040c0db40759b262f1c1e2807507ea10043db92a519d20b8c64547f788421b6c2ec84b501661fda1facc8b16be369c1fa80991b210fd66c886b30b861d9c1fa819d226234ac0ef8d9d0b1a17146cb85d9096a1314432886b108a237426e8d8f0e3623ca898d2a911c310a496841df87ea20c438f87f311c2363a03ac163087a06a41ff81bb0b92160c0ef9295013e02943fe80f502064d5c3e88d9108d6322c35a86cf00e911ae3db878325ee1904a3186cc80eb058c5098a0f1b3a36443698d2b1b4e009c38f804b246e41fc23580749b272f1c1e28da122620ffc645821d1b2636446d492bd1b4e0fdc2df87a50ef223544718cff1b2d4af63db92a525530b8c6744def8f6e4bda6c9c5c907fe1acc35a8def0f6e364a908c5bf0ef147b61158235075d45de38984ee85330a6418b5131978e2b4c0e98b5ea05b04bc3c98f55a53e07126f7c6a90d661ad497b8d929baf019c11d4dbf8b8a48426dbc2111b57192432287869b1f1ae42df877a9acb103497b47858b7e1e126aec71f1589356e25a84c49aaf190403e4d518bbe1e8269fc87d0a0920762eb881c9a67109ca81477787e61c7c3bb43c5878a2f1a2a5c88b0a95237e05388de9a530a2c21b82d899ff1764212881c97bb07fc19b4bc58cd21a2a5dbc6d90f21237e05080269087210c46f4bb3a50612fa5aec4b5097d028e2e480a28fe3177c3d885f681471fc494a803d014603d40134b49831e17da56ac2fd158b0fcc87b8776951f191c23e48418b924a5241bc06305b12036204880c878b0f144208d6d081220da420c3c5108235b2540c4e901b9295611a887781820b4a420c80d106f07545af481d8dae1e42406c5c911f90f161fe84c707891fee2ec80b303891fa632282148f5f0ff426343c5878a36a2370c1ff06711ade1fe92a48b2713942b744cb81524b9a1e2c0ed07fa0f142658451074e30b495282e719d1150e2ee858b0bed132e265854289b312d426c454396be1edc6d385c307f236843d185db084a365c36b879111ce235c3bc86b11b2113de0318026899702a42c143538c1640b215fc2bf06a50f16569816303a60f1426588fd16bd132e2e48b5e878b0ff42048a81078a07640ea8a8e878b2b140e98bb6827f178409f42c788024a92144c4350f5d06c6338849281ff02cc2ec87690dc6136443988770f9220643fd88eb038a150c3c940ed899603b41fe84c701fe06c447e82891a9a355c6a88d651ace2d2425a87b725ee) (q (ReplayFast.packedGroup 6 0x18c40f8829f03f207f4122940304be0c543378e2f265e38ea3e8d4ad1c4e07c414f81a1034601d40d580cb26da2ca415e82d10912121c70d94030446227c0fc470b85ee1c2c3e894ad1cbd22ee42b88b18fae01ea3e8c70b05ee1a3c01487d11c8e1f747338663117622c4250815f1cb522c601487dd1cce014c03b87cf0f9a213c99e86f5116226dc1388e530cc2535a458ce510c6222c24dbc029034a069c9a180431cb63924078932f1ce122ee733824504ba552c72848b19e262bfc72847d180a600a49b682bd05a2394c12886610446554c40a8e5b06ea011403981771c911c2e17b868f00520f341ef82b70fa222ec029870b0fba3a349b682bd05a23c2c12886610446554440784a1267a3d040fc80471de11f7602987050c4e09ac25386552afd1c2e0298457053e00a404088b10e163d0402380451de23ab40f0825d03f220044028809001a1f741ba809b01c201ca385c4a10e1522c6382862704d6129c32a88b10a3122ee01494ad053e3d84382826b11761f3c407882105ea0af44db80451d4e4db474394b901a63c140b3817d0cde4c5c76683611e4126de79b84bd192122ee31385b3034a16a42d085af034e213c99e81f929824d0c79b84bd095a11c2428c0510cae55423e8c85104ba18c4a99880906ea0bdc3478029034e068c99b88bb2af6146402980511d0e1f4478248bb879a22ec331829f07be0adc4db84a1094a395c0af8f3a9caf198c72b815f1ea1395e2d083cd0f0e198c72b815f0bea3d6272bc7070eea32aa4dbc3cd053e0f7c15b815f1e6e261625e8c92928b198c0af48bb8c764da2428c2f70cc62144455c63f0d15214614f83cd07be0adc6498663097a057c7724827834e068c3e8c2d1018d1c2e25e88508d4f0f6c2d787d91cd90bde3478015002e0f341ef82b70b6616a41ea85a107b616bc353899905aa1f44122882704ba09ac13388ab05ee3bdc7c9870b1e5922ae1ed85af1ca2399c72b870b8c7e19a43ec8e9485ef16842d9868f0b5216bc35383df07aa266416a87d1048a209c12e826b04ce22ac16c8029002a005c1e682b7053e1c2c4a282f7097a556c79b42f785ee3b9479b863f2a910bde14f81a31726068459386fb0d7a0bdc45d494583423bc47a08043097a2514756470b8e163d0431786bd097a128445cc8b910aa11c2385c65908ae0a7c34c8669136e3b8c78e863f0c5e1af425e86231166261438587bc936f19a41ed85af26a21f644db863f1d2b188c736d5350e3126de2d484830b5e15dc7728ec31df612f42a28c8e9157005400b83db0b5e011c77888ab1dc5209e3e8824507be0f544cc82d50b4216a42d985af0d4e1a3c00a801707b6209c232882504be096c7178e1f115719a431e87d90c464cbc38c48279c0e0a7c1e683df056e266471b86fb0342068c71186bd097a22ec5938b9305ef209c15e81d505ed1f464cc82bd0d1e1f4471b88ab1c0d22d699e882091571bec14f82f5104222d499e86bd03f2209671180471c2d1f461ef83d513320b5416c82bd0d1e00a43e88f13136e18c457f880510460bd438286fb1f2639b4334955b1ed2014cabd84a102be3d323e8c3df07aa266416a82d90d1e0f3415b8043034e06949a182bd0052068c74a88ab0df61f44a38829f05ea208441288b506ea1af40398ea302c6059c0be8ec91e3a0d849e954719cb61284a8d47d18df6069c0d2934300ee1f3c3e8884f10460bd414f8e5b1c9218bc0788e71297a399c138952a91570af47368f4d053e12f45f982711f261c1425688aa9d2b069c0d2934300a6546ca388e951ed1546e74a8e5ea8e31bec14f82f5104222d435e8f371d2b19d41a049b7805216cc2d485a10b5e3c4c7288ef70df626dc17a8821104a22d41ba86bd1dca011474e947100e6014c74a5471834a068c0b1817d02ce3b8c761836102ad3a561a094c0936f193c33a86691dd23bc40298627094e55fa4d4c0c7019526669b680ca931b01449ea4981858a0bd24bdc2450b6616a42d085af034e068c0bb80d3018e3a524a2c1ab164d24a6161825117d5249e2ae83708d1f0f341ef82b7034a0f540d3868f12f607a40f89343130e009c4938929053e54f47368e5305aa1bec16189b69253117c1ef81a107aa39ac7d28f471eca251416a8f0f058626a404c8928928b196401a824504e238cc7c784a100a601dc37f9471296d249e1e683df056e25ec0d381a503d2009c3068217130e06841ea81a3128a2604493497b8d1e0f341ef82b7034a0f540d38f1312f60b540f58999004d25ee78981a5034e25eca8d898d1f4a3bd41618f0f03d6009c30a823f048a550a4c6c97b034e068c06381a5034e39fc0f5802708ba2632a8dc97b034e068c73682c5018e391a789cf132a7639aa789c29b053e3bd273fce7f058a0b047894e7f8b6616a42d085af1cfe4fe61618e94a6db069c0d180c6930f06940d3951a8d1f4fe41e683df056e1a3c0d281a7130e0a7414f8e5103d2009c3068213048a0a7c22f8e5f034e069414e8e512686396c729936d2aa7017c3308e0700621284aa8536d8c3618541ef83d526d955460d381a3018e0af4aa75547a71601daa8dc21303d218340134987879a0f7c15b93f92a36261a4c0d29d03aa2602a8dc1a5079a16840d39547004e185430d89930dda1ac4a8d899caa8f0f342d086170c3a264437686b11336) (ReplayFast.packedGroup 6 0x26a204dc09b133238bc7338519000e0f7c0d283cd07aa069c7b0892905aa07ac65e845d0c864d0c01382b1008a03847268f7b094a0bda65ecf611c5e3d0425082f6965306940d080430656063c08a4b2584ce3c9a494c09b133238bc28c8f931cce24a40f58b251e821284594936d1d192c96733800707be06941e681a7034611743219343004e0ac402280e11c9a3dec2528b29018e3a32070cead1de20a6c12e81e100a6115c01583cd03420f6c7cb833f0c6a0c5446c953318d22c940708801012a0032494c519013626647c986591c5e014c733802b07be06941e681a71e1609441618223102a0dd403b84a11e824d0c1588ef104f60a6c4944cbb85aa4db265bc02b0062396a4ccc519000e18e41ef83d513322f1416a4bf1879a0f542244bed84ea1a4a552d30d0d9526c666c8ba103aa2cea4d3c63924721b324d2c4d1266e389a04ed3670139209e1898cba8a33001c4ba85189043208425284a11e75208679b84ab1eb91a9e12e82ca8a33001c4d38e570136399c7178f4100561a9c4108ef1059618dc4048375130e55ec28c80511d1a209c78549878942269216dc04305b51a9e34d824504a209741338f0b1de23c9c0f5866f0c8a261c35380170c45269e003809b07be0f3415888218c8a208417b49a5a95a3d824c0c05326fa50a24bdc2bd10460bca4bcc6630dd925d6331949c9043069c0d29343295a20849b48e2e9043208425093691ec120869b48f408137001c1ef81a5079a069c17b809b0e164d0c1588e568e1752b430184ad094e39b2301ce27093e388a04dc2f7000e0f7c1e68603056226c425784ad094e026c7318e511cb6397c0178643223211e44da8e490a3e391c738804d11b2058c0b38bf0813709ac1ef83cd07aa0f6c01585b3136a0b6404d8ef71f0a3d3414d95890c86446423c88091d6a147c1ba8fb7067e25ec18a8bec813726d413586ff1042026c776870b1d15208637f8ee50e163a0a04dc6ff136a09ac1e683db0c86524c02284790a3e0cfc04d8e9d1cf21c2e14d9589116a260204dc3df07aa26d416c802b04d619e40d0809b053639f4040804d058a1f6c04c8cb70e16039c74347db9ca62c42385c09901c626944d387c081371bfc015826b0e161f6c99e8aa51cfa020402682c5013625d44bc8c5501c61f02385c02b0f9e2084385898105ea39eca888e7e8b6709ac2d985a90b4216bca608f690c5a562437f86512a7d26c63018e071c6e385c37f86510c5a097ca9f95888c070bdc1ef81a507aa069c9a189b11c0e38dc71186ff0ca2127c2548e271c5626d470582d90c06091412995411c35180e0d381a503d2117c01380431c1e02049a18e23006a18ac22a93c926724cb49958e3f1c2614dc33a8055019e386c340834f0c0526c60d381a5268607a413584ad094e396c7a68f370dfe117c01389b1136b0f7c1ea81a70346031c99383409363010c751802b1e9a0f7c0d083d505b23a0c040804d058a26d46028b3b1362081465e80e301ce1f04743c7cf00e526a61ef83d5034e068c995867505aa26a2736d4ad1e6d395e321807c9ca74c6c13d4e4d8a3e11e2642c8251d912fc64128e4c96b7017c98e4b2981021344a274aa584be562254dd4ad1c4d26de029848e931b1a6c9c74983834a06842d085af022e539408a4945aa6e2272428c6110d9920960d281a30abe05623f3c6530d091f4610582b08d1f014c130818700f117e60d281a728650cc629c833088df1be434041fd900601ca003c1fd000e38ca17bc1a300e9001e0fe83cd07be0adc34782f71e8e39ac01487d11dea010c0038f8f04d612b4065846f1eca17e47d294770682229c33a86f5131a3c3a2fcd36d05a22144787446f895a09ac0d381a300a6195403b8375018e55444578f0f28ee0b447d240079e8e1f4477a846f000e128499b8f6488df18fc12282512a723c3a003cf470fa23bd431f8eb10bf21f3c3e6884f0fce1bd4003846f1eca209478782712a7120960d381a30cc222944c1446f8c7e199c23784990d2201fc13882751e1e4e84795446f9d623d1c0d085a10b5e3dfc296846f09f6321404c8b5a800f18fc003805300a2013c7b28f0f1dae199c13888d1286e08447958f7f061605f4a2e45f98bf21c2c03b8f7f1dae014ca1b8f648fa30974165880906ea1f447c793371eca014c25080768fa30974165880906ea12b428c807725163a4c0288fa526da0b4478742f78052011c0228f131dea38cc758825d05ee17e47bf870b1dae1f447c7889910021bd4412807b00e6129c0288f652a223c3a412c1a50346058c0be93d302b23cac1a1855f06c23d94a038f0e8fa300a43858ed7286e3d9402994688e17013c0b380728bf305fc03d80d3094a12bc7498f652ab63e3a17bce6b04ba1f3c3e6933d26de2bfc0fa9589153617e431a830b1f1e3cac7d4870b1efe0bdca308f648e17147ca6c815e85ef014c252817f28522fc42478aa51f5e0e7c29b945283fb26dc34782f70e16381c0148e2b295a389c3e884bd104a388c31880451c1e07f499e88a9128a38bc382825f0caa128c34147d18e160bdc34783cd07be0adc70389b7295a389c715829f0fa2127464149b78e160f341ef82b71c0e0a7c4db84bd03462e4c0d08b27079a0f540ea8c7b0bea113a4dbc3cd07be0adc34782f70e16381c3e8c8251c4601143e88e0e83fb))))) (q (q (q (ReplayFast.packedGroup 6 0x18463a4cbd9e6e06840d18e8309a232f45cf4e679ed21284a498f4c98eb3c047a68c751d9132de33394188f8300bc01881a1034e524c65b87c11dc9397e1388212803b007c00e4c85826a1c2c0034c738192026a567c007130e04d24ccc66127e5261e007809b0c72527430880a70d9921760bf8ace8e17199ca4e45b384e6552209ac0b7000e0f7c0d083d50b660bdca55885d094e12b46398f37130e003c014803d007e1c2c7518ee51e9a26d416c862d1d06013416287db133201cc07087cf0f9a3c0499e87eb0cea4c1498181fb266a14dc1a180e3026a3b224ccc16302ce32124c3c45f016e001c0d081a71c9202ac78080c9052e0ab432b8e831dca2294017889f1131217617b85b3000e52ac05b83df03420f540d381a31e8200c42508f6108be217472480ab1e16032415682d3133209ec3008b1116fa3e4c0e980e090bb12ac7bd84a11ec200c41ef83d5001e00f44c38ead1f2626d474682d9009a217403980e10f9a3c2c3f58675260a4c0c99a8537068650e4769485d82c6059c4128ed28fc707a401f80268fb30f7c1ea860101920b4a3e0c2ad015516ce3e0809b001e001c17b85b30fb23d84256933f1e6d1f8631584708b674e4404d800f0fb23d8472f84ad1e6e395c2d947d9894e1284a498f408f83026c348c0650195180634d866d0de102de00382452a9a180436087c10426026c03582452a9a18043e086450426026c0078b25042a0cb4360806300ce007c1ef85a907aa16bc1358f611da63a343f080b70fb20b647c985771f360b1434847e19ec219141e685a107b616bc2688f930d3619bc9c78719274a1e0c36447c184d609747784601aa9a09140fc8e2f0426097c70b40b78d36553412283db0b5e1b043378b2511a209ac12e8f611d1a3b4c778845700a61914109809b1cce007c007802b01024e3c10a832b065a3ab438c80cf292a0af405b87e10fc61f0442e8601091a4cfc7a04b2584d62c9241bc6692939084e01f82128fb30f7c1ea9495106e1f62731c6fd1bc5391e7318e471c5d39ae33794189cc7398c785824b1de1398e12c82651dc1391e70d824d1c2d084e32282ad042538ce6658d550dc6358265ec1d3166923660d281a719791a462a28cfc863319ac3784007800e003c7238f4705ee1a4478783191d2601940308f651c663b5c25384a51f1e3dfc264863d28124fdc735847f1d623ea446c802b09e2033c0b38ef5049603ce31a831501e50c663488f0f05ee391c7a38007001e0f7c1e683d507b602b418c8ed700d238cc7b284a7094a3e3c7bf84c928124fdc7588fa911b23bd415c833f062a0b4c1608f1318a92366a0484c907be0f3446c82b72a1523661ef83cd07b609d415b833b27850c6646c86911c8e3d1c003800f0632132423e864b04f5236671980ad0d223c3c1ef83d503460b4c12882c103862df2348c2f71c8e3d1c003804b00d6019c7b28e331dae129c2528f8f1efe132431e866928124fdc7358eb11f5200ac0b3869104e2236477a4e5baa8e2292723c1a300ea38cc25684a1006212ac7c78f651efe391c003801f001e39247878ef50496001c0348ed7003e003c7248f0f279201fc728c65f2719391e00380691dae007c0078e491e1e0194749804b0c7e391c79582752a91391e12882c102e20d14069938b043d001e72380069c9b191c7264e479ca23e3c1ef81a5079a06840d381a31c6601d42568f47268601047234e53913e2bfa246c4a10919394671993371eca068c04d84c91e8e128403a4e49834a069c0f5806b004d391e15980aa8fbf4e1c57f45ff84da05c403d4129849601da006c1e30fbe1bd4111821f016a17fc094800c9777162c2494ac79c8e2eec0e98ac69c8f07640ea8a909c87003c0634e078c4e09643414c918b860fe43bc4c7582d60382639c4ad095e3cea408c06b2a811b06128826b1e150bd645a82f48d2f060403941f981360c6470580631c36018470988111ca607e413a8e1f068a381c7238e33053e0f341ef82b707b60f541b680c118ae31d4174844918e507e604d800f0632382c0318811079a0f7c72382b71ca2012c7198e07053e392433180651c4e386c33080611c260f5470b863103f2200440286f5116e088ca0382bd069e38fc0af86f10de6388c34b8795097a113c3608e4319221eac63d4e538d262042728c2452a3e500a724ce1b07be0f5471b82d505861bec72482451651391e408809b0632382c03280631c3601841ef83d50c72391c71b82d505864b847284e479022026c18c8e0b0d36198c06086f096530b0c9c093d49023026c18c8e0b00c6386c7038811058638dc15e8e2f04a6018470980651c4e003c1ef83cd0346391c15b8e33053e1c1403a84a31c56386c717825303422fd4595827b04fe06ac5948e0e9c8f389c729869b11461bc43358e3e9023382c0318e1b1c5e094c0328e270cc20184025800f0446204440a86f51046217c4538e471c6603047288e53091e14dca498e23296e51dc3848e3728be390a729d4930c0539467098e1b1c4e16a41ea83db0b5e38fc1bb85770a8a0d3c6654e49aa3e500c5f54e47853e1c1417a4cbb9c8e32ec24f84a91eb9391e79b8f4109463cea65dccbb1ec132f6306860f004d32ee24e8f7a935303aca3f49999d1a0b04785492987be0f5465d4519830201ea070c05128da4f5204dc09b0a32) (ReplayFast.packedGroup 6 0x1e1a550c5d715410c961ec832505653e6e3b584031d460acc2d0832d0f0d0c7e201831f1f353ede30a861b0dd93ebe133826b04a2471270fd07b04be409a592cb251c5e09a470f4fa9a072094c83d4fa58dc64a4a7cdc2a707c93e3e0e6806125453e1646a88e306193dfe71082691c613dbe33287a09ed30f641584f379e6e40e27b2c6650eb53d8627785b49e9b19943af860b0d193d1e33186ee9e774a7c3c84753886e1d4a3a3c57d25850d5609183548e8704840e6423d8e861d1c3de94c4847708f4981823b00ce15ca79bd027049a41ea1abc1270e920d5a796c15103953cae46287249ddb179c21c8eec8d870f6419f46bf8eaa1e822fdc6c30bf61afa3a9c6eb0dd21d4a793d2c5023d1b762eb86dc9e4301042964f1da7ce15ca789c4b5090a2692787c1ef1dc13c2e3b8828f07c93c1609e949e9e0304dc5404efb8b1213949e54ef7834a0c0495d423f80ce08fa77ac73306753bc6a7781cc9ddb232c03194de9dd3181ca244ee587b20f2c1ef8ed29dc70f641e583388e330c0c38c4ee18602009a3a9c40325764b3c18186228e9f1d4c3a74ed785aa3b3416c4ed3a59e53ec1f24ecd80c60902764c60b0c0e1d7a745ce8b067d3b0e1f292cf051e188a751c4031d45227e44f81fa9d6b1c4c311429581160a52758ca9b06324d6a753c20b05693a8e1598e9d863e0f9274ac5e708721e823a7c74f0c452e062028b809d271ac49084e8d852220a2745c3d905713a1e20292949d070a2c15940b18b5602c21acc49f06b125d6257897490bb12ac42e40e184a20382703c6571c0d39f60d094f88d1f12943474981894a260247dc25f11f539ee24f93ec9cf3191c23c4bb788462eda738c6290fcd089631a8224891b014c24649a987e626a2301c4e5281d0bde17b86028dc3100c3704e6d84be4a2a735c05729ad1e3e2ed878e861b107c186412b80be04aa412c0691049399e3249534836b18e40da47778b761dda72fc4ab281903c601c80f09b1f0fdc6c748fd881223f25c0c5cd17011fc62e387f0912b158444a4e4984a652e271fc45f2791227602e889c9c7710aca2844d189a21bec32c82c50d321b9a062c1a3018938de1ff81ba877b19141de4e2388be392270bc0472a1537be2008dee9c27173ca434e0f808e4f0a705c42b294532f62f0858d0bed32de99f94ab05611e3e212878e990b08a49dd430d8ba60c3263ac5df08661e72051c40901452b3e1e983c7056520a621788289537179c21c879c935b4a8c03a46e587b20f240ff82b289ef0b5416c808509ed074621c81d0877b00fc156821686b300c4315934d0caa18ac9e280311152229c427936f08e615f44db435786b20ef41ab43bb8d321b92121c24303990ee61dd83b9112126962e884df295e15224ccc02f0c5a4d320d9c03d0366507c167498780a2541a4bac62b29e65032460c84f267a2302469c03b0c6e11ca413cfd9048e3f5a40fc125024e2ed23f1c1a5034e1f8a3edc55d0eb91f6634d85f98cda1bb217cc64127d10bde25384ad1e6d089618a81fa83f34e0c1114135868a0892071c061018d02de3ed813507be0f5440f80b705b22a6c09a85f91c5e038c71584a305ed02de40f87db01c604d40fc80b7000e0be43ec86691cbe5064334823f04e6387c0fc84c91c46385c0f58e0b1c5606940d38e37058a26944138e27093a26b4a8a8027007a383a413ce1f0992388c3348e2b079a16841ed85af08be392401e92ad1c1e14b419b8e3b09f6209a3ecc2f9026a1f6c70580e31c5607e405b80071c5e1f6471b82c50dfe19444698e2708be3924a55803d1c46383c25494cc91a7128c2688ce08fb30be4735800685f304d43ed8e0b01c638ac05b80071c360b0402b82f91c4e04ac40a885f0fb238bc25188d327fe38dca448e3e8fb304d400380e31c561f6c7058e1b00ae0be471381f9016e1324711849d11a653b471b42f99c3607e4a5587d91c4638dc17c862b09524c7240fc13503f2001c3ed80e31c5602dc1ef81a107aa069c00f800f009602ac14b82ad1c2e0bdca558e23093a12a43e08e271c5e200472486f51c360b4c9ea8cb71c6d1f6e09a80c903f11c2e1d3827681c704d4003897501c60be63858e2e81c704d40fc80072956388c4ba845f016e06840d380c91c16038c72480ab1c360a5c15694b91c2e203c01d933d1131038e09a81f9000e52ac0648e0b1c4618ac33c8975016e0f7c0d083d5001e00a401e803f295a383c70b8e3705b21bfc16287db130e07ec07380e31332544c17c8e1b103e19d498287eb266a14dc0998e129333068c0ea8ba0930f068c40088050dea208ca5c82f91c3610fc0ec81d52606204470f839f151925d609a8007034625d40fc94ab0c0601d24bac5f9026a38ba494c05f133120de02f88d29043198402f86f5273a088a2fcc0070c722f14003863926d217e4007804b026a02dc00381a1034e07e471b8e1b29564f54711880f267a02ac14b82ad1c2e1f0601d863715fd17e60038987000e18e42fc868a826b001c09a8837000e04d44ba8007159e0bdc64288211252399c16187c092533c1425094931e012086a4988208f83001c56782f7190a399c09a80b7034a0684a4987c112521284782805127aa03844078163267a05dc0c08ea71e42232408a8bed1ede0c2c774863303f524a678083df07aa0b540708cbd1252)) (q (ReplayFast.packedGroup 6 0x169c1eb89acabbb19b437b55db8c0e1d62aecc66b0ded53763b8876f03d211743258622a9331dc43b694991e3e51dc2fc8f2ea933117c3b8876f03d25264311864f0cda53749a78f4eabaf3e9ca3b8f4aa933191432495d50cae3c4478b87052931575695f948d1f55574e3b686f292530b0c49455d19ec63d142508e30ab9f18ac3148f52aa131004a8441f984a6017c0fc55cd8c1613baae5c29d15fd56ae2e295aaab93006425d5095853a4252ae3c5ef2ae5571632392a084870d8412155c38c56127c9e248ed87fe06da392c6630cde09ea319c4f90c661c920fcc65703f11fe637187f911d91d4e3b68752ab83073403a55bf8bc210ac0e653738c6e4dca391c32d0e454f5e018826d0caa4f5ca5b4f0b88064aec78586f0ab7b56f4adf90668ad315a40d855bfa44212ac92655bdab7a41cc250922cab7b1274252905aa72f00ac9cb4129805e04a2addc051272f094403b48b98cc24e5a35ec4bd006a22e435e45fd807613e418885fd2ab1231646281faab7340fc0b79002ab6f47d4250903eab6b0a2437855b3a076127481e55b1a04e1dd4812553587fe54d26d9cc9d0d7236caad7c5dd0b254dce9b98474a7db006c9f652ef807655649778474ab5b1ad45fb45fd918a17f2ad5c52b0b4617da778c42b1de154263db8782a54317142c392a0a8eb5424364877128e952e617e94b8ab530ff469955a78cce124a69fc7770e3e34faa34c425038926661328998936b0a944da468f805e1a3a9cec39f28d13c0607c8f008dbb108c36e4cbd8b8a32f2112c037044913de1ef80b70d520f3415b446b8b8e11aa02ad39d09ed003602a800c81ff109407f55a5883e3302ad1c0d90ad947868f090cb058643b2ad0c20b231d567e00c800f0155548e07b9522ab3b10ec1f2559b80d24c22accc6750c45565e98c856cab2b40ec24f903ca40347dc25092009d173a2c23d5581a446413cac09068ab2716ac2ce852eab23101c3c3558f87a20f1c19c558d81aa045aac4c1e92b11562e2e78786aaff13a40b04f7f9efe099c1358f28a88b0b0ca225223aafe488c2509242ab1307b41595587aafe413cac0c49f20b955fe25384ad242955ee35480b6aa4713b4a91433da67e11e49ab8647067955de31d863f0671511632d9444aaeb101c90855718e923602745c0471d150c962018324aadf101c3958786aad70d1c60c4faf9f5e55ac1298269205155ae7d79031049e4102180c30107ba0c0c7b05569aad240bc123901caad309741289182aaa3183c30e86d0aa470c04a91528f8656554228dc51b251d553674a843909360732761c4031d85278e20189e2a997190c23c53e187a20f1c19f534386020cfa8e2d3432a99463e0838048990712f46414e9d813616d2193c3271d3906be3b682ff035d098e0c9832b032d0926124918f299609341328262a31f0924136825704c509268c791c50492098413151c5a38a092c820518fa7c2463a8eed1dd2ad20934132902eaad3407412c9182a3bb46ac834824b23b93a2e2018041008a3a2aaafc3d907960cfaaa9c61309dd554699f832d0a613b869678ee107c9478616282c123c155365bf8b9d05be2e42aa5c25302554d0e9a18b7d05c22dea9a1c2e505d62e3277ad3431de93ece35c83f71f65552630f86150ebd551e00d800f0239550e30f860d0e71355e7098d571ac91fa615b80430fd155065db92d71d2554fe96b8778aa7b0bf4141553b87ca0d6c169553983761ce2a9bc6490e69180e2e68602aa6b17340de552b87360e84184551f8c921ceaa8dc36507590da61b4951a9d6b4b1475a85b4aa37035c38a4205874a081413b47158e2a0c22a8ac6410e7551a609c946889e7175c36b84f2aa270e742285511825e4eba778c5e51de11e4e20f8792a1ef0fb43bc477ba1ee1dea06ec4ed01ba0f742da53778ce24dda141c28307de1eea1aac2fd06fe0d523bdc3f30ef5543e00880210235542e1e294f10235541e96d9346a9f7102c1f254f985621a6ca76c6450d9153969418d5aa9bf1d549f254d78e2e13b418454cd845210bc97154c5a9461d72a60c6170c3a1bb2562c71f0b7603ac56247938ba61e4aa5ec3f31d2509e60f481eb04f152e609393aea95f195ca45549f885652261fe844ea90f1c3c3ad46bf88661afaa3fc6670c4551c638794d90eb551b632f8222a8d30c14642546189d2139c18446a387ca0b3616686a2a8bf0e6c228545da6b62a6c94b8318a75f107c3a493af06192a963208aa4a8a70c141f2544f8c7e0852a24c63f056950e62e180ef1ab950ce3038734a83f011ca8754138c761cd2393c2b705661c8e01f952c8bfb1c9c2fe8722a81f106440e540d8cde1bb29f9c62d03f54fb60078116a7d3101c39885cb0f0d4f2e1b28e94a793130c9418784a7870fec9cf53bb9c8a1c0c71a53a58c3218443af539d83da07ac16a53918bc61e829c6c6450d954e2e11682d68f271d243c953878ee2504a0a7c14f0292009a9c1d37d00ce0b4a9c0c4e502b94df616c82d30cde0902945d28b1c251a8e04586a2a6db1c3c34a8732a6cf13b42da5343866e192419d532f80d20572993c86710f613042ca850091db23b43c9531b80c2055a986c6710eb54c16339875a84c740a480a826320614b0e2d6859f0a593dbe3318f6ea53f13b42b7528b865e0f1291cc03d022d48462e783c5065e) (q (ReplayFast.packedGroup 6 0x506aa0bd33f01ca52d474286f5114e228c32b95cf048a505c2568684a82f573c1228f391ad63d3c77ac6ff0d013a1602888a301ca091474284ad094e3bd40ff83a1130e0af43b686f32bc93bd69ea89df1e7235ac7a749df9c1e011e02383e1079e277a742c0e50ede1dac77a88a3267e529445783752bde014412280e511464cfc4578375114e4dbc9ea8e490cae522c1a18987057a3d3c74295e927ba3b2c03095dd1e7222e429b941700ee00b475255dd8ee21db4aee55e99e9e1dc43b695d91ead5296ae78245294952d63b7876b1de94ede32587710ed60cb40ff86d11f554a9e03093449deb0cb4a9b4e5b819239ba452c7051c0d228e0728275048a07a47188f0d1dea57a472d845d008e5374327866d0cd63d8c7ce88a31daa52d440a88a51d1e4a9c9db54b580a252d272dd5e91dea039413a8e311e1a0144122877107c20f5c3b68f45006257cc1698e8f0dee193c72d55f381ca09d47188f45006257a477a8f0d048a57d49db881506ea56ea9dbc0510ee21db4af98f9d0cbe088ca4582bd0dee19b47b193b710c21f5cadd53b7917250a47be818d276d57d6af48ef501ca09d47188f0d00a2091476a80c91cd24e5c3e686f52be6502c7ce55f38ee21dbc3b6866b25b21bdc1a182bd043d57a677a80e504ea38c47868051048a3e549ea881506ea57a47a295ef806256eaaf4cf0d00a23e549ea8815296b0dd49cb93efa7d639a29dbc53700c21db41a18749282e2bd40bb8eaea54f0184015802d1cd24edc7574ef581ca09d47188f0d07c20f5c99f8f452ba212ac7be8d6b05aa3e541618f0d07ae0f7499c8e3f1daa0ddc7ce834f199d35ae3b883e107ae1db43368ced854a0b4c37b4ccb8df62ca24efd3eb29260ada4e1c18100f124663b7876d0eb21d6c29b834329690d167b1824500ee01ccae884a502fa56146658f7c81cb09fc0728ced068a0f3c2d383d707ba16b40f4863f28fe2464332866306de270c6b5856d2be2112c4ef8ef515a6353c1c08d6c9deb1dbc1e7876b07ba16240c58ef49ad757c43b5876d1a9e369c6d48da11b3e1e943a48fca93bf4a9c6b649c387ba0f5c1b781e90c7e51fc4e1958513be57ec7ba49df87ba0f5c1b783cf094a57c422589df27de502428f833b2bde35ac74f95e91e2d57be75f8fc52bd311041898d26a7df3e2c6b58f0893bf011c1f083cf07ba3e34a04851f2926132419d82b71c1d270e1ee83d706de0f3cafa95f92be2112c6b595f71ef124660f4863f28fe039467683450ee21dbc1eb83dd29ba188c4e18f07123257bc4ef836f2be63dd24efc76f0eda582a48cc76f0eda277c3ac875b0ac2051c48c8f5e9eab176c7aa49df9e0e0f5c1ee836f1eea0d1c4ef49c3a7de1284af489c307ba0f5c1b795f30eda29bc3b58a6914b61e94af88f1a938709141f083d70eda3c64b0182d513863efaaf4d3ef094209143b7876d0eb21d6c29b8561028e0d0ca5a8f091233061c48c54b5a96a22e29f7c2450ede1db478186612bd23d5c3ac875b0a6e15841a195ef280e4fbc4db55e9ac0e3c0a072d5ff19da0d140f48e310c7e57a4a6e80e4abd338741f083d707ba1994331836f1c820b54af48e3881cb51fc7148e1d0ee21dbc3b686232c12390407295ef2c1715843ac40e58cc2017c122876f0eda1d64072875aac133874b03c3d707ba1cfc1a3836f13d151fe3b8876f08be51fab02c7710b620f8c2d3859f1eae3ce422f9376ac03061c0be8eaaa843199c13f4ced99da3c7ca6e876d2bfe3ca433286631e663cbcaf88f350e025082676c27f1c42580479184a11dfe09141f083d70eda07a431f96050cc60b547978929858624a4673cced0dae339ab02ceff048a1dc41f0876f07ae1db4311960305aa3cbc4e1c2c3138624a2b01c76d1f6d270e4e186d714b558063b8876f03d2117caff8f290c7e51faaffc67904fd57f699f8f0291cb014447255e78ee21db42fc5555895a555209ac05108be1dc43b7876d03d2537431186250c92579cafe81350ec61574aff4135826a3b72affc76f0b4e1db42d6875b0ae157f6af3876f0eda3b547ce8f451f3205c43b1803100f215743e78f7d109e397aaf3c76f0eda579c7ce8f450ec612ac2ae8f7cabcf1dbc3b684af095a3d5c79e94818aba1d8a719c5b92901332e2908eae88df189c2374a098eea17ea1a2c3dd07ae0db41f085a70b5a09fc7b28a090cc6199c16a857719963ccc78c8edd1f7e0d14af34ccb87ae0f741b68ccb1c6657ee1f083d705aa3c1caf48f6a9c670f841eb82d50eda57ec7628f150692151471955fb868e57ecaf38edaabf70d1c6afc5451abd332e1f083d705aa0f741b68eff1d8e3c8c797834f0a8a332a6b5c3471ad557de7ad84a11c8935ae3b5876d1a8a35a43d38d6a941307a41ee83d706da09fc31f8f650ee21dbca6e862308be0f741eb836d141257d4afb95f99c823dd42508f56abef27a41a3834f1d8d57d670e8f0709423c0aaf9c34713d157c61e783d70ed61db422487b89413169c2d6845f0aee0f741eb836d0eda277c5048a1b0e923ccc78c83451db957beaf78e2d1ebe128479e55efabde38942528f38abdf12742558e289ecb1dbc3b68f64abdb148c3994ccb8586332aaf2c76b0eda1ee4af295eb9952345c1708d84abd30d1caf3c2c3199d579638486ff1f85578e3388340abc3169c1eb95c0abbf) (ReplayFast.packedGroup 6 0x38b40be88a726de0884712845d0c9653749c7822d0ce638e4720856d0a724dc4224843f0915088601580091c5a02e42cf85ad08ca08843248e3d0a56515a110c02b01ca09c4718862b044202e422b87710ede1db40f483451c6a28346d28a0b271e188c71c82310ce61a646a6823d1c810d163b8876b0d91088601580e504e238c43b8876d0dfe503471c417da78a1a243129396801302e40728271005638c432a8245005a3894315800910be22bc34187090bea3912004c0e504de0f3c1eb844903d21dbc3b8817d01ca09bc01582711c6202e42bc802d1c4a088470a88b11c8218ac1c980090c460d1471040099c4a0914ae188ad107a229c31586551c42115c1e783d70ed61db411682310cde38e4224843f0a0a52ec9b8800925d614fc2dc8d790f161d246a38391071a05e469f4505891614145008d4919ba1d1436f87bc8a0b1d243718cc08917360c3718cd68727388412287710ede0f3c1eb876d0a6e122c1c98623045a112421f938f1c72336c3718d8c872738841e783d708920d1621f89fc844302e40728271005638c432a805d113a123c72085370fb505f60728271005638c40168e250c5602e432a826f1c42115c12286450c9208241038e351c7a5754454884f01e238440be848f0a6e088470a889d0fb63902110c84f01e238444618e8503160344720811b0e1a13c4390846d08e6000e3568003114105f632a805d00123854278818b277100b6072826f079e0f7401640b981ca09c40158e3104de0f3c1ee849f09463894716802d805a5612015c48301ca09bc13883cf07ba02e401584a52ba256147be802d8a3e148419d89de8057039413880b900a6120c0be802d10c21f5c110802b27dd00b605c80e504e205f4a6e8673046608c4327826f1e5209144db8537005a06043e989df107a0c2c1c9417d81ca09c405c826f00a6120c7a2803102fa0886072827104de0d14794417d8f9a4dbc0be8f9d04423e5428285f528523df2282cf29079e0f5c3b6844b1f4211043c58d8c84431dc43b6940c82fb1dc43b7876d0ce61f6c3ad8537045226dc32c86f71f2902e607282450ee21dbc32a84a701721174325938f02fa1dc43b5855b269e1b247d3417d81ca02e4a6e8673046608c412284a70caa229c9b789b70a6e22bc1ba802d80a601dc015802d0442048403d816327d605f2110d3eb1cea2274727417d9c964d1472740b9894e195402980e504de091405c8f1f02fa52dc384868082fb00c4ac140b99146129c32a805301ca09bc1228765017200c41ac82211c0a1f740be8504916315843ed47dd894e014c9eb87092be23f22110c053048a1dbc3b5864904420cd43ee95550f9e213c39984f129491f761ac8031094e1954029876502fa3804282d5c31cf622a4453884f26de52943f089b70b72137c28284b50ba254ba110c76f0ed654da05cc8a31ea602e40b1818702fa05c479e8ea51d96148c99840b9894e19541228221017226da110c8b110c102e629b88a31ea6192407284a70caa014c12282211d963a147ab94291e7a1f7472e92bf115e0dd403c802d1d4a0cd405c52bf8ee21dac95f938d1e951f76253876f0eda00ac03d87dd06ea3d2c457934f1e9e3edc4c64e858ede1db4339836b0ec5088629b876f0eda22741108f569147129c32a80e504de0914451948d115e0dd403d81811e3d228e12284a700a600c4ac1941c8fb71dbc3b682208d0357c479a42218ce61d62072c24501ca228c1108e1d267e3c0c25686811e0e525c454884f0442228c70e933f1e0612b407282450d023c1c1ac8f09296a3c5c0788e9f00865294278818f0656046c0688ec500a622bc1ba816b2aa9125602184948d0312b43ed8f09296a3c5c4528f191ce222a442794a509e21a02452c76f0eda3a123edc45f095a1dc42d883e30b4e167c0f487db1e324ddc32286491e223c5c38287ff1cbd204e45486888fb712b431580310ede1dac32987e7057622a474f884f065652942ba84f12a3e3c5a340c5a707ae397c0788f091d3e010c195818f02360344ae04221848a228c32b88a501ca1a0445386f504420d0c9b788a9296a38f431487db1c5a204c714930d09523eaa986ce3d06863924720870d08be38b442781e30ee21dbc2cf876b0b5a07a498694dd0c463894295864508aa13e471a88a11bd21ab4236530d87c20f5c33682d51c720b0c6744e498ede1db498648138eda017c25193ff117250ec72047db9146229407282450cae1a0445386f51c92383411087db1c824f7470a88131c52017c09593d5057a574c71c52d9893e03c2409c0610abe538c1f083d70eda0b5471c82c31a3e1d2468842218442501c15e82c31c52577471c47db8fb60d0c1b288131c291f6e3b7876d0fb64b6471495171c714e5e3b8876b0e0a1b2471a4681914a1a047d5d33f1c491a0645288a30cae091431595c30d0238a437f8d6b1c713a16338855d0eb1229607294b511463a1437a88a7282e129c12293b7114a20541ba8051272e1dc43b595cf2bca39c4739938d1f5557964518e850dea229c1229417094e014407293b7263a229440a8375272e217c45c85370eda5794af4875d0cd60e5caeb83bd1cdd57a63b8876b00fe39d49c6c2ad271957963b8876d0dda24647df53b791463a1437a88a7282e129c45288a301ca09149e28629276e277aa52c62b095a)))) (q (q (ReplayFast.packedGroup 6 0x4dbc37a87710ede1db44b58c310c4619cc3358f031e9e4e6c371812a84af0024ab18649005a1dbc3b5873309e211cca5280391c2105a61c98655044e00b428c868500bb0024ab186490caa089c0fc802d0ede1dac0b48f331e3e3a8401c873309e211cc426936f04ae22543ed8ec70a6e017424742579dfe0964710416984da095c70e80092ac6192401687710ede1dac0f48e411c22225433987330fb63854311858902d2242a28cc02d1e6209a4342422783f201ec016855d296a089c7cc8fc50caa573c1998f170a32229c12989190d0619ac7dc85f50dfa3f2228cc3331e2e017c32a876f0eda4dbc24785370eb219ac5ad8fb8844f1574a5a81f900f600b41138f9d1eae1954ae78e410bea3f2c384867f1152213c96c941b1d7e13c40c784951eae390401894b500f63e74ae78edd02d63904135934c86671dbc3b6867306c61d6a113c55d296a01ec016876f0b3e1db42d685f5066614cc11386550a321d643ad85370ac20d0c1b185ff1e063a7c76280f100ba532228cc02d00f615742fa83330b3e16b4a5a8533044e19cc33585191e063a7c78d8f1509fe398a28cc55d296a00b403d85f50666167c2d68533044e1db42ff83430eba14dc45c885b10be213c45785188bff1574a5a85f50bfe00b440786f5109e229c28ccad10a3117fe1299406844f1db47a28eaf01e213fc42686f526de17fc32786730cd63c347ca805f11724e6c29b82270eb917fe3b7876d0eb21d6c29b836311723c32199c07b005a0024282832b031e18943038645075e0d941b183331c623c341288918866719543b6876f0eb214dc2418333091e217c457867f277617fc78887031e3517fe12c89188abb07e403d8483005a00243b785a70b3e1db42d68f7d1e7a3e2c32a94b50a563e242ae8eab0a0a181c3ac93a70eb51576241876f0b5a1db42d393a91e12017c07884ff109a1bd49b7939b117214dca3e875d1f0e089e1a182270dc61b6c6f3453f985e30a438f8c0a88db004c007836102b9000e315870d0cfe22a442788c3294a11cc2368721000638d21c9cf890443192411041f983f20e4c2d383d7005a26b403a876d0bea3e1c290c0c30de5093e2fa8f7c83f30e4c03d81f90a423e5403d848b1f221dc43b6824f281a3c32127c70700f600246248707005a1dac1278f29296a368c3ba8f988a4307e41c987710ed614fc7a7852129da3e9a290c62b0cba00b4004876b0eda1c0c33f88a9114e4dbc2908e388a7f197401687710eda1bcc37682bd0cde14fc453855d1e0618ac384867e8abb00b4568453f8dea552c0048e1d0e1209ac6244521909e197422b826b136e00c46268c4b12da11c43a086ad114107e61c9807b005a1dc43b68fa11f863d6c315848b1f6a1c1437986ed057a19bc0fc8f1a89171dc43b594ec8727122c37f83928a333f247ad92d91d8114160219566891701ec7be85f5005a1db47d0878b0e023692232c5f51f410e4e0168da0844300243b7876b2ac608821c8cfb92ac63ae21c6cf5700fe12f473a422d845a1b6c3718da4845b366436c8d9484434b0c399402d80f600b2072c0510df60944594402d81ca00b499f95d081cb0394253849f1f5503960168e29095a039479c407b80121a4a016c22100f605f4016933f1e8900b603d84af045a09ac0164345a7ce3c0a016d33f00123cf41a28f53005a3c0c466806b27820d0ca5685370aba3d3c7ab86511dea1c34a7e402d8432195c0288d6b1e9e3bd445386f529160d0c99c802d1d960d3c7ab434588be120c00487710b620f8c2d383d70b3e0f740f48649296a02e49bb960506de3c7cab58f02845b01ec22f848300121dc42d883e3079e169c1eb859f07ba07a4312867b01724ddcafe933f1e7a573cb0294b50bea0dbc78f8f5b08960d1c2208c10844301ec7d540e58012011e0238e1680f701ec25681e9044202e42548e1d0ede1dc422f86230cda169c2cf85b107c64ddc7208e2d00120f5c1ee93391c2a0ddc1a78e391c3a0f841eb82d504a60392110c07b095212b4104c6490c8a181c31584550682549c025806900d6385470e8e2d1c6a38f470686571ad638e434c82c904122294720420983c61c341a78605102e089a03dc17d00f638c20bec1e90c7e51fa03dc4ab00120f841eb8f7d114a3e7499c8ed500f62334786834f1ad63e5416a825101cb0b0c5fd407b914a0f5c1ee93e706ed00b63b7876d0ce25202015c8cd124e4f02004c0e527ce00ac00480e504e238a47b184af095a3d7c0168f3880570024072826f04e20914015807b1e463d8c0be800900f603941388f630ee21db437f940d1ed5081e02781712aa901ee12280e504e209bc01581e901721914324822100f619d41048207045a57820bec17d0d1108b63b8859f0eda16b499a852b045a0d1438286ff0dda3e9a116c0311e523e647be822d117615d21a2c031068a3cc479287ff0ae90d16a8c822d82c64ee4b00407b844200ac00480e504de09c412281e91e723c7c7a28675017219147a587050d1222bc1ba807b0bfe061c76593351e790886015800901ca09bc13882450ee21dbc0f4845d0c964e3c05c8f6b1e463d8c37f802d1ebe1a240c3957882fb22bc1ba851881731dc43b7845f2b3100ae00480e527ce38a2004c0e504de09c412287710ede0f3c2d383d70eda16b4241802b1c62388432a80b90012) (q (ReplayFast.packedGroup 6 0x78e185873482ff013c4a2417d87fe4a920b4c5e10bed04d609f94c481e307540ec8a8880ef00d45c440478a5a2a3c29740358cfa2f82016c7990dd900ae01d84728013171ca8440018012011c00040179ed63efc29c8f8680071d246284001802e00040018e3102fa38a2001c001006a005c016800900063ce47b184550c5e18fc01582ab296a3aa47b980f1109a1a3432786630cca19a47b58f751e0e1a6438681e30f7900ae00b800907ae0f74791802b0cca19a47ba8f0706de0954ab5402b802e3c8c31f803500121dc43b7876d03d2188c13389710df61bb47b540038002000c0be95e71f2a00b400483e107ae4f9c0bf8f0c800705f412893e71e19000600b800100063ce4af38f4e8007000400187710eda00ac2fc8e388057005c7144003806a005c01680090ed6000c0158077296a3dcc09a85f51ef21dd41358c4a826b3dcc2cf85ad1ebe14ac27c8d9a80ef005c01680091e4609b4615402b8e0a00d2001c001006a00b40048003296a579c7dc870500621154313876b0eda00ac78a81e30cae09640288e0712ea22a44538f87109e1bd445287e1291630bc6188fbf0d5a08f2015c8cd06860d8c7df86530e1a19fc45394230e9614dc9e04003800200d431380032bce19e4016800907ae0f74797826d00ee4cd4015836d1db63c546098349026901de33a86711e2a23947df4003800219e401a802d00123dfc03b86570ca61c140b4884f0d1222bc1ba80031e4a3c247c5820726323b420b4c6791efe00b440940778cf23dfc01a802d00ee213c454855a80ef19e47bf80350c4e00b43b8876d0e0a1a0c4578375000617e47c34003805a397c34380091e3e3c94798884b2ac63a82000c1690ca200d437c8627005a0004712826b0d06229c37a83450586261a000c1690ca200d437c86270d5200b400486bd03f201dc70487231c7a53cc22a8651005a00240788e110a0a082427c857500060004720931d25ea387203bc02d0c4e1af436a86a9001200c41359477115222bc427837500ee00b400483e1079e0adc7338e7301e2392c1958a9e83f300d401686270d7a05a433c80091efe51dc45488a7115e213c37a837503f2382472c8031040e1f847278221057a0b0c4088e54844301a40188651006a1aa4016800903d2261c72a8675119a02e498c933926120d0c324838d1cca14dc4298e7283f300b433c8f7f28ee229c45e81690ca200d437c869900120f841eb8221044e0eec0fc86e6844f0af416188111c390886004802d28ee00c436a8169115e0dd403b41f98daa1b8c9f382d517fd01de1f083d7019256ec03b82d9009a20447404169806a189c00b802d1e721af4730816928ee22bc1ba8e290062032403b804d1d1105a600b826b1c5100d600b803509163d9a01ac02d00121dc43b781e908be05f40b48f451f22084c3228e690172188c01a8f0d0c9e19b47ca82c31c620944028954e82d31dc43b685f902d106562ba92e926bd05a60b493e70317094c1358e1c82d305a4016800907c20f5c0f48f4b1e9e191405c8f0302ff0b541618bfe82d3117c01687710b620f8c2d3859f03d205a4aeb94770c8a02e49bb94991f7e52d47388fb882d3229c37a88a9109e117c01680090ee216c41f185a70b3e07a40b48fa70426191473780b926ee00d478a8fbf27ba3b6c99c8f87109615d41c84169805a002437f8c2a80f71ac43598c92802f005c2bc822100f619540b480170af200b4004876f0b3e1dac3b685ad03d214acae7818b1ea61a1445388ad26de20f40bf84fd1d4a389429f9429136e0c2c1958f570a6e15f478f848f071e181ca02417f8af216b42cf852b02fd062e03d8169002e0d640c584f91c79062e00b85790b5a167c295816902ff0024620407b82d2005c2bc807b005a00242cf85ad1e8a05fc2958f9909f230a20bfc0170af208820b4c0170af201ec01680090ede1dac0b48f451c62014c0c586492ac64b0c757873b10ba05fc27d832d032a22347948f9d04aa4c64786418b80f605a47a280170af200b42cf85ad0a56515c7cc416982d209ac712416980f6005c2bc80090ede1dac7bf81690c92558c19692c30e7505a600b85790b5a167c295802d28ae09ac71e405d8a723c6200bc02d03f2089c02e801702d23cf479282691e4a380c31486550eca523445488a7115e213c9b7837504ae38b20b4c5f5002e089c0fc807b005a00241e785a707ae11340b48f332b8230b44588fae82d300b4004876b0eda30b46d48da71ada09b43d38e44802f07e403d8f9d1efa00b43b785a707ae1db400b86070eb21584ae0401783f201ec7ce82271efa3d1402e802d00121dc43b781e9002e05a433986231efe25aa0b4cf29005a3c34718805f0062095448c866b1f2a20dc74781690f9a270a0b4c6f526de226ca0388b91daa0d0c29b818b254d005e7948f450e3600243b8876f079e167c1ee85ad03d20cec2998eaf042a0c4c27f8017181a188c718867304aa3c3202ec22700f63dfc02e807b044e3df4004802d08ca3ca41e783d70f4611042258c1a80bb089c00483cf07ae01743158f3d1e3e09a42fa844b1eb61104611405d844e07e4016876502d222a445388af109e4dbc1ba839300ba3cc47028f5304d238f412bc6550062506c10389b7091a11c426f85d1096a16e4443405d83f200b400481e90c92017412b8f57091f) (ReplayFast.packedGroup 6 0x391479a823983022662117c3431e6a000477e8e4504c200bc1eb876d07ba3c6c1b7836d09363de4a03880f102a4cf41ba95590d1e3f247c686570ac207eca2d862d1f41018e79a80011dfa3914130802f07ae1db41ee82c90686187c0318f1b06da05540348f79280e203c40a933d06ea55643478fc91f1a516c32b93f31f41018e1648e450ee21dbc2d383d700c608bc03582391ef200743738fa1094e26b2373cf3500023bf47228261079e0f7431d863d2aee3f24afb83111815187e1eb83dd06de019c1b842c99e6a000477e8e4504c21dc43b785a70b5a0b2403580671ef23b7c30f8fcb0aee0d242a28c151a9608ccafb84a7003a18f47d0461f8ede1db498242c98c3e3f2c16486c39c923de2164c61f1f963c6c79a80011dfa391413087710eda19843618815025654c415e8edf00c23a6416495d91f851b0e78d86610c3e3f2c79a80011dfa3914130802f0ede1db41ba88550d1e3e343618fc92ab2200437a812b2a623b7c03085611d321d8c164866b1f851b0e3b5876d26da4fdc7b284f11eb652947d0461f9e36012c79a80011dfa3914130802f0ee21db49d0880f102a4cf442f95591f921b9c03080691d323de436188370c3e3f0c4bc827c8dcf3cd40008efd1c8a09840178f1b00964e8440a83751dbe05c403946c39c8a50a4afb93f71f191ab6000876f079e1dac1ee86ac8d7b000477e876f0ed60c2c18894131f911ab631d86c32825195e0008efd0ed60c2c188830f1f923ec4760461f87ae0f7439f836f16990ae60008efd04ba3912150cf5b1f6a000477e83e1079e39dc15c82a11905185606a92c7078e4a522adc01f29e253ba27dc4e50b0e14aa239c01f014a5212231d0ff1fde0594801445f9546303c1c28c2288bb2a2454e81d514e90eee00f8645131909b600f87e3013508f600993d0803f08f430a861f08e60684231826d0b1613ec2e492b92a861d6400f813f0bc20eec39d92c50e823f1200fc01f08e613ec537401f88e6118c523807504da08f42c5801f08be11745278a5b145228ec23386d7108d11ce3ee86570ab611cc3ff893c8caf1af432b455b8fba1b9c13686ad0bc20eec3dc855a8fff07541dd895c8caf09b411e858b003e1ffa306c87d10d1118e5c0823d0c1a187c0dd865708c51ffe2ef87fe8fc30f34abd92f68bff3b7c2a28fca8a7f10d4467448f8bbe1e6a11ec26d0d5a08f41dd853f0bd217fa11ec6ad047a123c52d423d8d7a09b411e858f0bba09b42adc5ef0ab508f613686ad0b8a1f8411e87b90bd217142ad47ff8f3e1e6c21995488fc31ab40d181a10a7d1f7e219879e8fbb1ab44fe47d38db613623b2c4270ec91ece21492e28f3302a41584765872a20ea3a5c429284d1d1679b824b04ca47a23a0ca6913aa1c7c5234721853a3ed2356c26d0bea1ab2343c3e10d0d1ab613685ef0e4237bc354876b04da17a43564721803e114c136872108e7296c2398a688e7727a45378749149d1cce2dd84df01d634fa390c5e90ab51bde12e824704be40c2373c93d03aa2572370d17d04a2405a36fc39d29611b0eaf683368c970fec32546a3a37a094c8c5463387fa3a44a44446388ba118c08286328d13416c35190668c370fdc238d53f0f21007e7db826d003e186c35e876d0bbe1a242f784708d13171c34483cd25ed1af62fa826c8d5b02dc962461b803e186c30686cb0d523edc05b86888d47127c83d44718c36183436592c5000e11c452f899d0d6a28b2230c8211002112a17bce130a460f1200fca5b1f6e09b430d861508be007c22e85df0de210dc14585f50bde08f41e6809b016e032435482d325ee0acc230935305ee15763838f9e891f123c534453f8a7e157449046898b8e08f2343c00105651a1600083e1079e0aca341c42d0f664bfa340c0c329c119fe24284d28cf710cc2f381cd15360d94228465189961942337c1150a65189e31392012081196618486a28caf103439a465587421142328c6cd1ac9193e20681be8c970e54a2c46338b9a14ca19dc3fb067518be21c94a28c533a4c35888dd10d6130a313d595094e12b48f94605874611422ffc76b0342173c96245758dca1b8219dc2ff072a0cea2aec53f1296076447c455b8ab64b1422e8f5908be3ddc0d186150c1a01d424f868b1f3d156e509845f1ef21174afb453f8a7e241c0e9892c8a7f075c0ea88f6891f1eac4fe4461940a283430d860d08c2118c50b86c90d62001c11e85b5091e286a1ddc5c70ed6118423183ba8a3305a403a44fb8342172411e448f8f4a3ed2246c5dd0ad90eee0d183ba891756d49ad44738f4a29ba238c471144a1ae44c944718d621acc4c443938bba15ba136c26d14250b2e14d8393059511962e485f6889b18c4ae5444b853a1f021ddc5e10b690e4e45a82f2868b0a6c856426d88ba117c1a2826d0723488c25284af0956485a1c7c49d094641421c6d007093a40121aec03b26e50d1622e845f0c2a18341a295870d1641a21a2c60d0c2a117c1ae849d06890d76306861508ba413c22f904d09461a2c82843598952417a1a2c4a90d16417a189c5eb0be216d2136c6150c1a1a2a133c40303fe1b0c96441e785fe100c5ee41e583ca079c3dd42578b862ecc648425587f6113a11ec76d0bbe4b12113c35d2941088634d869f05b108263038850840f18d401d88c50c6507e6029802f0fbd))) (q (ReplayFast.packedGroup 6 0x5c2fa85a70b5a15b46cf401787ae169cae08361135a06b400e83330ed61db42fa80170dfe03b43dc41e383c638a210cc4af094e17d47af41e3894617d471641bf84be091c78640b98b62169c2cf85ad05824fe203cc0011c320a7471a406380020f841e782b129561a1a015ce390002386412f862b0ee21daca3b88a9267a1f0414b86d10c8238f40158da680bb125c00e80010ee20f841e783d70eda017433380790bea556c0af86930d160b741228639056606fcaef80b909563e1c7778f091f02014403140b980023c0c7738f4f01723d2a0dfc0011c3a386471c8e3501730b0c37d829d18c101e63338cec80c70a74665405d803a17d43b8876d12f2007403180b90d261db43b585a707c21dc403c81bf07ae0b542d6856d06f21ee40f181f510160e841d3805c837f00041f083cf056616b42d3856d1c723e1c00b81bf094a321a0fac1f50432343c36b8d1484331b8c36d8df083eb374467e86d91b9901763b6848503ea0b0c02e8f0883eb34145588cc7297232e20f1c22d19ce33820dfc0011df20a747d340b980c63c1c7ba865f0d26000477587710ed61db41228e29005e014403c8f670c620a7457f88010dea088c9ea82bd1e8e3daa03cc6390d91018e2d385ad1eca08e41b285f50add007615c8219003a3de4031807904fa3e3203cc01d1ef201e47d082192bee000477e83e1079e167c3b694091d82132473b82b1037e0a6c0d58b2e80c701e47d0801d1ef2018c2d385ad01720ccc7b282391e360d9433081e30add02e603c8fa1003a3de403185a70b5a3f2c32e822f017215b478d81e3803a3de402f821900f23e840008efd0eda3914afb802f0c7a5024a178ec11cee0a6c0f188010dea088c9ea82bd0de63f0a0f1c0011dfa1dbc3b5822503ea078c7e4422f9f96086403c8fa1003a3de403182611dbe09f47c6822f04e63c6c72295f70fda520c760422f845e311213ec4a51c890986117821900f23e8400e8f7900c6000477e83e1079e0f7472295f7094a18f47c6818d28ca520ca178fc91d820cfc73b82b1062a0a6c635422f843201e47d0801d1ef2018c0008efd0a6e08bc78d82391f9614e42a287491f1a3b7ca03818d101e57dc99e946529063f241128ec084731dbc3b686650eb108be29b93510fb617fa10cc0791f42018c10c8f1b04e630b210cc01f003a3de403c8fa10ee21dbc10c8fc30cc608bc5078622845f198c0008efd0ee218f431c8f5b08c23ed210cc6d5043200747bc83e107ae1db416a8928840f1b8c61340b98b4e16b49a883330aed00ae01d884f267a00ac38f81fa80f300747bc8e45094e000477e80790c5a4f1425380011dfa014c017958280f3000412f8efc803b0ae400f80791f96018c3b8876f07ae0f7405c8f8d040e08bc7d08667286e18f4a048edf0b6600743118ec11e360ddc9ec80151c8a0d3c23f81670b12240a117c20700023bf431682391d8208bc99e88a900f23f2caf38fc30ca61dc43b5846f29ce3ed211cc207017255947c6422f80023bf401b876f0ed607ec112830b277a3f22103c0b91f1a081c11793391dbd08be2d383d702425702103cf5b040e3e842568e44840f000477e8f5b007602e47c68667286e3b7c722955b293a3a647da844b032b20241ba9374817301e47e585a707ae0f742d6857901723d6c0ca8edf0ae214f49e08f1b06ee0d3c6a584ab1c89065605c80791f960654aae8fa0832b000477e8f5b0c6e00ec031876f0ed6194c254819505764d7c7e48ec111520cbc0688189109e2304015803d09e2545415040b98172199c7d0822f00f202e433a86671e36098472240b980f23f2c1038fa100023bf431682390fce22a499e8e45005e22641308f1b03d602e4321872084c3000477e8fcb1f4218b43f3802f115e0dd402895568473081c7d0822f895e3912103c7710ede18f400e932a80f3169c1eb849b2b8201e47d088a51f1a19c43df87710ede0074722863d09563d6a03cce4509363b7c03188a51f1a000477e802f04ca013c0b984af00f21f3437a83331c923c6c1a194ae80c73cd47228063040e3e8411786c3000208e477e422f9f96081c7d080631c8a3cd40008efd045e3de413082811199098679a80011dfa39141308f1b04fa55aa117c62d04c200bc2538999278a353c1bf8806840f3cd40008efd1c8a09841e783dd045e3e340c382871f960b247e4833906221c3469589d11072081c2528f1b1eb63de431e80b88593007c1438fcb1c8a3cd41178f8d030e000477e8261005e1dc43b7863b0592188ca3f86691ef20cc478d42c9850e3f2c7228f35045e3e340c3806300023bf40f58f1b068e20e44ed830f09563b042668f5a850f018c7b2422f80c608bc7b28fca845f007c79a86bd00c600043b8876f079e0f7435683391a56348c4e8834706923c6c76f8669266a188c7bc863d2bed018e72280631f4208bc0f582c91ef202e40008efd1e6a00bc130834306da0a1c7e486471eb612b49e085a707ae5044ae0436d845e0b247bc86751c8a3cd40b881871dbe4cd47c64063845e07ac1648f79017219d40318f3500023bf47228261005e0f5c1ee863b0c7a3f247ad95591012215472f8f8d09324cd41b842c9803e08bc0f58f3500023bf43b883e10ede0f3c1ee82c91f4219a4311863b0c7a18e4abb8fc92bee3ed41598311053a319a164c0011dfa) (q (ReplayFast.packedGroup 6 0x155432881170e021c248959077250e45ac918925102ee02e23f0c5c70f461f823a6c48b0f461dac4fc8a6b146e292c20082c70e9a4b3c4dc8427016640b44f2448b8916295a328c61d0c1e1942245c7a90f461dac30b86210b8e29ac2ef87f10de2122c4ac888d07aa10cc3df85550ebd22363a781d51271122e30e86170915221e2ef879e90bf13bc92e4821804a18842fb851b1ec11b460d1876b1041062eac494bf031505a6443885f02d2162c2ee843d0c2e1884368813f02821d6c2b8859b26fd1b46368893890bf24e40b4862f0da105a649c81d512b205a444386170c4204fc3af885e910f24540ec893890bf187430b95b51d29214e2f081cc82d324e40b4885303b22452429c13f0da307544ac416994d61b440b48a4b061a27920b4c6d1127207540b489588da31e9c532416991ce235c49c81d9087a299436885c5122a16340b446d192720a2421e92b10da207a40f68c910d524a641a841698f7205a2428c2fd1589213e0908548909707ac0f6843510951c2e3d88e128d9729943d58a568c9f173c327435186a225dc4d182ef13650d461a8897f05d226421a8c2e105c627d20dfc6cb06a210a40df83a10e1506fe3658429037e1c2a19cc959122a074c49c41bf86a206fc36583c703de07a4427833886a31b2c1a884290e1726e44b982df13290d46365842713ca1b2c21489b910be214c2ed88510ece1b2c20889d1132a0bf40ce82830e161fd4419891502460dfc1a882c1038921863d28bb690bf217c36548518d96214442fc42b12b1214642888538d9610b421489bf133e0b8c53048518d96214421489b890a3214c3fa885090a71da40ce86cb084e104442f88530c42183c00487b70e7236fc4f28769033a0bf4141898b10ba263a42fc60f0c42275c4e280090f6e1ce46df89c9139a2176371885b816640b2429c99b2a7a27aa428c6cb084e1874307885110a627ac3668dee90a7176c48a812328d202cc51b4851932a29943db828512e60bb407642c5858a0b0c86846cb8d960f3c22786cb0f46005a0dfc3a104f1062e0f581e9031606fc779484f8c2e4ab2365c6cb03da07bc20083e5016e1aa46f746cb8d96265241ec2491073091430b860f0d191b2e3658a650d66295a368c83913a11b2e05b92cf0d961c2c4b9899505da295a365c3ff12720fec01283ff002a045436889d1132a245430e860f0d96039c00a8023053620f2368c025002a045430e860f03d2008c48a884f12fa1b4405589c70132425a427c1e901ce5544885484b81860b4a423c1eb03d21a8a41ec0ab211920ee8c8829b213520e638f8a428e1707ac0f4870a906f07b40f783fd2b1255ec1f2482188561004967481782f23fa2409c81302f6060c0c28fee9027204c81f81791fe9204e0c081772229201e403881302d605dc8814813900e3fd40b29008900f05ec0c1816f1fd11ffe0c0816b22911fb60c181852b651bc630e86170f3a1bc43cd47e78d9256223f1c4850fbb15ec4d247db85fa0deca1c46f1886e1bc23dfc61d004617a492e4753833a17643a9476388161b323a9c4b52ac11d3e0d0876b081a4b3a3a6ca370dae295a3a0c20104ed1cee398952484fb0b6413e82d28e5b0e3c826472b88564aa235ec019001e1af2390c7670b76206226dc5d1090a136a373c419082a359c3408ccc8d8710d406181c88d7b178416480bf03951ab605d801e8d1f0ffc2e484b70d1e4a5234bc7510e9a078a347d5bf0bfe38ea1ddc28b07751a1e145930b07770b4c96683bb056119862ef87b5085a1e72062c5e1018919762f1879a8caf1784a28801f0399194e2038782892f177c2e3879d092e1e7a318c5c911e518b6017824b00a2394ca45462b809a1a5a311c5df0de5187e12893d48bff021401e801e8b674a8c290c3c7037912662e385e1081a4a5425b94f128a20734042801e892f19ac97b869b023d11be032932c88c310943d2881c87bb1774a54436d8c8e1e1a1a4c69d0263022425d401f803e04c21a3c01f1de10cce00f8ec28663007cab7430f803e3c3a16ec01f1dc1053e00f814e8593007c78242bb803e1d4a15cc01f1da50a8600f8ee4852f007c3a74055803e0152143c01f0fc509f600f898c8147007c0514261803e53ba127c01f261d08e600f872a845f007c988422d803e523a111c01f11bd086600f93a2840f007c396411f803e047a0f1c01f0c45009e00f802682ff4cac30884ba817300c4250817e80bb0a2403a402ba5ae1e3a00ec01d005631a43588c6c80571ae43598d2c803b34c463886b51a79005e00e95f1002e017400e8e3100560ccc7ce93e71ec6093c0008ef304ba00bc4c0402b9e1a000413d8ef304ba0f841eb802b05aa3e541618c068057169c1eb876d2bce3d8c2fa8f7d094a086200bc05d003a000400b802b04f6078c05c85a707ae1db410c40b98eda062c61883e107ae0b545ff80b9040e3c5205cc00100a202e41618ef911f6396a0f1c5f5094e12bc0c583e107ae3c247af95e705aa078c7c34219935a148403a412980a204a2015c02b00ba005caf383e107ae0b540c580011c3a09ec71c81e38dfe0b0c602402b803a078c00b818b00ba000413d8c2c802f00749f3801703c6000470c85a707ae57044d68361035a38e47368e09043200aca558e24843300041f083cf056601e46454017803a4f9c10c801d0666) (ReplayFast.packedGroup 6 0x50b244eca6d09321e8c2ef8d650d52384c38d889d0b92115422d84590b7212fc434887d0a0215e42fb489d8a4629123eec4bf0c1a140224cc8a1082323144ad87dd082210d44a084190f5222bc49944358f624d6c54d866b2b6a1a6c4794411918a256c24c843508721044406889d13820b8c4d0489d8f5222bc17489aa8fbb256c3ee85c103360a24456889d0f624d6c54d866b06325064479489d85120ba444e48e590e6134a46fc76908b6116447248ad8fba22b417489bc8fbb076422b84590f461eac46f935b153653849fe866b015a048414495b5283223cc50a891b147a18bc65e8a510fba2922479d35b0d42186421c93fd0eda2a6c2f081a30b8e1fc4a818781258e158428784ee91cb174c9ae830c913b116c22c89c113561da420c85d71139237e3d48a6c91a71b5469448cf886e02e2462ca6711470fb42df87ab1145230e38d8500915f207443a88ae9147115422c88a29183108c55048bb8bae28e245cc6bd110a152245ac87b0a0522c6164893a915f175c22b84590dae134a456c45508b2223212bc45508b228f45208a1d146a25443d286b10592095c49948a9881a02e23e5c5db08ae116467f86d70f95229eaa284c0914b17540ce845b08b215f439088a48aa3116c22b87490aa12296442859091473a4c3588bb29143075449d489da6ba207244dc5d90bb6290244cc5c30b7e24c244ac6b1192122363588256910f1ed42fb484b8baa075c43d819d08aa116c35e8767149227fc28181d301be1fbc49f483d886602e22cbcc890b2d164622d8457024a1522285c71b0011141e28385910a1518b61a7862c8ec31d8491984a124ad1d8625684a724411b862e6818b0a651af622c845b10310e0635e837f0702349a35ecabf06f62b3234bc5c70f0d1a3e07a82608caf017c24e93ff27ea234a0a7c5e1029e073230bc5c729964bdc3c083c7080e191c3b081c68c2b10bc1cd93f08bff068430a85b48ab70bf46ae44cb899608246b24497862a3cac0fd43078c821a740134015802a0c1a23fc0150dc105a600a816888e700542ff442d802a1af21a3c0150d2d0cc600a86568173005405c42c9802a1a3a14bc0150ab5098600a8472803f005400f424f802a0d1a11cc015066108be00a8eb4829f00540a74223802a0b22103c015052d07ae00a849683d3005413041e3802a093a0dfc0150471062e00a822e823f005411140a3802a028a04ec015040d016e00a811e804f00540f14025802a009a011c05b281500560f5847f03d220f401189f908fe091430b81bf07fa062c00a84450049008e23f82eb0045005604e8015085920e612e9038904f09448134339904e094412e90be813b0ce404e842d88fe20e421640cf806e033a19cc1bf07fa0ce223fc47f12e5211e972884723ca092c83a484784ca09348194837880e1ce2410c3d50b521e7a3a2c08100651a8e3a286a2835f100c0d747e7a71216d23f0c437110d1efe27285870ae11e661018e828ef3010c2984763919a565a187c20b061d0c169f3827e85eb0c149bd40f3889a0a7417a40cf819e03ca3a7c6b92791148e1e2870b0a461fc23a6c40d2b151cee31d86390f0114860e581c90b321482378c013001e0572370c1a5044613da368cc23163e07545c4468798a2313c3d38c2288bb2e1c5c58b8316fe2e142df87ab0d6253943bc40f188ba1a1c57c80f116fd1a1e0e981d716250c1e217828b05a608d43b5840b060e088c0d29452860f102c3b5842f051613dc18386868d5b178c35646cb8b121cea016c66b00590e3e252838e8d5b051ca6f40b18b4602c230fc0510c3d0f762c383dc89331d3c24c44fb8b8a13ea346c7a9281d12560c484948ca3176ca3441ed87a607b230ec0651369125e3b58f2688d710bca9d43db880211aa07fc19d01fd0d56a658e8a86030f6c180431f80020c7a058c5af01610c9e2f3954c8543000419341ef883a0d520f6c3e1054105a69fd86ad29c102e63d884968047265401181692b120ce435480b7017105a60f481ed0916102c0b440b983da07bc05c861c80470ff40118338858b0b1487e82c123dd18763b594fa8c1f10dc1f2448b88121e621a8c2fd275d05a60b489f88673187430787e6813b1b2c4fc40338066027457f40b9804627e419c83c700461874307848b09960d4432886cd085e02e2245c339004611fc245462185fa544205cc0b90b9e1e1c3078621242254e41d6465192de0bbc4b1448b92d225bc49182e903aa2594425894288ff185c30781eb03d21a2c13d442d83d6211c123825f23d10ce630b82450c1e1a340f4833904a2091c129901e867307a40f58339230a09ac80a433983d61bda13cc6e1048e097481440b98c2e183c05c40238f6e008a05cc68b04f1009641b81be80471004227802500460b1c30e8617085a1bbc213801503d602e44df89ed043647bc36d8a3e817310b4213861d0c2e1bbc4f281eb13721b6410d91ee804b25cc3688651050a0ce2011c2c70c3a185c21686ef084e19443688955136624dc53089e10046086c4b7828503a6244a011c01503d647bc3718a32802b295c245801513f21b444ac40158f461dac30e860f0046171c3f080150bbe1fc437887bf0976155441087830ec61e0200ac7e10b8e1e8c3b5861d0c2e183c00a8025004653043a685dd1b7e17dc23f84bb0f7e162cab985570d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf042ea8499097e141c0978125123904be481833b0782126425f85d50a0e04bc4f7842702420c1c2de819b08220e741b392bd079229c445183708a0f0c1c2de819b1206115422d84570a9222e4442876710f629c42858500897f175418385bd0336240c278845508b6115c34186610e7e151c2c288850ece21ec425891b0a0644c407789d889330c1c2bd8a1087832844183833b120615ec1e0833b12060c1c22b84591c7656fc0568121134a29044818e3b015a0c1c22b84592b7e04844d285bd08aa116c330873f0a9a221443d850301d203bc487913113950f064b084530cc21b5439f889912a10cee481830708aa116c3b484990ba612fc0cd85bd0b2221e428385190af60f042c285030a0204843a480df01de1c6cadf89490676251a28cc5d30ed21af44428903060e2534adf8121078215442be89dd027e2422283c1c100ea12fc24c85d30ed20c1c2de819b03a6164443c81a91206115422d857b078216142818121025e1cfc06f80ef0eca06441d189d2897f141c24c85d30822240c18385190b6e12fc50189310af6172416488ad129e229448644bf8a0e12642e98903060e115422d860d033a12fc4328869110621f431485c9059253444a680df0af6140a314c903060e116c22b892f123e15ec42795be897f1044481845508b212fc26086b90126160c492949f123d183628384990822240c22a84590b22219425f84c10d521ae40498583124a0ff4a8694888b6f240c22a8459145624fc2c182c90126257c260819d0b22219228cc49908220c1c2e385b70af215ec28c45b79206002438d8def0d52174c183845508b6115c22c850110f221fc441859110d615240ce84bf024256fc4a7450794720c1c2dc84990ba6115c22c850710f221c426986d71445141e24c8507060e16e42bd8a028a0f0c1c2dd85b71206115453380090e36141c06f94d1127512663b48903060e095c24c89350f9618342dc8a208c1b095c48182c912a606742c1809308aa116c22c889110d6130451044998ed21044481830704ae115c22c819b0b7a126435e88731462135426980ad0daa1b8c4d78429264a4a9224cc2570931104612b8a4d082224ec31485d30ed2240c3db87a3060e066c2de88df0b221af44f388d511ce299c52c860d10c222044dd86df132d18a631489028823240c3da81a90b920b24a6880df14da211448187cb060e22bc2dd876708aa116c22c8a1112b615ec0ce8410915f240c3db8a66915b240c183845508b6115ca6883ff01be0d9c2818879110616442a3819d0e9225223b2c903060e23d448280ef0eca2402451c7670e7e1612422c2571499164622d84590ed2174c4224307860e27ec2c88a4514da1ed42e285df0bee15e412b8a4d1137198439f84530daa28e444cc45b08ae11642e884d3294e151a2c2c45b08ae1612314c7b514d9164612b8a4d1206226c44c86290f96291471b85910ed22844451895b122e067409288b90b7e289a2c8ca671c6e160c04984551bde1aa4508895b122e289c45185911f46130a44dc6291275226631488b112051f2e12b85d30bb624d416489528c53226c48186290f12095c22b8459149a22644ad8a3914b21f2c36b87a509a6299c3e492bd11d61e4c4f3489b8c52240c12b95bf027e04845228a4d13ce32f42e985510f461f1c474830c8c53240c306c19b0ed2095c5088a4d122e22b42e981d312b656fc395812114ce170c45c43c18ed2174c45c425784ae161c522890304ae18a4adf85610cc20f0430685c10b1615e422a845b122e03a4281887914da066c22d84590ed222ec422462984ae162c48b895b03a60f02306c3c10336240c12b858b0b0e15e422a845b08b2287c48685bd01d2140c43c860d129e56fc2b08a1d0cc228bc3b488fa8c1b0f0412b858b03a624321e0ca27078224ea291c5b90982183428143c1901a240c10e858301260b2412b858701da116c522895b14da265c51c85b90ed21ad43a943b9a99639343c042578bba095c2e485f71206241c513858301261ed416487a308aa116c22c83c10ece16fc2608865077222bc29189568773116422a85bf098221ac22d86290772226644d895a87830b2452e895f14e21f2c51e4257860e27ec12b83c114da177444c84530d061b545338a271276066c22a845b08ae11643b386b1097e219451c8871108a135c2ec80ad29c2256a1e0c0ed078122be3da8a6287830c1c4fb4257860e27ec07685dd11320c1c1e088af13e61e243b485dd08aa116c22c8a1d11ca12fc43288450bb6095c483c5c70f6e17da472c6a90d6237bc51e48af833624ca1e0c89911ca066c1e087a30f4a17dc2e3893e913316dc44c85f687830f0445748e58dae175c3b4845708b21af44724899860e22643db892b0b8227c244cc899127e17045154903860e27ea47dc5d7108922e622d8457117123e67b7868a864f538415283268f7f17743df4307860e289a47bc0170b6923ce249932d0c0e003c23e4307860e2962462c47d09f522b652688a38afe245a2b7d5e30add22862bd8a4c8b0b1af42c2489d878e1e7a291c19d0bb6211224cc5d71461105e23c94cb0c8e1e02208d52f0a050c1e20883070f52105c4578a38860f228c5338499113a0c1c2918a6c860f29b4206876b0b92068422a84570e161ec441e88cf1cf235949108601091e19c4387875f060e) (ReplayFast.packedGroup 6 0x179422b49a181662a824cfc68315e526762e2852e9337047c15a4999855a09ea4c6c98d0925265e2028e8701f606f613081bc840f081c3d042c78f6e0b1a4cac5d315d5264e205878727d21c9a192c3250e4d264620586c70c761e1a43bc47f001e0a2c1ea847f1c4621da4c7c67d154503360668acc92bb0ecc4ae83b0931b11bc4be498b88ce2b92396d58107221cb24c4ca7f159203bc55e4987895648c24bfd58107221c241c7905e92fb19b49f382d692331b6448c497987fa131c57a493d951a38ec55880ad0bae24f2460c4b51181247e48683d9123d24d631494bc8a9716fc49a44978c6a125a093c30d024e152a3a3c1270e921d1a4bbcba105de2e324bac6b50d6232ba4b9cdb31bc9152e3a4854a92e3400465f496faae235124b6d4f127720f124b5c30d176925a635a8d86821f22c408784ba92cb52c41fe828b05422424976890d075e1b24137869b0f65258e67f8ade92c32394a85495f972e1ae45f1495d885e4e4a4adc40901524b343648409051602a4484410f85260b5207ec10f01fa256605e80c100491cf62338b5c88bf35043c28c6e870f117c1c3873c89170a2c2454957971207cc5cc495587fe54d49d5826092a702a41504951883e13ca4a7cadd15c22a0c1fc893891db1ad47dd47e98d7237f2245c3ff0152122c3f488ec929b108c3b4953c92971bec68b4915840224524a0c94109752526acf80ca928f1ac435a8aac928b1ac435a8b9a92871ac435a8c7892831a941f2493f96ce2cec3718b74927b136436b86db157524ee5cf86d7174d24e63d2954092270114489487f89ca21fa06ec1a501b9148e2df8522926b1eac49a4811902208ea399c57d0e6520a61458828816316b405842a1a9620a2c21484f707fa0a8249bc6851d451b9e20986e6837f101c0df8782926b1ac487b4933851a0a3c25d4779814e0ad499f8778926329e455c8895156924be84e84bd23f516760748d2488af07a40e643c18bca13941e08e7d017e032418343c18b9a179422c80a50b6506de2f28457036e029404f833b03d2072a0dbc5e508ae06dc1e081e9067616720dbc405021a06da3a6c3490e9924b665686b1196524ae36c8d748b3b4a8c1e9859d0b65193e10b8043007e193a1ddd2dd116255f41dd49298cce15b2408c811292a0d842b94927a67e32dc159426b88b61a2a128c26b04a247a2492c26b04ba46f2491cdd31a2e1b8c6fd492184320ac248fc641067d23be1fe88ef056124761d3827e9237018498a42a185420ac248cc6d71561245e31c94488d7f178c35f49158856382c0a983af08911a5630586949227524c2668786920b4f9c48242f5856e2424364414d829a0bd2482d421115709fc455827683b709fc0ed82768e2b0f9448287150ae1244630394f6921f0694999490da2e60ad2485d303276615ca484c2b70c8a0ac2482c5ad29ae0f92365c5cb0d950d5623c864706a9240e04685b4920313942b6806927c523ee33385728aef0d042bb48f5ab0a0ad243fc40b0b3613ac3c1887f25ed15be0a085e50ade4f32472c1a526cd237e02281928c1f1db4145860e91774cfc31e82488c6f102494a462d8cbe18dc31648b98c9209ea3a6d3df0e9922c63508385811a12ea1c0c38507023512457c3190f3d0e161c08384915b05540a68024870b2b0c1c28d22914b349c6c5871f1af9228e77182b09143166ca94489b9aee1b8c66d48998832108cad247618aca05fc2da46898ec21a222cec59d0121224e9f382a525c5224601084ed24b9212e0a2884a90ff1b1c39c487b9b4e119c6f4486189761864308875a90a30f4c7c78218909704ec012484585620ad431c913e90730dfc42847cb9072462a3e1c1ff25920ad43be8ee28f7b0d242da47658036003c08d47218d8e1b140134719a8fa0b5236ec28b07fa4bb415886450a0a507c29846bda1021c9a314d2d708c1183636e8dce8b6f16ec2df8db08b23119c26045859a6e1c7c6ef4547a2ee16d2097c547025d154635886b3191d04be09788928a9b04bc3de4547825e1f0a291c6b10989148695593572801053e20285c9096e4a5401e80858862053c04294508a330f1423992e68a171b8c27a4507884e0e6ca1344d7a516114225fc6712612126c03281d0872b0e549e1449986764a8a240c4eb0e3107ae3b6879f10420f1c0f585b50d3a4bda22dc63b0c721d320b4c43902d11046020848087eb06eca3383c9078e029404f84108207040ca9183f504c205140c944598bca13942e681a103964a8c2d981e907ae51ea22bc4ed029603eca6744558272050c13044119e020cec11181c887830cec29043678a024de46c7433b817e02ec01243078316513212bd3fd25ce0f1423994e0825f240c18384f104ae0cec09783c114a624d4208836687830f04097833b12060c1c22b89410b92160ca68809301be28bc22a845b08b2148a22bc3c11136240a208cb490b1d0f06097833b08220c1c2bc83670af62864318892e86cf04bc19d841104ae294c3188934825f0c1c12b812f140e2284097833b04ae294c1e083070b7a115422d88b506cd0f06481830704ae03a407789112262273a1b3c367025e095c481833b14a6114c36a88731462115c22c84d70bb202b4a70895286cf04bc12b89030676294c3418a5108a61b540cd830708b6115c22c872110e6134c518412f8676)) (q (ReplayFast.packedGroup 6 0x2fa44b58bde93b735f42338d6c92d31ae44b449d9828e4aca4ebc68f078927561778be093a71acc6e349d19a6a1ddc6e549cf832e034408e49cd8d2609224bbc9af12ed01de03b8bc693974ed474a45898b12139418149c986f62d2a4e3c99516f118366f9877711aa238c3064659a6c219624e2c2e105ca2c3a4e1c93d2b3e4c8c05549c199421544652492d925a325244fc041151d1cb61788b18843f0144125889f043d0e463588d5a871f08ac0364359ab021cb41c8838f06b126fe9949478924b249470f425184a23ea2135c26b15e926f614982d883db4f040f682d693771b34ae685b4937326e437d86ff24d126e6938870524d507b616992dd25b619b40f647d18516100c3e844bf80d212fa4dbc9b70dc61b6c5f249b797ae1b645e849b38d660fdc4d949af935e0ba41708b96935f2f041718b909347184ca19445f88be34ba4d0c7491a451c5e38b83088bcf0fdc63744bf897e538c74a42cd99020b8c6c24295a9c2179c21c8295059a4a5c74a499f8bce10e47a68e951ede512a495c6e3125526563a48b4a93271b6c6bc498fa6c222c47b0498ba84a376a4bccddd0db637f23a0c741020e25960a0819292c700f4065428385fa106c14195048ff710843fd431d8eee1c7c077831c84b3096485f4919923240948dd82592311253e8319077093e41524a3c3c929a924f6009800f02c124c68218177222d246648c824d04ca40da48cd1e7049641e2460d021030646b2445c0111c8521d6375888b0f25216e0538ea69087003c08a482b9ff6060c89447d3926616d20a1c197065e064a09cc1430272047a3d9c60725b63b5a212c425134509de13b8bc505011d3e03381968e8f172c4c94741a986548c19d46eb8ba61d1a361c6e30901186eacf861a8c9f25f4995461b8156078c79045cf817a536a14cc3ef10560a643dd456fa78e032a27ac4f5030205b480744f5a08a05ac8a644d78f1e23a441a81ee898f511c1bb44c5881a173c6d5864e89031e4c43a867e860715bca61427d87a20f64181827c88230284425819687f71da426f935d0f250aee3e9931f297908e6205828b05664b3421b876d1dee083402a86eb0dd20aec2d08238827b1b0c0618137027a047c06543b984524e74414839f07710eee2f3843928b90ee606080bd0e8200921dbc0f7020e00921a3c34709010ed635b86ce872b15ec789435b8dae11c2135c749158503365778395019a09ac56b82891c7602b439582c903820d6ca4f87a3076a175c56f435b9c7602b439582890592070446083b50bae2ac41718aa684d72b5c1ca826b019a0ee41db880d07fa1774460893108521adca58828b0be617d400b892706b61394295852d065e243c8408115007a4b321adc075101a230449883fd0822230400b880d12621adc2f9828b08520ff43c48769016e2bcc1f285bf06b61b541dd83fb0b6a29cc54884dd0336225425a85d710850d6ea5887b327620d6c064896488231aa435892cd15c22a64573809319fe21242c843fb88e20fe454343b98f1217742e382c700121edc48389190de636fc1dc8075156e2b94233923f0e120b9c9188aa3255a1954a6c43b787f6251c36788c100ea2bcc1db88c1002e251c00385dd0b92160c049841109ca2e042da84b3098910462df841108ce1d3c55543b78b7e0edc74988d511ba238c4358963135d10465498adb08222aa21fdc7890bba171c1638def0f6e241c48c86f3041236fc1dc83db293a01d432a898f131648c21dbc3f907ee29da1cac26b019a25e45778ad7072a2bd43da821d098e36fc1fd89b915e50e561638683136e2aba135c0cd133e09ac4068395038238ec144949f0e5602b43d18aef132a2b5c1dac9190c360edc1da83f909ea2a0a1dbc7891d2624e446a887112790e56577885b101a253ca58837915ae2a5c460880d072a2bb454283f913410e56460880d15e626841db83f909ae54441ca8a7c93431ac42df84710dae2b7a4a7c8c115ae24c64988a9914e62a4454683f90bae24e2498c9190bb610943c888e711ae24c44d0894e90b70b1c954842710b62ba454a8add156a2174560485b92322bac55b8ac315be216c54b48c18f4a2bca26bc3f307f229ea135c26b0512135a30dc91915c2230455c426b933e033456b826b0c362bbc5558a97150e2b7c579894707ee170436b87a508e126d62df847092ff17044da461b858e135e5778aab05c62ada135c26b15e616fc5778aab152e2b7c4a387a508231b5c30d426b87fe160c00487b70996104426b82f701da01d4135849312fe56f226bc7b709ae0f6a4dccaab150e2b940ef8abe898b16fc4a384c510d62374a5e845e933f03344bc899e935b0a2422986610f6a19ac9b0867b0ebd267e0668ad7135a267c3b985bf15de2bac57a8aab150e2b7c4a384530132356c36a886510e219fc569499f933e2bc45578af7058e26de1718aba935b160c1ff821d01262b645788aaf0d6a2b8c1718abb254a0b1c3d18af70f0a16fca7249ab9f0a1e12066caef135626b414480cc8a471744a3143ed87da148c9418e92935b2b3440689ad152d26d604c8d5a93671b6423849af951629cc04c8d5b152126b60ea8a86935726ac57745918b7212d42c849ab959a0bbc55549a38db2268625a89a086331e7c3ce93610cd60c643af85552a0502e620380b88cff174425a867e88af) (q (ReplayFast.packedGroup 6 0x4a431a898103f21f3c3e6933d0dea07ec0958283280d1f762dc87dc939712d42dc84670fb927260768d8488ab519c082858d08aa064a465d26b24ea24aa299c69525c1102621184f287731e8c3f08a02829b313c62487ab1845030e46594cd0186198c48b868a8187232ca66883b08120f3c27b828b259220a40a680c300e9053641494cd116208a415283b904f6080499f895906b205342f485ef09d2146c28e853292d72d5c0eb8b0890e725ac0ec887292d72d640eb8b0a829b04640a6858e91a71fbc3dc48cb819220a245fcb770f562dc2447c1d9019921ce0e98bc290e3362c0eb81d9161920ee14594f9259920d63aa89f48edf0a2475840278ede1dc401347db886e071a3ddc8ab0d251cf61e3950c8d87174426f857b090a152233fc83b053a0a7c8484659896a22fc26c46218b923a1a306c9eb00e9175649e847a89ab33bc1448bc886f70e2c996954703250c364ac80ca852b2f9c5e681df17b504f609f828927fa0a5409b813c81df03bc186828905c20bbc68b430d81de0c340ea89d4861b0bbc5b8413da9c210e43b681a30c1903be0778b6f03aa2f7c1448d1105d20dea077c13d01de0dec2ea830d051213541748d1c89ab0a2409f81a30336170c439876d08724ff4a70813709aa103c14a860d8cb2272a26ad3fd026e538419d80bb0512178421c842d027e232c1dd87670bea0afc1748d011a1633d43068ce8857f10e42f0813f057d0c36077813d06f6175418680ef027a0dec2ea87ab0b8607545e98bcd178e174444a86b1096a121446a88dd10e221ac26a8d5b015a223a2eacb2d16f2175441a8b0a8bab2ddc2ea82e9167a2da45b18b5f0a9612d424288d510e21354310867e86f70dec09e80ef16e226846fc82890bc204fc2168dfb08724ff4a7088cb026e02ec19d8ca907761b0c2fa82bf83c606641d58201057d1b0e1dd8d631bc61e8c3ed4621815a234a1bdcb4506f634ea306c6b10e790afe13d89ff02bf3dbc0af413d81de1e2409e87a90f721eec15f8b6f03aa2f7c1448cbd1a2218346ef42bf81de04f43dd8621057e0c3409f82890d850afe3c487b912d6174c1f487a9027e0a2465e82bf199e24e46a9496b8ba60fa43d48789139227440ea8b9913ca2354471896b05e20ee45c449e5a97a2f324e8c1d51745272649c81d5179918865968621106b0a244f2462185e22c7c3d48b0b106a18841dc8b3c906b2c2c3d482bd143201d23ddc13d168a0dee0ea8bad05120ba465f413d81de04f4654430d83aa2f9a15fc19b07d210643b4837b05fa1d24186943911ce23a468587bb106a0afa361cdc31ad234746ec86c31b4d04f63c487b914062dc409e89a183aa2f8209ec789027e04f43ae8d631a2e1bcc6e993851f4903be4e880ef1342350c3f8858d13d126860778b45134207545d649a19a7634dc3c4842d027e04f4996875d134232fc3798d2b1a6a1b649a040ef939203bc2c687f11bf62de4506813d10e70ba468f40ef93d237ac5bc80ef0b7a21cc506c1d517d121ce6fa813d1a3e36a46ed898b0af621cc6e249e98816233c20585c70f624bdc3c186c529b2016ca0c848e9393283450d8419142e1ea450e89e903aa2da45b184f3015a0054310cb4b139218824f4c7a90f1227a250ec7a908322f4c5e686d7103a23ac3e4867f178d286e5ef81d516dd27a60ea89e916c5286659e8b691b261b6405988eb0f92136a50bcbe1142b07545b84a1197b207545b54a0d885a04fc09e8a0d1bda0ba46884a0da65a1e243ae8a110f522832508c7890de61d746d08d631a2e374c9c2934a941b1e243798419141a284450982e91a01284e36b881d090a23ac93187c90e9219fc6a94a1185d233a2506cdbd1b42358c68b86c31ba5274650689d0941f0a243d883ba941b0a2465482e918c527465cc81d51659227e4e88dd88c073beca33889f0c05282e2dc93268b97178c2e54a0781ea04ec0c94a05a2d6070c878455b99c632d4661855b19d50fb625a83ec86cf16ec1b34a0394061e9e3d38d850f4a3632501cdf91bfe1ea46c54a019b661acc3588c8c8f4f1eac3d38dfa93ff16340cc853107564b7c13d479391d61e4a4fec6b30d6231ea4fdc6d90dc63752041c0832b3927e61e381cc92c31dac4b049f78db630fa4fac8ad0ae127ce3348372938f271c5b749f1875e11421b3c46706cd22d69e38a9f037121ce26f867f08ce22d44394989a26e094c89e459d931203ac2ce4891912236320e4d32d071601940e449b78446072a075c0e701d62d4a4c9c69126590d9e38f83668e7b12d429188650e7924ee6c581d717cd24ae4db893b1741226649589928837226466e841b1a9127be1d5819893db088c07145cb8f2a15c2297c5cb0a5e244c29549eb887e189a4f4cb3d16d210945bc49e785d22e8a11cc76d086e1f4477b823912b21aa4363827d016e4aea4d9c0a105161f4442582632531254e1748b4109e62cd21f8c7a51365087e017821e863b0fc418e432587b20c921f6c7ab07d9049e2e981268ab716ec2ad48918a6e25ba1c7c0c1071d0d1e30583468917254c24547d1814e1f4238bc0db0e2d185e0d2889083d707ac3cd44978f62185a01bc037092d27961748b3c93c34b842b949df963e0bb45b8493b936e24ea1a2c345053e42521a2c34523590c26912912709fe49ca15cc309057127761768b8892d7) (ReplayFast.packedGroup 6 0xb243958e3b015a0a5c21581c905121bcc05a41e58856072439582c900b2079414bcdf316de37d46e783f90bae24e46dc41e58f460a243798e3b017602fc05695bf02421cac215805903ca04fc09a858d03c606641bc83a3052e174405a8dff1b8a0aec6a140b58846284c05a42979bb635641a88d3483cb1cac16480590146049e6ec8ddb16d2174c1fc89391b59028e3d182890de638ec05680590db6028c6d48423016b13cc6c840a3890a17d4066857f248d01661448059012a10ac05180b50f461ed400b86f30372072455b8d1f1a023444674857f024d06e62e28e3b017602fc2f081a302a613942da84bb02fe1864308875b07b9049e24286d70bea491a05ac0a3012a1cac1448dbf293e1b3c05a8d1d13a61bcc68f8d010f4a1b5c94640b5851219ec09740a38512342c04a80a3293e0a2409389d300b2033416480b5167a33d425a85bb01d20fe46318099252104be22993db0cc1028e0938767012a38ec05682c905121e8c3da80b5025e06e42dd80a319f22d0466884b5112a066c0a988d50a463452051c289012a38ec05687a30f6a016406680b5025e028c6888153199d06e614480951c7602b43d187b500b2033405a812f1a1a332405181531a0d04be68f895119e9049e04a872b05123472051c769012a38ec05682c90512174c395812f09be028c3d28d03167e33dc36b819b0b7a1962051c12f09be15f409380950e560a2468e8ccf0e6625c204bd2e70f71025605a8095012e028c1448d1f00b20334144868d11d61f2447487c70bae1b5c6888ce90afe121426d84d3015a165442794c6812f0a240dc809719b506e602c8289156d025e0518097051206e46888ce90f62347414485e11a0217442e293fd024253843b681a30afe12140f2854f0a921cfc26e8e95116216d20f2c289110a235c2a58cf4837317842e293fd097e10e414481a30f3e2a6c75885f719d219ac30493a52a061a2c1b2850d13d5025e04b812f8512342a051c28919b6016404b80cd051207640518b3705de203462e40a385120f0459e409780b20a2455b8097012a0a240f24097812a025c051812f02a613c402c8289101a06dc0dc8a03052e0bbc62b4297852e20e41778c54852f0bbc63241b9836e17242f0876b2a162584973874d0c2d04be144812f16722034243412f851201640ec8ab28147025c097805905122adc04a84f100b20a240ec82970f562cf40d185e1051210e40a980a31dda538405d845727fa052c1938f8f0b9206dc1308381075a06e406f80450ab6189c7b787ba852f0a24a7080bb27fa347414b8b3c83cb076459e412f8512344204bc097016b0a24680409789be025402c82890ba204bc37980b50b7212d4066857d012e1da436b87a90d1a239c40c8f830bea3f02097c12f0129067e36194a709b504be9fe812129c202b402c8289019a15f409784b5134a1214674412f80b203342be93fd02425384056876d0a6e13c414485e10346337c0f286c3134a222425987c903b2136c59986d50b9217fc2a38e94816b174426f8537012a016414485e1019a33e466f857d0dae1a340f2887511d233143e384310e861522051c5c70f620c643f840958512336a02cc12f012e28741448059027e333a02cc2891a02107c14486d70bae016426a8e3b1c161cac05684f309b21e943e487931a25016625a85d70dae107c1f585b902c607043d4868d05de13cc47580ad0f92530c2698059012a0fec0cd819f03ba1f9405a409587d610b41448c5f01462ce404a8ce489ab1b5c20f82890bc2135466b858b298602b427987a30f4a17dc2e38d8a89ab120466943eb85120fac685812f085a04fc1448cbd0b121e8c3ae86f3265a340468f8d11199e107c50943eb851233a2097c289025e33a20f2c289038213542428cf0825f287450782891a3a04bc9fe94e101760a244f68a0f0c5e12fc21c813f0bc21ac41dd87b503ca0e541f583f5019213842428cd501de0bbc4e88c5a89c3335c07789d1090f0bbc62f43eb9a0e121467d43958bea057a0f2c4391222506474a92971d921b220afd061248a12bc255924f02be4862097c2890c5e538405693fd0242283c097846707761ed466d86b10b72152c46e886b16ba3402097cd13072a340a04bc2891a3d02561f5843d0512119c25a888d0b8206a40cd87e3015a5384a63812103b20334a6180ef1106219443c859116ba025c04a86a90d561abc4618769103a1b5c2eb88e711d620640f287c909c2138c2698487091204ba461cd211a2a171cac884df0af6230a441c8e311061a343618d148fc7223c279828908ce12d44468a211a4218bc9fe8d1302421f8a510c4f30512283c68f4a1f8b161d0250ec28919e9286e6548a1999621e94657474f8e9e0902506c6d7237127d64e98c610d7233ca4e9c6b30d62316240bc46321fe205a496cbe117ce1ac45e647e9925a1fa435a89d28fd31fa46e049e5964e1acc5b24945928a2e4c3598bce92bf257c5e54931965623b45b0455d8e0a1572360d4030d82003c136477b818231ca360d403289e1b0471782531c3518d61bf82fd0e3e1dea0bcc931030205e47fc430fa0fe060490742dd88060f9416e830f014e18d24ead0a71fa6128485049d18806216c10591bf2b4126061ac80748f9f047c01282b52996012231ac3c91ed107e624993c1284104a6252802f0496)))) (q (q (ReplayFast.packedGroup 6 0x32c431382ed186d0dbe4ee8b9884bf1e8c6ec825f04b62f9a12fc7b51bfd096e7aa8cfe845308a422841f39a7607cc6544229a00210bc9cf83c906de0b441fe82290ade10041f387a30daa1b3c3da825f0db253ac12d46d9a73e10041fe80ed00f632bc238c6b51b85097e217836f0452097c134c26908e256b461a44718d661ac45f942699b7a2fd435c8c4a84bf0a24217836f0452097c6de8c4d189626d45c3425f851210bc1b78229284e097c5968bf717f211c45bd425f851210bc1b78229284e097c1348b8b15f22e0c361c627170909a63c888e710ce235c1348c911d262c52134cc35164225fc61e425f964630dc6298627187d096e12f825b04d246da12fd20b04be4642357c42f14a9131e21784c688331dac20c468d8d1a231232dc65b29211a3e0bb816b220d16767fe8165202503ae2ce80eb16851a3627d804525411a06340907d0dfa420a340c6f90e06422233dd0a5248a12f490a436d88f2532c1b6433787420cda335cffb0dfa3fda0bac5ef0aad05ce42c85f682e305cc8ac91ff02e241720b9c175228e05cc81e417582ea061c80346538b0e0f741b485928417100c42d820b123e0ac20f3c39703cd189e2e180990841181698c834d0f4115064068b5884cb45bc83d8167225d09662a08c38849b24ac1268c030db230fa126c0b30dae3022125c24d1fbe433412590c4849b09647ec824d1fad096613282588a8315045c344198eda280c00b4415882a106404a8d1a8baf1b644fb45d38f522de22dec5f51c7e123a2cacc0518721b8c62644db89b636f22a3c54712d615f436d8afb03ae2cc22a3c54703a6076456386db173916465de81d91609148e2918b0103b22ee22becb0303ae2d422bdc80d10e5159e24e9062896712cc44d8d888a9f24ac0eb84b30a9d0bfe19f82ff076113b627691dc835f0ec40d783b2840f10cc103453b8a7214ec8b6403581e200d403a4561904a3a6a2adc5db127110ae0eb81d9161500d601a81d70855153e2a38b568a9325ac2a3c1d903a62f021c4c38907063512291c1d70a4514ce1d883368a47074c5a744ed82f6060c7f68ff7049a3faa210c6b129ca22520e2c4210bb202cc0e286e31e75138e323869689c3340436b8d1e89b7136c67c86db1b5d136e36c86d719dd107e26c84db09c207546be8d71083e35da270cb6d16d2107c5b144db97b62f3420f8bd289b32dbc6c081d517bd108e2fa842289ab2f843d58be689a70b9c66d44bf917e07544f38be0897338fca59848e8967226c44c8cdc81ff2f046ba8dbd096a2d5c2e08d7f19b203fc6c444878676531a212c425183911c62e1847089030f7c3e94425984a307c6108b7f084a2ff222bc0ef114910ae6c282f58cfa1b42048c28d0142024425c82f48847106c06686050836033495c8b7103aa361220fc4df1395106e0eb89c8881f075c6c2440989ca055c9e993130c2e14b4304847c87f7177c1e9828b051e22bc0e343679bf21d9c5b88aef0b9220341f58ca906ce04142c694671b7a024c2df86b91ba61d4c25a84dd25823eca1b3cd3b101a32a46f184df1b4236f42bd836687d74ae406642e185c20f060eb8be085c32dc41448d17101a0b8465443bb8bbe221a1cac4e509da046a1a8c5dd0b16241a18fc5c70ca50c6620284b70c42538423993fc8607047c48b42bba47e4a242569088840b253c10284a7094248c2102d251095a486a0f2c05300e5077e92c870524a106e634083ba826f06e409b41db8db2262a09ed21b094a415209bc1e529c202ec31782890bc204dc2c683030be20eea09bc0a303be07945078d8b13fa1b3c0e4862f064e10e409f82890bc20eec1ca81371d2a3b2497089b90946129483a413783ca028c50781df00b204dc17382e317dd04dea7080bb27fa04dc14489ed027e3bb421681db040a062409e82bb081d077e0ef81e529c202ec144862f0bc20eec2f98303a7fa04dca7084390eda068c181898f1d290c0e0d1929722ee49720f2c1e503910afe4b788911b05077e051858d057e0a240518059113204fc20d81c91b1a077c6bb42bf8b1a10b409f828929c24ff45078eed017627b406489d1057d0aee1309400852f054c144842d298605043a083030176242c276802512ca065c02183ab04f6556c2998572849f10b42f085c90d1e040419d85b283cb10b409f82890de6028c02c81b91b1a226420d8d7703be162c9968d8112de1d749a041df827e028c6a285e11ae212046c094c3060602b42cd84f30f4617da0e4c0a31ada06e61748058829741dc0bb912a824f09544f840b58ace21842da40a3814602d471d80bb049e56fc0a58153017e1cac02c8289024e527c1fe811f0f46005c0dc819f039224441a0931703be211413d82e70bea0d6461641df88560ff422481a3063e24520e4c3fd10b6245415a419fa99623d209ac0c900921f5413a84510bea204a093c0a3016a1cac71d8059015a0b8c50d8cb11936102464940b58e560b2421595bf05121ed422986610f5e3ac41938dbf0cd6158430484790d1609541ac8d2b1b3a369c5af8d9103be322a051c9ad1c7602b439582c900b2028ca4f8297024e02d41718cb0816b02d41718c92816b108c27982e31431028e39582c900b20a5c093805905921cac71d80ad0f460a5c0f2842b039256fc09086db014604fc09a80b51b52067c6f540b580b2) (q (ReplayFast.packedGroup 6 0x1adc95482890056043c9c1818d018203b416c86930d9e0dc49c180c105b20a2409a8dbf077e24f42ef87b308f904d67078693270611ec23c893d0c0e1ecc2ee8ecd00ea1b3c09a86a30e0e211a09ac6d30d9e09a40af81272502128c939412787ce313a087c4510852113c06e83cb074e1adc954802b0d261b3c0c9858b0b1a263402e828708f21ecc76481c681bb10a422783cb0056049ca3582d90d6e4aa436780ed04ca07cc1e783cd04aa11449808289087a03740ad93d302ae008405580cb06e21b3c0668245057a09d4139810f02ea01d4ade870713aa230414d82cb01ce446a06ec6b708524aa436780cd0056049c0f9844f07960f2422888070bde17a41ca8273026a0b54169895911622a0406e858e872b10a422783cb0056049ca3582d904ca0a241b8c28700e90b66994932a826b09940158429024e07cc22783cb04aa114435b8273026a0b4a073cb2d01ce074c5c7426584ca00ac21481f3089e0f2c1e4828908fa11ec30586071b7e1d7c0ad86611502256496d82d884cb00ac214812703e6113c1e783cd08a21adc954828900224f4c02080cb01da033436788070bde17a41b88dbf0a1a26342da88b1021e09cc1324371805610a4093804103e60a249e980cd0d6e4aa436780ed01960954707935504f606b49f3826584ca0e5403a426581da09941b8816502d619aa1cac681094e0df60b5817722010dc60768265052b1c048b542878d1203b43848707249e48bc250907483e707cc1438294854755b42954287805610a409381f3089e51ac144930104aa04646df86b72552268c294930901da4b7c55280cd06e20a1a0f9c4292602095422783cf079a0f2c3f085df03e622c41514295805610a4093930104aa04646df85c5089e0f3c1e683cb08a21adc9548289052a07cc2fb80cd131a559407683b5050e0a8c05e810f04e60dc603a81d302fa1a22151c2d92afa032a14ac5a3005610a49808255023236fc14485c50d6e4aa42f480ed0a56446402280cd08fa4b6c31e89b9050e01d40e9857f17bd0a1e3ae89c7165a01fc114c8ed13c905f65f487a517cd00ae214802b0f4605f4228836528be1adca8992a90d9e03340768707045108de882816b1ff108a607686930e1245a40b5907483e7046428e837c805710a4954828902fa4004015821d0f6a1d543d7951328be11441b183650d9e03340f98229046e09a40e99175024a2c6a11bcb8717062dec3618af884531ebc3da839483e70a545f18b9b05da2e2a015c17d00560a2439f80ed045207ca117c60b2bb508a615182291a660a1c015422982fa10a41e583cd079e1c6411b836308a21d6430c860b0be617b4a3e822f0b9e12ea015c02b16e200ac114842925522ddc0be873f05120f0c58542a3805608a421492a902fa1cfc076837105462ddc1e1cb7907e61e3c47388d71d262d8a151c37101da10a4954817d0e7e0a8c6ff878f11ce219c1e195a908010f0e21492a9195e370c35a80990b82356c6ec42a386e203b40be873f0786239c3c781d315ea1b7c1ce8d33028e0f2464282a28787235c0e98881112a033436f8c9286e303b4015828902fa1cfc58581f397d207cc21492a905122f9c4968c9083e70a2446a88e303e50dbe08c881283e71e345e9402b8b06024c3f780df0852509c1bc850709164aa4800802b03e637e2015c507091610a49548229051205f439f83c306de0a8c0158370845310a4954828902fa1cfc800822908d634ec5a28bad0a0e122c10e845f00560a8a235c229085240043d19301168908a61449001175a08a41ce900103a62afa114c42925520a240be873f200252c422887a30f6a34ec1148c6f1a8634ec39f878f28aa3502114cbaf171e2ec444088d511c61e345d5417d88524aa40be82291bf110060e98af2845305f421492a9051208a41ce839b17ce2bcc14a83c3989e122c1768cae852b074c5bb428783a603320bed00104520e6c14a8429255205f414383c30d9e420436e43c382fa0ed621492a90bea0ed2143c17d0cc210a495480c90d9e244411086ed276105f6114839b073a05f4066828901da0a1c0e9836e850f1a1497683fd05160acc06486af050e11aa1cac2510faa0c763e58247104d0a561e1831d20021dcc0be82890d6e0e540e9829517310f9e620871f181d0f0e114839d01990c76114817d0cc20a2422387a3073a40041cd8379085e42cc18e8bdb03a62b9218ec2890ee61b4c0d48119063a2a5c57a8abf0eee18a456f431d863a0e560e98bac863b03a438f831d28723af475d81d305f64d944ab4371a97a30cc1768c92854731441768cb083e70dc469d8dbd189232a435c878503e6236c46e882d10360c5c1e182a286e30fcc2f3417d82fa1e8c33082890ee64004076837116f22d145858b69126a2d8a1b8c7a3002e08a440585ed0be617d4223866105120e7480081a10b06234c04f80a5019211ac14984bb0b6a03541ca811b131a097e293898082fb08a41cd817d0d6e277c5964229885e509c1148451273e0f241e583710a7e4a6c09080ad04be1e8c3da8b7116f22c2c12d8b6884bf03b4114939f07964a6c056842f07920dc4090853f080211443d194b10c2a097c1b783e704b619443fa88d71102326a1f3c45107ce1ed46ed43e784521854a58939f080210bc1e48371079614fc94d8451024202b412f87a30f6a) (ReplayFast.packedGroup 6 0xa4e231816d102d0a465df81d316a900de27e8036850f12ec35089bc84d711f4ae2847a84cb10dc6a8423983862622110cd3b1bf21c7c6f141d18e62557a048c4030eda1f4421b828b04723bdc4ac930b05a60244374821b12b608ac02a81d10442362c59082f116e5088611c84370fa21db477b895926161ba44ad828b05a6100c048821b045601540e88221162a2d3c1788dbc844308e421b87d10eda3bdc4ac930b0dd2256c14582d30806024410d822b00aa0744110883b01262d641f68b7084432d4458b82f116cd074602a87d10eda10dc77b895905160b4c11c84030122086c03381d1044209945e481d51add099611080550fa21db421b8ef712b20a2c16982390806024410d806703a209946c581d517a9099611085df00aa1f443b684371dee256414582d30472100c048821b00ce0744985883b2afa374c35880b70c1e2b1c965858d0bde162c180422184d6099411087d10eda10dc77b895905160b4c11c84030122086c03381d100d608ac98581d3019a01d4493828704c60d6446382b2850f10dc3b6823908061f4477b89590bbe4c2c41d957d0b1a17bc211858b06021ac405b860e84d7015411081d51ae1099611080550472097e0ea8d8a84b7162c0c942218fa21db421b8ef712b20a2c16982390806024410d806703a22f9c02a87d10eda10dc77b895905160b4c11c84030122086c03381d104564c2c41d809307f211741108bb905e22f2a110c055080608e421b87d10eda3bdc4ac930b1076024c14582d30122086c03381d117c2170c21087ab1785086e23f82dc83e74ff403094e082af086c0ab408f811e0f920f6d4f10bca11644b681ca82af1bac979835681af179405f8f2c816b160c02a805d01ba1ed43d1842925520a2401580cb0be603b42fa85ed015a1dec05e80c10d9e005c06b8693044207cc47080cd016a4cb4a56817f137216d42b28075030605bc2c0900d140237a205ac0cd002e02d40f68806816b056c0ab80b52b4507ce3498017075e096c0c9825f03e6385c4c041f380ea07cc36986cf068a0bb4093826911fe41fa12fc76106f5096e36986930d9e4d5c03a8359295a26e40f982ed024e09a483f84af2501088621493c30892036c1e5819905b207b69ab898081af1e8c00b86cf015a547406b890501b606640cb93570242007c02181ed0fd22514328825b0fea235c44f41ed83e60d1403a89d50536408425291a281b70dbc06640d7aa3a10a422383a7019a0464403815b02ae4c549c3861680ab10a495483fd051652c402a80d7056209bc41d82d481af03743d18017085200ac95480dd07fa0154a8e94b1074e203402e811901b6088430586a9016e033414583e50e2e54ac06b86a9016e037440385eb0be21ef206dd4b100aa0e9c06680a7101a0174a8e811905160ff406e8289005610a4159868504de0b5416988b10ef603044ac83e5262a036c0f64221819a0a2435486c9016e1dc4110869d270e246c38b81ed8626201a02ac0dd0f46005c02a88e1085200ac14587b50f6652c41fe805d051207b43bd80c111260f9438b85f504be064c06b8369091a058212fc90f0a0a08b415841ed901a0a2c9be93832a8e17d40c94055885200ac14580dd0f6a1ecca58880d00ba4aa41d78ef70fa20a8408b895900aa4e0c06693471d3624da02ec0dd0bea043ca58828b07fa171406e87b508524aa4144802b00ba177427289270a5a14ac19789a3290e1af43df8901074e4c4a02ec5c501ba1e8c02e8017021e0a2c1fe87b508524aa4144802b03da09ac0ad82652a3a0e3c23f83e528c2097c49392df0a55099602e810f05160ff4132426b80ba043c14583fd08524c1c132c69304bf249c1ac41ed937e07b212ac81f04d5043e087829105260f841ef83cb0b8a0374144802b0bea17b425d85b509d2139412a81bb04be24f4084819284bf02ac18642558b8a043c1ef80dd0bda0f841498291097616d4272898d005617d414480cd02b6095434983e107be097c40342558b8a043c1ef80dd0bda0f841498291097616d4272802b0512056c066898d09d210a495486cf0bea03b43da87a32a3a0e3c4aa8025100e149c4b3803d019602b412a410f8b8a03743da87a308524aa4144802b021e17d42f6801704ca0334143951d100e17140ad92a10812268ca438900850f0334403815b27060304204426581ba1e8c00b85ed0bea0a24015842911c209940c981992706111c3bd80c107ca0b6406b865302c109961d3819882bf358c4a18d52826b37ec9c28d62821f043c09a80c1019504d621480dd0f6a00ac09a87b3051217d416c86932ada260209ac10f085200ac09a80cb015a0a2498980cd2552037436787b50f46057c022804301da17d416c825583e60d140c1816f071a01d20f9cc93193631dc4a88cb082bf54742e2810f0852032c05e809b01ba1e8c954895901aa17d42f680170b6a12ec30c86090e6a0a8a09ac0f902120c32087c0dd0f6a10a49548289005600f408789550156008405e94db26fa547408a83a70b1a065c96d92dd13861cd4346410f88520304acf82d317020ffca1381bb23d90376015842926021adc228844f079603741d3810f026a03e4084895912924df209ac6b708524aa4228844f01ba043c36783a70d2609541e5930105124d5caa382d906e1043e2288429089e03741e583a704aa))) (q (ReplayFast.packedGroup 6 0x1e0c2f686a9016e1dac36282050b6a139c39084e90d8e1a342fa87b10f46027440683d30516540415380cb132602b400f94931226044c1d78853024204a4066813701de3612094c6f306f2058c1d983ad04620a3c119913522423adc888910d1ff644a47598128803f0a2c379828d07a60f6434685f50bda1e8c03a880d06b214c434992e10cd20c8c428801f03ce5484066854f066d0c8e05686f3101a04241d780cd063b0934147c4b309b610540ec895316e1093611381830ace04f2113d24720da128491341e78de6007c08a837701de0afc0d784b324c6127409e4015813a01d440685c708161dac00a822704fa079c3948731051e17742ef85e10bda4bdc390824d0516540415386230196264c1d783c906d214b41ac95bd022a1a4c9708443073e0c8a126c5ed0bc2177403a880d124e14b418d824d003603e4068932d019a0d64ade85490cc6100218dc043075e258a126c5dd124e0aac2f685e10bbe16a4406811501de009415b93e71326569c237898d055a03fc13d824c856f062403a83590d260e7c1c78082855701d400c80a1265a0ac41558358851f089c13e81e70e62005440685c708161dac24089270a5a0a3c35486c50efa02dc1df85b5097600440108114851f089c2e3801504fa079c205876b0902249c2968731013a01d440692f70e8e0adc15987b104ea02840538359051e124c996838b131a06c4a598611003612ec08a85b5256603bc15f84b31f790a3e14786110922185c012428fa656006c480811513b2521a13ec5c708161dac363864925ee0acc2f6848083cf171c205836d002a0a3c2ee85e105765364197831d00ea0d6434983a503ce09f406642bb80ea1a2c2498358851f171c11380150ed6120414785b50bee102c3be82b70566028419693df09750a3e2e3876b0902102c1b6807507aa11fc27b80b70d520acc7cd872304ea536439c8cbb09261c3c9a442278ed6168c2d585af044e149473c422785760a3c2e3840b044e4bdc3d887110b46005404e8075101a0d64349899125c24da413a8e830e720f7415982b509d2029c428831b073e03bc191c4b3057e06bc84384a524c50c6e04e83e685770a3c2e3840b044e1c4400a809d0ed64f9c191873927be0c6c15d432389ca145c18ec38b0543064c150431b8b8e264445c42bba7ce1c442d785a307560ecc192872707a60aec151838b0a2e064a15dc5af0b5650b42b28376851f171c205822725ee1ec438885af0b46005404e8075101a1dac398835506460cbc196872f05660ad41e9828b051a0a3c064833328a20aec34983590546124430b87ce85771bcc1d280cd0a9e20ac119c17702f641b2113c5a3002a171c10dc77d0bed06be37984b3057e49ea00ac71b013a01d440685c708161dac2bc85f50bd24bdc35486c50d8e02dc10285b50a364d8c0d78739287e1c84144828b065a0ac4064821b002908161a484bb011a032a0d7c5f5040a0fec2e3840b25ee1b143b786a9016e15e438d809d00ea2034287871113d21c8419681af0437162c20f41af8b1e06bc2aa87250cb908162e3840b0bea4bdc35480b70d8e17a42bc871b013a01d4406876b0de608141e989330902540428d936309ba4e24065943f039a0f24277858b019a086c2918549044e0e343479088844f2b1c0e989cb0b21086e2a380cc840b171c20585f525ee1aa405b86c70d8a39342f4809d0ed608142c586170436029c0648349055a047c46485b526c605d4ae3806d10fe1c841138233064614ca10dc5c7081617d497b86a9016e1b142f4876b0562032c196887f070a16d2102c6f300ea086c158899317da081434484430965086e35480b701920d2410d81cb0b6a09be28d93632711086e35480b701420d242da851b26c6163c277873900360e6421d821a813b20342e3840b01da01543d7872b0f6e37bc00483c325521bcc36383d307aa249c04e80a701920d24156826f06a20e9c1d1824d0bd2163418d424d8d2601d41ac93c107160aec38086ff063a093487a42bb8d2601d437982bb0e1210263799077130e232a137d2a9084e0f541e880090f6e1cac03a80cd04de17dc2ee815b100e0cbc08a801b265a56f4200c701066f0cdc0c1816f201d0cde8b2816b20d909be00487b700ea1dac2f485b50a364d8cac6858f0e72571c19b8693040a1c04344409d881600241e192a907a6109c6f786c50f5e015437987b70e56203415880cb065a0f24445952d074e09d413780cd022a4c6c40385e9013a161c43f94d928e215da04ec75d1326163c33b809c87f3047c49043c1878236120edc92303b613821fac1ff04ed09f60ad8806802b1b1c205801504fa14cc392938a87e724ac09281f487cf15ec06643e5873e1a4a1e4c0210036031a1e1c7b708a10ebe05383ae876b08041d7ce9711150e5617882e91802300c2798c0883a3093412c4113822607421c6c5d30a810dc6414815b071d0dbe5b881d91b090da6a4984e308f90d5e03d8c810f6e32ba16ccd6505b10a563848294853f121403a40eb82c603aa14dc29b21260a74853429b85360a7c8d1431380ea1a2499f892480e301c403a430d86b201d216ec46700e90b6697c811883d71ec46b2870b0c8222a421985c70bbe1b341048d5703d61e6c2aa93a4839310f42c483f501dd01d603a81c91b410a8e99680190036217a150c8070199) (q (ReplayFast.packedGroup 6 0x1ec42e385f70d0602646e983351aed02662ef81eb0f6200542e385f70d060da46c28c8116b235c40e085c101321ad4303860903a6356c0df80cd10de349c2c687f3106235f21b4c1eb142a177c0f587b10b8e0cd42fb43598b16086a1a3c68319b62e8c19a8d16859b0054341834705990d561718c80868f10d44d085df086a1ec400a85c70bee0cd41718b98866b00540eb81d5019a2cb42c5821b05c6101c4678b3c83d700543d881eb0c6107063418015190206740e087b10bbe171c5ac85f71ae235dc0e985c1096a0b8c04c86b50bb2033466d858d0b161f846be849713b6136403e84df1e92229a192c8a10a850c8e19283231639011e2e2804686672c741728b3a865b0c945b8832393420c8a192c31b0da10c8e368831b1b09091e8e98247234101d6258807480df01bc03a431d895601d218dc67d00e90bd6256807485bf12a403a42b788d201d2158c57f00e90aae2538074854f129403a4299894601d214bc4a100e90a3e24f8074851b127403a4283891201d20abc4af00e904460ab811083db530c0f6427d8d1e167213ac3e10901093e2f18834849b27ec4bc42358b7e0e420cfd2ab033d08c612286c0844f058c1c340f581ea093a10dc43d01dd086602b865a83f318641a341bf8b8e06fa0f7c5c72b21079e0538410804f009c19941e38036210a0aac155018208d426341cd935e25dc5ce41c585e20bbc1748bea832330843588c1c830f160403a41739a7615d463f4171a5ee20dc3c041578a7645842a2926c825b4194096857924063db47b885f508a2060421f8acb0b1a162c6bd8d7f00ea36f46ba84df0b72174423384b50b2d04b6832924900ea12bc929920320ca49240c380750956487431e80cd2ada0662088d15b248614f492a410f928216d206dc5dd02e502762e487ef11fa02743d180dd0bb61da420e8123033a037c06d810f025a33d46318d01096a055c0888d0b0dd6137c7194157883a067465f82fd03de0dfc14c8832825b1da4091819d10ba326c0968d3506fe0a0a096c1110caa372c61d838302ad043e2ed8d111b9e1fe43fd40db833a1d246518d111b9e1fec3fa894d1a6e0b7c32a8c44813b08741a1875d0592058c0ad8123013a03748bd87491a2207146e7409d8b9223f410e83430eba1fbc21e87b70d9e036c0878111013a05c403f812d06ad05c63a48ca31be616dc1f88d10813b1edc2e488fd043a10f4a8e809c825b01ec238410f9bf232a46de89ab1bd9036e36783430eba036c26b801d00fd036e3a49385194636e46f98d3707ee20e42ad8ddf021e344204ec3430eba02743a48ca305da311204ec6cf00fe0d5c1768268809325144af401f8c321a743f34015803e005404e880d009207e49f395a708de0e2c7d794c70da101262e3840b002a04b405889130fe2012400f809d00ea20341ac899125c21a4c34583f504ee19a4331820101b6064406687370fda05c41b983812b6d064607c80ef096604f64ac82d681b7089c09e84ab0acd0126096801f002a01d440685c708160db402485e10bda4bdc3c186c701620c6c0c88359039a273c06d41cd866a09dc3494191a65a0e2c0cb93ec8093171c205836d025a007c3b580490f0e1aa436286c7016e08142da8113025101260968015009202c60cc8813019901260c8877d0b8e102c1b6812d003e00543b58049032e02c4240827d05660aec19a94d8809306443be812d002a20342e3840b0ed6036c024833501aa120415941918b8e17dc096c01f002a171c205876b0bea17a497b87830d521b1405b82050b6a146c9b1938909de03540c882930199007e00a880d0b8e102c3b585dd003e17d42c5858725ee1e0c06686a90d8a02dc30b820502ea0a4c0968117014e0c6c15883d310a5007e2ee80150b8e102c3b5801f09ca14bc240827d0e62249c0e6890504361c9a0e6c0750ada4b841ac401f8b8e102c1b685dd00ea1dac00f80210036185c47286090c2205fc3458358803f17742e385f70fe2005404e840b0ed6012414b8199032e007c18d81451096104423f89030195012600a880d0816033406d8813022e029c021885b0efa228a00fc5dd0b8e17dc3f8840b06da005404e8075101a0a5c0cc81970636159408e841106b21f0c3494015813a01d440685c708161dac00a87870f061aa436286c70f6217b42fa80b7040a16d400f836d022604a4275872100920a5c0e681930aca05141ac811f0d26032c13a83b51241073603a831b023a0e94195869306b212441fc40498bea044c09485ed0f4601d440680cd0092046408b81e3014e1f444b1831b05621bcc05683d3039a159418e404980ea201c2b283590d264da4334824d04ea079c06582b10092018410c41e78142029c06481e905ae153a094d5530575044e06a80d90541007e20585c7002a1e0c2f687870d5202dc3b586c5040a16d42fa87b10d8e0274406868d09d2139c390801f124e14c408981e30562032408f8129051225744be837083c70cac4b341298de603344938075101a029c064811f022a50f4094835f0716019c0ad824d03ea12cc2bf81d923c201645b84129819a01d4243843b072e1a4c09482f5078104a637988cb081215fc0fa4113924e0aac35480b700ea203408580ef021206240f18487056e4f9c4c995a708de2634156827b096603fc17a8408803f171c20580150f0e) (ReplayFast.packedGroup 6 0x124c96d92790cae4982061c60709264b6c1b3409d81de18f431c809d043a280c3dc83770d62362c3dc8a030df60ba402c8d1d045e030c254842b0575030e02c86b50d6224b46578dff03aa20340618994845f19e4a37822e86ef569c15f421d813a03bc31e863907e603341d6843306ee102c49d821d2b4e1124148421d8c7a18e410e95a7089309341e185f506ca0afc12a87ab024a2f0a205c0ef013a0fcc1d6843306ee03343588d8b081602741f983ad01de03342198377081f1ac4438440b901a075c4a243f381de027416e82730c7e18f431c86070c160e7cad3875f07e61ac435a8d8b0436203464f810513fd0fce12683c38bea12b2126c44920c20a34835409d874e03bc051839b02b6182c303875f019a0b7431c86612b4e093402a805d17b6163c40384890232250c04e87e8849b181c30486ef049a09540b583f320f90956806829722b909363588255049a138212ac3370bea0954383917886cf40d414b91d681df03b41b380ee86ef177c30486072b6a4ff4a8d87a086cf0e7c57782e19b0a03f60ec82e081df03f423082b704e618fc31e86390c7619e4303860b048a03bc1e1875f06ce04d403f84bd25b60b5c25880c90bea0dda1b3c289037637b45f08d8503aa103c1b343f7874a086a1e1c2dd0c7a18ec1fb40ef81fa118416e82b701dd06ee3d894e881df102c2f685f501de378c774863d0c76181c30584fb0ebe1e8474a83c703760e945c083c283770eb46c281bb043503be774863d0c7218ec3dc81ef08b60eb46f184fb01de06ba205cee904e618fc31e86390c7619e412294e9057e12bc34a84b109f634244b9840b058912c609a822f238647c416180f2895f18e431d94e90c7e18f42ef879f0f362b3c76484fb12e503f616e863d0c7218ec303860b0f4653a46f184fb01da280c07e875f095b123c3ed8ee881fb1e8c31d863d05ba118431c94e91bc603b450185df077e18243b782b70c7e09141cb87df18ea3ba4a8d82bd01fa12ac256829701e641fa256c0f324b512ae8d38297204903f616e8de30f4653a40618a030bbe0efc57795ab01fa1dd402481d71b1503f61c781650a92144437080fd1d19118616e863d0c76181c1ffc49307ef13ec6f143efa0320fbc81d4173853a05ca1f7c43f053a0c440b9835b1a750f0e2a48aee86b7563c94e42bb9b16086c57642358b9223f410e8ded09524bc40518093057608d41f783eb170240046fa8df307ee15443d285b717be02741ad4235994e325c6478b95194a08d4424846085771724a6888fd0f6e37bc00483c30996190426686cd0c3250fc15d43ef9bda0fbc1718d1087df172447e8ded07de12a4a6880df014601743a580dd00560de43d18df307ee34dc2a885b70b0a2b545ef835b86b635521f7c5c90952534406f83ff1bda08746dd8d390d6a0b8c1f782ed1a2a311c02e82c700564b4c6f08df71ac212ac57a44a99b0212a46f644ab8b7218d210ecded043a12a62e488fd05de328a10ec21d1b010a4614881d703b22c1a17fc2ff07650c3e497830e894f4b9c36744a59842075c5c344a3852e495a250c5c9132d107e20f8c92845f4a24949822f25c1127e186949308d512766c28c810d6a35c2246d0d71fbe0a5c871448ba2a6456c14b900a89134d5c18689a708cd10d60ea8435179a1ad45f04485a44e486c1539054890352cc0d887a088ff10d45964471a9961df4899446b88d611c414c82ab20d511c6830815724890e4e2ee88cd0ec60e4a235d07524d20a9c92742bfa106497c14b923a835f1d7425982bf035e421c153926288d311a4835905305be41d2234c469244a055c917446985ea0c749344467a6ae1172231c07b1bb1117e6de8dd50d723262047c08f0b69117622c906120d60a34829445988924894153921888930c7414b924488831004917443d8c26181c1048170803f007c00d8019097626ea214c429009110d65cc81d5190110a60ea822888431bcc4918dd3053e498a001c0031889107e2a58cae883b182425d4169808a05a2114c93104522cb211bcd8b13fa107463f4165846e05dc0b2900c883b1acc4b48dbc88232f6c0e981d716a502e62e280b908f24aac19e860701960d0420840b9883e40042e380b90f46108205cc5c9083a033480085c702a621c429185c5017217cc2a4935924de48b435886ff051e49dc93e87d92499108e563857c88434d64501441f883e0e5c349441f883a03342e285c90b32166c40993ed266e0e4c2b6875706d61eea05cc42b017110762c581470732065a208c5990b36104220ac297209510469d3856c8817032448b4409851e40f2200c2df051a493a1fac0a302b50fc62aa8ec887cf0d14153829a87c30f1ca2143d98e7a4b8a1e4d07b05be416a1e0d05505be41da1dacfcd1f9e0a347e843af875e0c74153815721a64cdc86b43afa1aa0bd414b90e9266e43821c8d0e521e60a3c86e438da54255fc4ce4387a1161104823438393b635c21bfcc21183e1b5c6124003800630621bbd0a321520a348574373983e2fbc14f829a86e30054488436d911611f21b4c023069e14d212ac16302d61d7484382551be50d1e1248268866b55a40c1816f0dee3ffa166cbdf03a62dba0e0c7b70ca902e60c38d7c8133171c3d885df0bee1a0c0f5843501322f0c58582cd068e10dc0ec80b906b2033204cc5df03d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c1d2839f006e4eb410f4037a09e41643868539059a15cc0c480371fe10b366518d81101a086a054c1e5007218f408c85f50c7618e431f80ef09f614c4054839f03123b248029059069e357a054c63b0c7a04642fa85310be614ac06a84fb03ca00e482785ed0c72414c31f9019053a182c077805f048a02a482c883f043f332c82a40a98c7e18e429c8ca315d6245c567830301523e3c16641e5807218f431c82a703ca48942fa811883cb0a9c08c863b0c7218f431f803901de09142fa9197005e0a74072844d043e489a08cc0390c7e18f431c863b29d20b2c08c9195243a48640f29220859753a480c905720b6414c0f2c29d07e5046631d86390c7a18fc01c80ef00be091408c923b088610ac0f29234843f200437a83a083cb18f431c82a7244a18fc8cc802f0c1251bc77483c30ede0af4a20812b22aa20540b5837503c9046631c863b29d200e431f863d0232466c8ce870728e5046631d86390c7a18fc01c80ef048a00bc14e844d10021bd4095861f057a087c16587070eea0462165cee9247d087e774923c823318fc31c811881df09cc8e591cd22fe0a7407791cf0e0e1dd4a74811881df09cc8e3902b054e17d48e4403984e600e414b840301de087c2fa91da843f00e414b82730c7203bc8ea82450c7e46042258805116e0a7431d835d23b103be2018039052e18fc04e821f059617d41a191a901de49921a1c7071b790b2e10f809d0072014420182970c7e18e4304824528de3ba42fa87db00621dbc6de94410e0e457c205816b03f9087e31f863900720a5c8d18f670c76496c0038051080618f43048625048a17a42f785f529d20afc221842b24b251bc77482bd0fb60b2c85381310b6a1554764834307360e5c10f88a5062a144488f442b8e025112205d1a90896497a201c039052e0c74139863f0c72091412691d1233e112c02888010dea187c9238403249a51bc7748795057a51b4925440380720c7414b863f233e091431c824d0896201445b829d0c7649241aec7070eea02742fd40398c7e18e431d8625048a00e480d906520c200ec225880910aa0d7482e84f900f10d7631f8039203618e4830829d0c7641942f785f50e760fcc833403984e60a3401c835d205e0fee31f8273202a18e4819829d0c7640dc2f785f50e7640e41f9c7070eea04662218cab0c66361a03cc09d08e900e64268801007218fc31c863b0c121894122809d07e600ec3e0844b03f654cc23a807920d60c2c7e984f1031e1d9408c950f007a04c42c785c9004a17a447243f391e222cc810901d07e6408ca3787890bea409cad884430e0e1eb21f9c6fb0d321aec2fa95b086bb091431d86390c7e0d7402f828d0dea04ac9ea82bd1dd2408c1e5c639048a3ba4836907d053a112c40288b7013a17d4844870714110d7602f84ab20fe00ec1f9844c807309cc31f86390c7609141e5803906ba12ac832903720fe11349ca83f390021bd409593d5057a3ba484243cb9fe63fb47f58ff900be00ec22688010dea04ac9ea82bd1dd23fea1aec3cb09fe18fc31c901b20c20c5414e809d06b90f2e27f803904e618fc3128245013a11d442688570dea1f14112901500be04ac9ea82bd1dd2408a1d0c12b05770af477441678ab2124a067c4ff02ce033a12fd55b04e6071a10ec22903a601220f0c1c30091071e2fa82d70bf238fc3ed417587c21e62077c29d01c9027604e83a10c7618e40f780ef02ea071c2f985ed0bea1ee44ba83a108320e941cb863f0c7a18e431d8acf122e029c05089e30dca100c05480911306043c774958d0f4213ec76441c78c7218fc31d81ef07421ac435a81e104e6071c96d8975159e245c20180a90f3203241629451174a097c59f41c783de071c4ba41e18f46280c65781c787f64a620bac09d074a03341d08419072e18ec31c81ef05ba18f4304800703c205d450185df0ede071c12685ef07863b242aa84fb0b6a10440989430838f177c31f863d0c7218ec30486072b4e556c99584fb003212ecae3846527da278c9f08255038d078616e85f50f720934ad383272ab6557427d83cb17b505d631c80070c7a182430382bf2106569c995831d003249dc25d95c6813b027416e863d0c7218ec304860702ea556c0f08007043a13ec995955d0032006c007848709762f6c12a82bb079717d41bb81c322c60c7480643779fc20c7487542bb85760f5c1e78367889e106215dc5dd000e571c91b42558bba38fc2b1822f08ca2522117c7a30be623da10ec6390d0a245c0548639000e18f431d86090c0e13ec995955d0262551cae38165032603320f0c175043a02740f080ee843b556c303801508b625249954175813a03bc16e82730c7a18e431d81750d6a087400a8def0d2e06ec27d8c7d078e0f2c96d82e905aa317210ec0ef013a05d40f0c6b10c7a18ec27d887a82eb18f431c863b049a030c00384fb0b1617d406682bf03c20a5c0b581771ece095488f870102ea543c2b5925883c341fc380844320fa229406e8ee8818717d4a74409d81de09cc31c863b0c0e091404e94e9018617d4249824c8187181c305863b0c7206ec3ac82dd0d6a1aac061863b0c7206eca7486070bea124c96d86fb24f60a3493140c38c7618e40dd94e90c7e181c37d80c303c217d424992db235e0a348d241e18cbe181c31281e10f8220042a6870d0bea) (ReplayFast.packedGroup 6 0x1c01b4051801601440168181005e017e8cb8297233d014600682a7030647cc8ca802f805e07f4aac40398072422a025c031052e439c90391a92ab2200c315400d863a15e4005828d09f2406c977903c80170034005403b9fc643b418e90da8073490414b9266806f181c455402da07e47d414b91fe805300a4153831d244100a6833828d20b500360069057051a4192011c29724990036153831d2439002e9149249052e41ba003c00b007200dc01482730c7e18e431d8607048a569c995955d013a006c00680230582001a011c0292aba181c99595a70c72002c01c803704e618fc31d8625048a40cc8ef914323d6461c01880cf221e063c011830b032a07ea011c63d0c7613ec3b24007848a18ec31c863f04e600a401b80390016569caae809d0c0e4cac00d800d0a6e008c018800724e6017c8b84007806e0914312863b0c7218fc014800b2aba0274ad3853704e600e4303932b003600340118031000e11d442688570dea1f5c73580d30cbe01fc71f816b22c5001e122863b0c7218fc1398029006e00e400595a72aba0274303932b00360034003860909e213fc0168ed922c644140c7876527da0ca4ae38131096d00b601b84ff09e2091431d86390c7e00a4005955d013a569c29b82730072181c995801b001a008c018863d0c12065401691ad221638fc12f818f0eca01fc1cb834f198900b627880310c0e4cac00d85370c12189435381fb06161c74016807f0ad238fc2b18f81061242b409880ae805b197c1b44023a01a41fc8358e3f00fe197c3868368801b001c3048625063a40848198e35201a41fc01d82c109f211d442688570dea00343e282190046020411281fb20fa01fc7e98ff9061655f40168563285a1714057400b807200dc01482730c76189412280750076112c40088090fd62154025831d2b4e557404e853708ea13e40c39037202204cc160800b0019012e01b824500ea112c40287fd10021bd414e805100e617cc01c804b002e00a4139863d0c76182430386252b4e4cacaae809d09f61d1403c91411d9e423c73581310cbe50b48b34079848a070c03c80cd02d638ac8178fd1004604c4a16907080f3058c1d2819303ba06a4aa3407580a201cc01c80370052556c139863f0c7a18ec303860b048a01d480e91b1230600c4ad3932b2aba13ec00d800f2276531c0e18e5102d646cc03c80e1073e4eb48d7407980f2045c1f5811a80f3201c88484ff152501d6aad831d204a13e4ad3955d09f63ffca6381c317b5014601c804b006e00a4aad8273048a50dc03a8031009a01e402b860702ce072c0b586090bea071c8a280511dd245e203cc03700ea00c401494370096556c139863f0c1209142fa81c7298e462c0288ee9238101d601494370072012caad82730c1217d41fd81c7298e404c16081c3174501ce03980370c7e18ec31282450096409c84590730076112c27c880910aa01e2039c0370c7e0c7402591b5006e0c74139804b23c600a4aad8639053a039493e8ee9013a05d4649404b806e1c1c04e8dbc807300dc01c80310052556c1398639048a012c8678377286e42ec02fce511c7e01fa025c037007200c418e80292ab609cc31f8245009642fc865844b286e202485a8375009e4e62028c05100e5012e01c8051006e00c418e80292ab618fc30482452b4e557402f855904be012c0e5807385861bec070944503ae2e8202fd0c3217205ac02b404b8052557401c80372ab618fc3048e3f04be3ba486390bd21f60a743164039806e00a4aad82730c7e18e431d86090c0e18941228fd91fae3f847f2803b0896200440486f510aa4cac04e804b08ea4f5427c83cb04be3f7201bc0390052556c139863f0c7a18e4122803721824364864805100ae05acaae90b6806f00e40268037005209cc31f863d0c721824122805f2332472c01780750306038403992350f9a17e43ca86f5018a01fa03ac5f52449017e01c804d006e00a4139863f0c7a181c122805f00ea00bc02b844d02d6200437a80a90936566c2af922b2392031632f8e6a815317d48a840758bea465a02fc0290c0e4cac31f82730c7a091401c804d0306015c8bf82c1005201a489c81c3005201a4aad82730c7218eca638ba317c205d41f086971289015e01781fd089900e6014955b04e618fc31e86390c12091480c902b20a63f6c14e80571996415499b85f91dd255740f98175200a070c5cc40378c7e18f431c863b059600dc014955b04e618fc31e8609048a00e48e7919d005e113414e880901ca0dd491f8ee904be48b486f818301a500e601b80292ab6120c31e86390c7619e430486070e0e53a407683ff2b4e032c20c932b2aba36f42ee80930262006c2dc803900ea218c4338a0b09821dd47d6403989e215e40c385f715de166c1d280af032500de014955b04e618f431c824520a6472c91d90d900a2110c2159235266e3ba4aae80c507c2455495281c3178500a6014863d0072413431d86390c7e03bc90c8245232a00bc226880906ea014408c904d048a01cc0c185f5242900a608c863b0c7218f431f803901de189412281e52032415c829829d0bea413c054803700be203c99e822515fe07dc7f8802906164ee4802816f0199017e02f812b27aa0af47749054806f04642fa86390c7a00e40f290530c7e406414e863b20ae182c077805f048a)) (q (ReplayFast.packedGroup 6 0x3ec2178287013903ee07a883d0d9e11a41348919114a071411040f58de6038403b81db0076070c8b28157201d03860e686f303b6281205cd4ad26561afc3ab87b9128e1a5c00a820880af051c00285dd0b1636fc2328543064a096c9ab80b90eae551c02b40058d260e7c00280e081e70d8c78e40ef82ae0c7491940e5879241ca070c0cf13e61a2a069d35708fa107429340cf8d2600149704057a6560c32027c58b0bba013c0a380570f7e1ab42c9845500eb034c3ab95e32656032c3dc80152b3d015e02780570da61edc2c58e7900ae1b4c2e3804f0efe051c95980151b6e536495693df0f461ec4376813f061a4f9c1a082d700ea033c12c86f704724712067c30d27ce092c2ca803a80eb01d417381c5084901d60e28cda80af162c0a38142809f36fc027839901ca1b4a027c58b285500c62f4906702c6013c02b922105ea00c492b869300f20014a37827724ca09c407091da80af11442f7858d0b161484726841700ea115c933404f8b1a419c0b1818d22be013c0679221299656149aa925f2352249402b40cf831e448c0c6915f0b1a0bd492b8bed0d2646a41228119074a033c34594d924cd01e60628693000a10dc97080790f3503962e3854281a7161c0a3839d032d031647c80bf800a1a4a054c649277d012e2e681a10096032c1e78131286a098204ec155115a50b40364095a41a47f41479206811f0a2c44982d2810b0c4c9f382508103481c20a91fc80ff05b481f40798cc60d2a03ac58d0679017e2fa802e80a3023c087401fa466128c83d4003800617842e480f528024a54052809f044627e2001c003080a033416481a10b9212dc310814f06322e0407d810d094206dc406809f0676121c11a807500ce0ac400f83b100a1007e14486f300ce178402991e1003e17d497d86870589014e1448059180901463498fae809b0a8c309849280070334164880d0bc2172445a805100064b9c25b94010b660f1c05680bf0176214c0c581210d9e01340a9823513260ac40298d3b1b7a017c25a829f134a0a6c64e405f88be37244d48dd480a70a2404a81c505ce0dca026c0cd0752014a001c0a5013e01d4164808507520144144880d0b9222d42f080cd00f21bcc11380030a3243bc02f84f504f21bec2ca400385920334113840d078a0ea40288289101a172445a94c703da375c068875d04f24cbc34989130006013482482972409017e052805f067501e605282c9010a0ea4028880d0b9222d40668053844e014a02fc5ff0692017a03ac5c907ae0f3c198929480bf05e4821847302d6452a029c6cf14061ee48c99213209609741344051851220342e488b50bc2033416493fd04ae538421c86cf076602ec3028051014a11cc04281e902f2267c1a34051887217849fe94e10c0a02ec164822704ae172436781f3116a500433f830702d2324c369830f139a049a026d03b23e60aac8fb404b8b9a4eac0de4039a076092482088cd081100de33180338d260014345402f805e10042208299243100be9129269051e4912006d23f24ca0a5c844400b992601e4657400793ea3192002c03727ce001c31f863d0c76091400285f500160034017870727ce00e437d803300960a5c93282d11dd100ce8259027211210fc14e844b1dd225ec402402f8e0e47f48ce905b0302015c0299220801b17d4228863b0c72030c9f3863f0c7a182415f8443140612b46bb876f1ae22f0c006803313b6486482991f923320a0c0c0802e806716342c380cd1b023b24092829f06d64572006c6390c760032005c0050bea00dc00384510c724f9c31e800b057e00b62218d84801b496c0da829720fd002e6de80050bea00dc00384510c7618e406193e70c7e18f4122800b0072003425e802d2096409c21f831102e500b60258297019242aa006cdbd0bea11441f791fd005a06042c680cc801736f400285f5006e001c228863b0c72030c9f3863f0c7a18241228a030ede51cc096800b001a415c8cd81810101003609684bd056e12ac14b8fd5019203cc1c38fe51aea02cc5e0400ba08e0a5c8fd40058c7218ec00294e90c7a00dc9f3800b000e18fc22895ab001a02c4233802d0d621c1c6c58029087e4822016c2210aea25cc16e8ca9053a25a421f918c801b00dc9f380070c7e18f431c863b0c4a0914006802d1b79003631d863d000a00dc9f380070c7e18e431282451dd20b4402f800d00ea0b2a002c03727ce0014026402d805a003424280330df6414a019c6fb08b100b6039845900a21bec0299246800b18f4003863f0c72189412280c9122e01fc0168345000a413c8358985076900161a284590302027414b919f214a19ec02b80050065027690a91970103014c02b407f922e18ec31e800b000e18fc31c807f08b20a9c18e83e723e6465421f8311093a0d6c637404d8c7a00dc9f380070c7e18e4122805f00fe11641538183063a434c8ca804d00ad01fe003863d00fe40ec146903c80ff001c058863b0c7a002c31f86390c4a09140c280cd032e019c068830300fe414c80c843f07de0a741ab407f80160034126828d20360a742fe80798d6232a202fd3e7005a017c82e8fdd209e4074835843f053a112c4008805117a208c26882f3057641b202fd3e7005a11640c080cd032e019c1d7804d00ae017a03ac00d00a20a9c02690d280e741ac37d906c806f) (q (ReplayFast.packedGroup 6 0x32c39e8085811e222a041c5dd295a4f9c995827b0c0e051c23c899b009a0eac7d786d0809b11a413d890701da1984134846302661fa437b8a0c803b011400380010326065c035932b0ce2007401e8963075656fc05a888a808b05140c9806b2a8d009e2348189000e040c13183a325960ca408380f7065e1d0420c81ef0c9a044415a8acf25320fe406483df0922009c4d98f0b03f2280c3dc8085058a2df40228c04804f1244348959f159e009a015c06b000e00040c98197005611a40b1932d0926264c21686070a0a01341f583a3065e567c0f78acf0106177c240408394061ee404286d0809b124c30385050c22184c996842d001e006c4c9898d023a0b3c0d085c9101a046402680870bbe17b404192f701f501ae00380010326065c0158105021603e4084848700d64cb44c694b308de264cacf801508d20eac07687af0266076c502892c80d71efc27d8dbf075619c43da948680574d5cab688f3021636fc3df83ab0f6a1a52000c02b0002064a015c007060a062424d8069074e0e94a56841927ce4cac1c5827b0c0e177409d81410aca4cfc13684690056085c008803f02fe50042da85c7022100ae1368015101a080408f802501961cf404687a1045e280c072812701de26e2000c007032e0e941d380010c26181c33886752ada09ec2348043042e00544068735003a13ec10d8d8b0352361200ec37b023a177408985708003001c9958197074e0e941bc80df000e006400d800f0d2201ac13d81f100024cfc23484930bba00ac08e81a10b9220342628217003a08dc0af860907d20bf425d83170b6a20bc41684dd10da236c05482ef083d02a66de822112e60b742dc8508808b11a409986fb140900ae2ee85c5020a139430d84fb27ca00540544007861a4cfc003828104f60e941cf83a70832011423580f326ae55b40c4802b020a03e430586072b5e086c3af8237056a2b3c08f838f1dd235440d740f3861a4cfc003827b05020e7c1d38419008a0e940c9806701e60a2409b93171b0a181c0e4847881e70c3499f827b00ce03cc023c93d02c211ec089804681e70c341358041019650040d68063024d034e5088d7a80c711ac4dc87050df649441539076808b1aa4a498147299644640a180b70026003c46f931705120e340b085dd0a49001e186818b000e0054022872b058e4af46f78351032a44640c94045800e1fc4186801503164cfc031849f08d6004446f8041008a051ca6586431cae032c0cc88d10d9a186434f80d3075604fc1af82d501c5034e1bc88d102420e6420387310d96225c49e875b067e1e8c09b82fb16e204d40798c43182e4ebc6264063861a001c00a818b0d5200ac0cc806327d239e40f740638756013c10d849c8057171c3b59357099a244c022851529d20f342f680d30b6a023404480ca800f062c186933f000e02c40cb93572ada4464957860708d6018c134822911761d3c11f813f005610d411b4063832e0ad456781e702724b5410d874f1b163ebc0c8400783160c3499f8007033e171407f85ed0356018c05b849f08d6237c0848477008251d49a3891111a21b24065890d0416139434f83c704360b5444581371b09018e0cf85c500c64cfc35482b5285e0284323841d0366064c28a852704ea0f3449341b38d520ad40c4813913c60eaa0d5c0ff0bda0c34003819f0b8a018c1ce80ed00aa111c09b892707be24cc13a852709ca064c49e849f03561ac468e82e7189d06ae67a82e7186503fe003830d267e06ac354863301fd06ae186819f077e168c2e2849f08d6042402091330416420207fc30d000e067c1df85df0b4632f46df818b267e1aa415a8acf019250bc02092db008e4c2c085821b1b1603fc0d4c6b11ae1001e0c5830d267e1b3c2358269000e249407d8237140606e421440fb84d2249403dc70701d9001e0c586cf08d609a400380fb01da0bb403d8cae81f71b3c235830d01f6062c088c429046d03eea6180fb0282237a003c5f30d9e11ac08883a3046e10a414482e505d6001a088c6cf08d60c3410d8237073a03b409b831b05da27040d483bb0eba01742ea8110835304bc3ae8111032b43e44e180ca83170c3495c8521020a38dc22a89ee830b275c9734169a38a07540b482eb165906060b3914e82eb110c21f9415213d05ce01787070e0a495c937828d246505b60e28bef05c62ff20b4c1d5138a2c420b3cd7b05ba36f204ec30d093e532c88c94ab0026201c05880cb047a027498d414f819a059c367880d028e4cac0348493019a1c2437f8017029e0cdc40386010fb202440f14167828e4cac03484930ed6053c37f833701321f620a7c6a9016e050cae3414786e208220a1c69d040904ce33c89b908d2055c37c83c0825b10dc062412b8bbe10dc3f080d3018a17d41864127942e361208cc5ad0b3e169c1f185b1012a08bc2fb409587ae17d41b3407f8702280c04a4075823201d403f4119830a01d4adc410f8cda0436348932a81f7179405d833b03d24a7a079c0f30356426412990b081e744b4129911280ff01fc80440b982fa2f8204ec36507b901d60c187fe80af0e743dc404f80ae162c0278147013a1ab477d87bf00ea56ba04ec58b028e064c9ab8147000a162c02b92b30be604fc3d18017009e065c0c9830d07320e7407980b90032003caa380650342203445a80cb0366) (ReplayFast.packedGroup 6 0x1a4c0968505164a03c204ac5f501020efc03781a5079a4bdc0d08041012a045496f812c810302bc03783cd07be069c0d080ab056606942fa92f707aa113c020813f019a045c07a8e9b025a2fb40a2858f018a22b45018381010105160ff8692827f0f341ea85f5089e01042a1814503fe1a4c0a78149027e3e7c2828b250299053e34983cd07aa113c0d081a325fa1c8c3ce8b2514060c8c7cf413f8d260f341ea844f016e010409f81491e823e7c756855d09fe110c6bd4149879a0f5422781a103460cb209fc6930342068c09f4145816e068410d84570da63f1c7a8870702cd02be03783cd07be069c0d080ab056606942fa92f707aa113c1f181a3008218fc101820d0c920254057812d0a86115c09fc32d1f2d04b603783cd07aa17d422781a1034603349b5813f0a9102561df866e80df08bc2da80950bed0106a1792ab267e0104a5586090b8a04c403785e90a1a04b42da8095879e0252096c1a1079a0f7c09688d8827f1c1438480b711ed04e607684190b6a03460d181a10a9101be26492ab02720484066942f0c1204c42e294ab0082191c24f806f0e0a04f42fb87a301a2005c0ab82ab02ee3d74293911c81a350bc32394ab25561714264813902420334020849f00de18240988705027a03b499f80d120de38b4715901d0a4e3fd418a8d3b17020dba09ec0ed0bc217b42a487810277203407140d181da0a64158817b1c4e38a47f985270bc2177411a854880df01042648139093e4aaca17860902620484066933f019201bc82f90691c5e38c4158817b02de3fdc805852701a217842ee85ed02b6056411a81050c96078a037c18300e201bc7bd90e92356490c7be844d02ee200489288bd0a4e13442ef92db24d504e6a1786090262181ca55933f25564cac47985dd1b7e139411781a1079a0f7c096c2b32b3d04ae36a806282431634003411d8df61bfc08c84c9255601042c6849e823304642fa808308b9046615f8147004600c4a4e8029a0f60a5c9194023805248b40119072821712cc0eb892a8213500442080c9039d041e5858b4b16c62cf45b48b7102461fda082c291053e108a081c80b08a1040605b83d517e24b441d3823104d103d62b080cc81d30f1431b86ce813b10c40a48498810717d4041407783a624ac5ed807701d244aa041c0f5013a1edc48880330d9e021404140f5813a1edc488803301ea0c3207dc18705ba47241619226813b03cc0a380f5061a0d04041809d01960c1499593e70d9e567c13d83c506560ef207ac6a9267e532c88c949301f60a84009800f010603cc0a3827b016e4cac1b080f5000e4e0207dd119016103d62f985f50bda532c2389474813b1aa405b814701e6020c2fa85ed028608bc0428007061a4cfca6591190c8652ac289827704f60a841b080f4810b0d049f389990195020e2fa85ed0d521a4c04e8163028e001c05b814327ce4cac0708493068208bc034869109ca00fc0cb821307d60e8c041959f002a02143dc409d8bea0274080809d0346033434985f50bda4cfca659119292602c41508013001e051c144814311a213b4a0c822f00a603e427280fb27960572080c693061a03860a3834109264cac0a894c6813b033434985f50d52038403b809d029e106a070c0cd0d2617d42f686a9028e050c04e80b7068208bc249856327ce4cac08985651202003c15093ed101a1b3c3f887b70fb204f407040ff901a129a01ac03500ee03b40e9831b163d03ee2eb859481f308cc895912902ae3fea07bc0cd0a8e0cda07ac3b104ce0eb2079c1470065038e02481d7046d037e14b906c8167491c242831d20c500ee059803a8153177c096409183be1bfc37d924e811f0b7c37f9234811b162c4f040878bba00cc067892880cb00cc06788fa80a30e94349862f0b161fc4083810b07320e8c1d29523257201442a1859b072611ec01381270d9e013417884d280a3019419781f90eda0cac083832906420e641d2858b010e4eb43a88051119a09041c98811003216bc09540518eda162c2ee8e47000e158c2f98050810f18bc195818907320e8c1d292b90b1615cc9c888cd054a020a032c62f06560624083832907460e94a9192b9009e162c21b8797047615cc042808300ca049c1fc82ed08fd021631786d081071bdc19c89890386049c1788bc2809b005409e80912a0d00fe007858b0bba05140cb8193000e1a44248801b27ce013caa382cf034220342328119010600fc09e957d045e13ac13d8085009a0ae2042d2db0f6a0eaa041c58b000e1a44007804f041e0ef4000403f8b16177400d81450326001c34882cf0232551c232880d0b920684007847b032e019421693e7009e09ec026871529fe00fa026c445075500fe9f3827b0232177438a94f5010e1a94a169391009a03d200ec58b000e17749f3804f007e52b400e932b101a0614503860308ca09ec338814704c214843d180cb0b06500425b8469015a08dc08083c702be09a409e939108260b941ca804393ea346200ec03f0b16001c2ee804f265618440a3801d027605042b28083133617146df8043010a032c30d8131034e08ba042c61d01c6023411740438c9e02f430e817f045d00fe2c58007009e4f9c9958607028e000410a8211007e010c065873d12ca0212041c1410276001c24d806901064f9c9958607028e000410a8211007e)))) (q (q (ReplayFast.packedGroup 6 0x46408981292a42065c130811f04360e9c0d787b1046d00c601080330cd20324333806d298e198c16b8025008a010406680310bea044c22e833704c2047c10e8def0a8d00c601880cd004200cc33480c90cce01b4a638611004a01142d785ad0bee163c28d851d09d2012c3c08165023e0872018c0cd004200cc33480c90cce01b4a638025008a16b427288e500ca098408f85f5087a087491c8164805701e45014021805617d401080cd004a01142d785ad008203240188dbf2b8e155c2aa94c7006a0afc0b282d9007203b4330817d0e12365a01cc0c9298e010401c4031805617d401080cd004a011402080c9006200f406c80490f02015401f805728a210c40ae8067003e0dbc001810904fe09ec288849480af038c4068523081e152202ac0c908a203b471d83f506be0564980844f07fa567a024c5af0b5a015201fc02b0bea00940208031057e032401f94e1140500fe01585f5004a010401882bf008a00f401080cd0b5e16b40ad8a0318ea163c1b2851d02f100f6018802b0bea00840668025008a00d40b285110b1d00d602080c9298e007c0768549101a3594071401f8e0e1c1400f4031805617d401080cd004a01142d785ad267212e4249932d0c26006c277851b0a3a1e040b2827d00f6280a015c021019a00940228041019211a42fb830d00560e2ca59898d298e0cdc37d80ed021603dc3d8813a8057010418693e7022611a406684e50aca0a8401e81170236203403a82a12aea0cac13d833504d1009e013803f003900860128045008200842fb8113061a4f9c0188035009213bc249838b296606c43038611054200ac0cb8517040e251c34b80568093010418693e70aca013c15081970002009c1d5403580820c349f381130b5e16b448e803509ca15941508197004e111401f822c806b0104186811309de4cb41c58e37005656a4acf40318c16139c27581288043010406485f50042184c388871317761e04018803514064b7422880dd01da38ec0c681db009100d624787db26c100862c5858d0bea0104064938909de531c00d932d006a0084018803980e2110c03b81c3091600e4384818080ef123401c870902ce434a038c4d5178500e614782ab08861c247ed900503862f02018c031005300a414782ab20b500860098021002a3594055403580820324a63858b0bea03740768def2a2604bc0ed86f300e1009602280410192020c0a385f701e6009422880dd01da38eca0c8453006a00e45dd818d03b601c6006804981721c24502403981061b3c053880d028e03740648e3b01da03cc06680830d9e0ff422784272832114c2d785ad007236fc28e83f504fa02e414a81d3024a048c5a3403986a6020c9c4958d04fa02e40e98106806b011404185f701e600940a380dd2832114c0648e3b01da11442d78041002a002428793630c8250fc1ed80e907460704acf80cd265601dc01a8b2d091a052c17681d0804b020c2fb80450b5e16b402080c9004a005415782ad014e02841a9803929c2072ca2880e1013a26dc9c483d10a36147419f83ad00fd00e6012880d002a020c2fb86a9008a1374049803900920efc066842310e2148c2a4829107da12d43b385bf0ba21d4cab0819b15f901260a38493002a0d4c15682af0d5213749c484ef01aa0be4020880d002a032404993430092086c22b83911786070c245915705ea4042024c80d002a033421188710822148c2a4829107da1d9c2dd89a90ea62ea201cc0250142029c15682af101a005404185f7028e01142d785ad0192162c6df95c70aae23942aa80cd2b1a0be43e7806d052621c413e82ff04561e9ca0c865c804b020c2fb80450b5e16b402080c90d9e020402483c51aae07ac04f80a505ee384c16d80d5004a4d8c320943f09de4e24140858b2b8e155406684f50c1a042c1bf815500e20e2401c40818bee16bc2d681cf039609bc3c140558a1e4f3a024c1472b3e4cac04185f7008a16bc2d680491b7e0efc28e84e9019a0564082854904fa0df4384905e809301142d686a9010617dc36781472b3e4cac02085af09ba0324024854300aa0e0c306835907ee0e641808407063e06fc99d82410d361a7c16b848f2b3901560208093010e130c040886501a6238c04a80551ae502565ed81d50c1a0fdc396405581a62d4c2e08054810f36f464982ef1ae102062bc8093098616e4432886911c621f4280871b063e086c6bb812700ab01040648093096a01547a1848d242e3cfc26788a680ab1c2404c8d8d19fe2f0a024c5790126033421184110a4615242dc82dd1ab612d443487dd10fa1c6c281831f01ce0bbc075404580de02dc354806f010217dc1e681a107aa069c0d180410192011400a92a90d2e567c055803d054214b4058804900661a4c04394d9072e24f2024c26d061a4f9ca56864f04f6500c73f816d180901161ef81a5079a06841ea81a703460104024802501560acc02a87b9018a0c3403488770902172c12780f704c6011202ac3cd07be0acc02087b500aa2fc407686f302662fb405b86fb1f25012605b81a10346029c01e82a10162012410e80cd02020e741d387631385012605b81a30092068404a8228810301bc05b83cd03420f540d185f5089e4bdc04080a7022102560ea8236810301bc1e685f507aa113c1ef81a1034e068c05582b3015e02041df809503fe) (q (ReplayFast.packedGroup 6 0x9e01b830c8043000400cc005021d000e0cf94cb046e11aa000c031004e4cfc000802101da005c01d80cd003200f41448d8503b200b40018332807b008400080170076033407680050a92500407f92e72aca015c235402d8bc209ec1408243262d006e274806e803300ec06680ed000a003c23d80190a2a50042a4800f00360cec0654019805a003c23d85c5003211f420e8647292600ec06680ed01a201bc2f6813d250a497c14c9276805b003c23d801908fa1074016403b800a001c090858b08f211ec3058609002613bc02040278002008400b80270bea00a2013c0210619005e002810c800303b40028611000217bc2f480270076005c01e93391326162c2a98617019a010495a84870a9100f600085ef0bea00ec00280ed0bd200f40108028807703b40a380010bde17d401380050bd2184c303861102e200ec50183b90ede12fc6c24027800a03b400085ef0bd200f4010802680774b9c25b889d140500b62c680cd0bd217bc076800502721444a00836e804f00142c389930bea03b40168028800300049f380210ce6181c01384790619009e9f3800707ba0c34ab6847d054211b405840018042009c15e8001019a051c3038005019600ec0d1836d008900ee308800501960e140108027057a0004303803b0cee0c3423c956d08fa007415080b106ca1bc201dc611000a032c1c280ad0042009c15e8001019a051c30380ed1b7a264c00e8479008a03ec1938d8502a61b9c6e48de70886142a00ec5dd0b8a13940374001828e03b40028163000e264c24880cb009e00740008a1f07d6031c04592b702d22722013c02101da001401d8163000e264c248801d143e0fac4d88611000a032c1c280071326124404d801d0bba19c40a38607017a09941db82a10aca08bc6df92fb08f2280c013403b828e181c01080ed000a033401d80430512030405e804508f20c1c2a4404581da0014234854925ce015a021c1470c0e03b40028cd9008a11a40ec8b3b101a4b9c0214045aada11f499f888b04f613b4029403b85ae345a010c0330c220014065838501da00ec2f785e9007a17d401081470cd2199c6de804500de012c015800d057e01340ba804917da0a2415a87e908be1b8c021404d800a12cc1ec8236809717d42f781470c0e184c0b8850f0185012600280ed0bde17a401e85f5028e199c30386131b7a0afc0ba8bed056a0124a0084cb031e015c06640498a9210a4066858d02e1011600281a303420f3405b84f725ee0442020c5e90bde004400784bb013601ba01ec6110c0e11e423e850d0022003c20c84bb1d3900ee07680330042051c33286670c0e36f4002803b01b600f423c956d08fa171415080b1001e17dc2f0804707ca08f201ec0db08ba008c01c84431aea36246bf829f0f1642a425e921e807703b40198021000a025c2f985ed01da00cc00280cb0cca199c30886070076068c6c280bb097601bc01e84792ada0f74058869316e20fdc447403d800a032c089833b01da361414480330042199c3038613007224fc0ec80cd007a0504046403d82260014277821b255e4a3c8c7403b81da049a010c0050196051c33286670bbe3dbc74a848f01520f1c39e888b0bea1ec425b94d302221172002c021000a00ca01ac7010071001600285e90082177401095a70bda008c22185df0192198c334803905ae1c0407684b2804300142f685e90bba17842ef804101920c340138443092652cc4c6814708d21c1c0768bc11aea3364259803a800b00142f785f30082008401a803f004500d600280210bde010401a803d01da00fc383845c807f199c019403d800a00842f985c7005500d607980218bde17cc2e285c90b8e16842cf8041061a4f9c0138021028e1b3c070849326560aa40538085003601a415081172a8e013c0f3943d009a0e8c21d80510299009e07280ef24de0bd49164021808217bc23484430e0e2722002c0c9000a04c404481432afa18643048611004217d401393391c7e05fc9f384930b7a2eeca63801b001e0b5c3df80cd02e200cc01a8a03017203b414a816b03861a047ef4035819a0324a63827d022e203401a816b03b645e201ad0831fce07848094027800a008402085f5026218440198027005300a492b922105ea419a013c027003e00c6076802c804f00140a1957d0262184401080330bea010415f80250e0203b400280210bea050c02082bf2afa04c43088033004a1c040164025a4fe49641479234804304c43088041004200cc186402182621844304957d0286022402080c902fe4f9c249806905ae169406b82a125c211a40108025019a013c0358001004d009619b86fb01da015c3f8810a80434f9c0cb83051f5e033427a86fb01da1292002c021004a01142d785ad0082032401986670cc619a416b800501b200c406680350bea155c02480550f0200ac15f82c51296003201ac0330cc6199c020845d00721bec07682e08063011400280d90192008401986690cc60b5c3338613004a00c43d185f5006a03b401e842d024e2034af5403d81da032416b811f2bd500e60598485051a037a01ac041023a02cc242828d052e01ca018c5f7077e4e22002c0c9004200cc334866305ae199c3038613019e1a4c33c8025008a01040368031011a001401a8079077e0a140b8802b001a04740fa8135084100d602087a30bea) (ReplayFast.packedGroup 5 0x1c99f801b2ada005423e9401056a003c04d801d003e1bcc144805d047a201c0b2851f0186044200fd33f0b8a1db42ef852500de06ec286803d08d5006e45880030b8a11dc96d8ee912b2177c0d2801a800f000c00c80210d260484066800501960d34000830d003e17d42c38147002a1a6c99080ff0052001c322876f0e1203c40828246804300dc00c800501960084168827b267e007c32280148043006400280cb1dd2005400f933f08fa1c94007802d1115007e000830d005e007a001c021006e000c0a380330041008e01a80228007008401f80270bea000c23c80010063117437d8038804f0004013800308f200c4006c7070df60032018c001004e000c23c80310e020afa018c027000611e492c9235052e41f2013c03f004300040108027006200ec2fa8019001100ee01880270042000c23c8001003226e423486fb24620c7483b4031800611e418680270042000c23c8001003f17d400f9075245e0a5c9274027828e005c0018015004211e400080310e02494401392308063000c23c8083005100860018479000200bc0418147002a1c2400b86ff004100569a3801500f900be000802f006211a42fa80190e1200a2018c705000100be0008705000200942fa808f1371009638486ff2519002600592850e0249fa003c6450c82002447786ce800700040128709004a000400192db000e02fc00586070e0249fca659231002e4944013c29720ed0096000800325b6001c05f800b0c0e009494294cb002e00a2012c0010dfe000400192db000e02fc0058607251a532c00b8021a47e0a3c932400b8e0a1c1c37d9288800f000c96d8607000217d40418017000e00cc4dc805f0df61c14048828d2461000e30486070bbe002c00184ad0f3e0f1c01085c700b5008600285df0016181c001879f078e000425680bf07a624243678821004e008425b87df0fc24d6c22986091d920fc42c58041019a11ec2a380570049009e3048607068206c499595c904a900860b98007a6aa018a001c453000217d404187b1002e00cc4dc8007019a061c6da8de90d62000c017400b9dd2002c06080050195002e04c8ee9295a00842fa80dd0bde001404d800b05121b542ef876d006e032c0148443015a22c40388d8b0b6a06743b38d7109ba35dc6be85b90bb21962010c02700173ba42ef876d000a11ec24b8011001e15ac04d94ad001608bc2da80dd0bde000a005c47b0026125c305800509de02d400185550785000e0cf935529960004001846b05de002a000c0211392000400c8031007603f4066403d89da09a2010c001139200842fa8019006e110c0144031806e0002010c0210002))) (q (ReplayFast.packedGroup 3 0x400285e90bea16342c38009001603344c98143016e00a403787010e1214440a5400f800e000400786070c7a190c00b80630bea0022007c007000a032c00180012ada11f4008800f00260e140bf949b0c2200542fa8033001300240058024802b564c95680628027001423e800f0136004cab6800300020074479801501620a8400c801b026e0f94023401baada000c002847d001e026c00a8013003a0a842e2800102b21784051805900de17dc28980830ef20ba41aa40198542001c00185c50002048406681590bc217dc041812b01f100562e285e90a1a01ba003c0050196000c00c88b100421a4c1a68121019a) (q (ReplayFast.packedGroup 2 0x240018001000e003c0058011006618441c285e90b8a02dc03780030002001c00780050196002c00880090066012c2748511028e163406685870bea17a415f816500560184081815c8023008c041803080130014065800b001e0024186400b8006001400b89930c3a18441c2801c8013003c00380030b8a) (ReplayFast.packedGroup 0 0x80050196001c007800b002217d400680050196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37722 : (runProg 6 (evenMask 217) (s37722,get4 s37722 0) p37722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h68 h72 h80 h88 h100 h102 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u112 := (R (R u104 (R (R (R Z2077 u100 100) u102 102) u103 103) 104) u120 120)
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z6766 u68 68),(R u1 Z3 1)⟩,⟨Z921,Z4549,Z7699,Z921⟩,⟨(R u93 Z1530 93),(R Z5331 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),Z5886,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R Z6876 u68 68),(R u1 Z195 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4911 u100 100),Z7834,(R (R Z1041 u68 68) u88 88)⟩,⟨(R Z1763 u102 102),(R (R Z5461 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2650 u60 60),Z6120,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z496,Z4071,Z7179,Z496⟩,⟨(R u93 Z1286 93),(R Z5064 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2157,Z2157⟩,⟨(R u24 Z2849 24),Z6410,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u16 Z582 16),Z4328,Z7492,(R u16 Z582 16)⟩,⟨Z1419,(R Z5198 u100 100),Z1419,Z1419⟩,⟨Z2257,(R (R Z5740 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3205,Z6636,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R Z6801 u68 68),(R u65 Z28 65)⟩,⟨Z958,(R Z4599 u102 102),Z7740,Z958⟩,⟨(R u29 Z1567 29),(R Z5369 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z5988 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3767,Z6996,(R u72 Z276 72)⟩,⟨Z1114,(R Z4948 u120 120),Z1114,Z1114⟩,⟨Z1822,(R Z5495 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z6192,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4124,Z7261,Z512⟩,⟨Z1336,Z5086,Z1336,Z1336⟩,⟨Z2177,Z5586,Z2177,Z2177⟩,⟨(R Z2967 u60 60),Z6498,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4367,Z7533,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1450,(R Z5231 u120 120),Z1450,Z1450⟩,⟨(R u109 Z2317 109),(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,Z6672,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z6833 u68 68),(R u65 Z68 65)⟩,⟨Z986,(R Z4647 u103 103),Z7767,Z986⟩,⟨(R u24 Z1624 24),(R (R Z5400 u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2553 113),(R Z6024 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3830,Z7085,(R u72 Z332 72)⟩,⟨(R u24 Z1154 24),(R Z4998 u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1946 u40 40),Z5521,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2759,Z6232,Z2759,Z2759⟩⟩,⟨⟨Z545,Z4187,Z7325,Z545⟩,⟨Z1359,Z5114,Z1359,Z1359⟩,⟨Z2204,(R (R Z5650 u60 60) u124 124),Z2204,Z2204⟩,⟨Z3011,Z6546,Z3011,Z3011⟩⟩,⟨⟨Z724,Z4419,Z7563,Z724⟩,⟨(R u29 Z1475 29),(R Z5264 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),(R (R Z5813 u102 102) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,Z6697,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z6851 u68 68),(R u65 Z125 65)⟩,⟨Z1003,(R Z4718 u120 120),Z7791,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5427 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6068,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z460,Z3879,Z7138,Z460⟩,⟨(R u24 Z1203 24),(R Z5034 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2089 45),(R (R Z5543 u100 100) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2804,Z6350,Z2804,Z2804⟩⟩,⟨⟨Z564,Z4251,Z7377,Z564⟩,⟨Z1394,(R (R Z5161 u102 102) u120 120),Z1394,Z1394⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,⟨(R Z3050 u124 124),Z6578,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4498 u120 120),Z7614,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u112 (R u109 Z2412 109) 112),Z5842,(R u112 (R u109 Z2412 109) 112),(R u112 (R u109 Z2412 109) 112)⟩,⟨Z3384,(R Z6743 u68 68),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z6772 u68 68),(R u1 Z11 1)⟩,⟨Z925,(R Z4568 u100 100),Z7717,Z925⟩,⟨(R u93 Z1534 93),Z5339,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z5956 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3721,(R Z6880 u68 68),(R u65 Z227 65)⟩,⟨Z1065,Z4921,Z7839,Z1065⟩,⟨Z1772,(R (R Z5469 u100 100) u120 120),Z1772,Z1772⟩,⟨(R Z2654 u60 60),Z6136,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z500,(R Z4083 u100 100),Z7208,Z500⟩,⟨Z1304,(R Z5069 u120 120),Z1304,Z1304⟩,⟨Z2161,(R Z5568 u120 120),Z2161,Z2161⟩,⟨(R u24 Z2858 24),Z6424,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z594,(R Z4336 u102 102),Z7498,Z594⟩,⟨Z1430,(R (R Z5205 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2272,(R Z5749 u120 120),Z2272,Z2272⟩,⟨Z3211,Z6644,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3563,(R Z6807 u68 68),Z35⟩,⟨Z967,(R (R (R Z4612 u60 60) u102 102) u124 124),Z7751,Z967⟩,⟨(R u93 Z1581 93),(R Z5375 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),(R Z5996 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3794,Z7007,(R u72 Z287 72)⟩,⟨Z1131,Z4959,Z1131,Z1131⟩,⟨Z1832,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1832,Z1832⟩,⟨Z2734,Z6200,Z2734,Z2734⟩⟩,⟨⟨Z524,Z4136,Z7274,Z524⟩,⟨Z1345,(R Z5094 u103 103),Z1345,Z1345⟩,⟨Z2182,(R (R Z5613 u100 100) u120 120),Z2182,Z2182⟩,⟨Z2978,Z6512,Z2978,Z2978⟩⟩,⟨⟨Z671,(R Z4388 u102 102),Z7538,Z671⟩,⟨Z1460,Z5236,Z1460,Z1460⟩,⟨(R u109 Z2321 109),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3273,Z6678,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3613,(R Z6837 u68 68),(R Z87 u68 68)⟩,⟨Z991,Z4667,Z7779,Z991⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5412 u60 60) u120 120) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6034,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3854,Z7097,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1167,Z5005,Z1167,Z1167⟩,⟨Z1989,Z5525,Z1989,Z1989⟩,⟨(R (R Z2781 u102 102) u120 120),Z6254,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z550,Z4207,Z7346,Z550⟩,⟨Z1370,(R Z5134 u120 120),Z1370,Z1370⟩,⟨Z2211,Z5662,Z2211,Z2211⟩,⟨Z3018,Z6551,Z3018,Z3018⟩⟩,⟨⟨(R Z771 u80 80),(R Z4438 u103 103),Z7590,(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 (R u109 Z2359 109) 112),(R (R Z5819 u103 103) u120 120),(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3335,Z6708,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3674,(R Z6863 u68 68),(R u65 Z129 65)⟩,⟨(R u24 Z1007 24),(R (R Z4724 u60 60) u124 124),Z7818,(R u24 Z1007 24)⟩,⟨Z1725,(R Z5434 u102 102),Z1725,Z1725⟩,⟨(R u113 Z2605 113),Z6080,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3883,Z7152,Z472⟩,⟨(R u24 Z1210 24),(R Z5043 u120 120),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2116 109),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2828,Z6366,Z2828,Z2828⟩⟩,⟨⟨Z568,Z4270,Z7383,Z568⟩,⟨Z1402,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1402,Z1402⟩,⟨Z2232,(R (R Z5705 u60 60) u124 124),Z2232,Z2232⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6586,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4504 u60 60) u124 124),Z7622,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u112 (R u104 Z2466 104) 112),(R (R Z5850 u60 60) u124 124),(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3417,(R Z6748 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z6776 u68 68),(R u65 Z20 65)⟩,⟨Z931,(R (R (R Z4579 u60 60) u100 100) u124 124),Z7725,Z931⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z5964 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3733,Z6948,Z244⟩,⟨(R u93 Z1082 93),(R Z4929 u103 103),Z7848,(R u93 Z1082 93)⟩,⟨Z1811,(R (R Z5477 u102 102) u120 120),Z1811,Z1811⟩,⟨(R (R Z2678 u100 100) u124 124),Z6149,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z504,Z4099,Z7223,Z504⟩,⟨Z1322,Z5074,Z1322,Z1322⟩,⟨Z2166,(R (R Z5574 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u113 Z2927 113),Z6432,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4354 u120 120),Z7517,(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1438 u60 60),Z5211,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2298 45),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3235,Z6656,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z6812 u68 68),(R u1 Z39 1)⟩,⟨Z971,(R Z4627 u103 103),Z7755,Z971⟩,⟨(R u93 Z1591 93),(R Z5381 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6008 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z316,Z3800,Z7025,Z316⟩,⟨(R Z1142 u88 88),(R Z4971 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1839 u40 40),(R (R Z5507 u60 60) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2748,Z6214,Z2748,Z2748⟩⟩,⟨⟨Z533,(R Z4155 u102 102),Z7283,Z533⟩,⟨Z1350,Z5104,Z1350,Z1350⟩,⟨Z2186,(R Z5623 u102 102),Z2186,Z2186⟩,⟨Z2991,Z6524,Z2991,Z2991⟩⟩,⟨⟨Z696,(R Z4405 u120 120),Z7549,Z696⟩,⟨(R Z1464 u124 124),Z5246,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2325 109),(R Z5796 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u112 Z3293 112),Z6683,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z6842 u68 68),(R u1 Z91 1)⟩,⟨(R u24 Z995 24),Z4687,Z7783,(R u24 Z995 24)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5416 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6046,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7106,(R u65 Z434 65)⟩,⟨Z1193,(R Z5015 u100 100),Z1193,Z1193⟩,⟨Z1996,Z5531,Z1996,Z1996⟩,⟨(R Z2785 u102 102),Z6268,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z556,(R Z4223 u103 103),Z7355,Z556⟩,⟨Z1381,(R Z5140 u103 103),Z1381,Z1381⟩,⟨Z2215,(R (R Z5676 u102 102) u120 120),Z2215,Z2215⟩,⟨Z3042,Z6558,Z3042,Z3042⟩⟩,⟨⟨Z776,(R (R Z4458 u60 60) u124 124),Z7598,Z776⟩,⟨(R u93 Z1489 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),(R Z5827 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3353,(R Z6724 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3680,(R Z6867 u68 68),Z161⟩,⟨Z1019,Z4731,Z7823,Z1019⟩,⟨Z1735,Z5441,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6090,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z480,Z3887,Z7159,Z480⟩,⟨(R u24 Z1219 24),(R Z5053 u120 120),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2136,(R Z5553 u102 102),Z2136,Z2136⟩,⟨(R (R Z2836 u103 103) u120 120),Z6378,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z573,(R Z4300 u120 120),Z7389,Z573⟩,⟨Z1409,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1409,Z1409⟩,⟨Z2238,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6591,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,(R Z4519 u102 102),Z7632,Z883⟩,⟨(R u29 Z1506 29),(R Z5317 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u112 Z2473 112),(R Z5859 u120 120),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,(R Z6754 u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R Z6796 u68 68),(R u65 Z24 65)⟩,⟨Z936,(R Z4587 u100 100),Z7736,Z936⟩,⟨(R u29 Z1557 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z5976 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3739,Z6969,Z267⟩,⟨(R u24 Z1096 24),Z4935,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1815 u100 100),(R (R Z5484 u103 103) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2682 49),Z6168,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,(R (R Z4112 u60 60) u124 124),Z7250,Z508⟩,⟨Z1330,Z5081,Z1330,Z1330⟩,⟨Z2173,(R Z5582 u120 120),Z2173,Z2173⟩,⟨Z2942,Z6444,Z2942,Z2942⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4360 u60 60) u124 124),Z7526,(R (R Z617 u68 68) u80 80)⟩,⟨Z1442,(R (R Z5219 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R Z5767 u100 100) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3254,Z6664,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R Z6817 u68 68),(R u1 Z44 1)⟩,⟨Z982,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7761,Z982⟩,⟨(R u93 Z1595 93),(R (R Z5393 u103 103) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R Z6016 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3816,Z7061,(R Z325 u8 8)⟩,⟨Z1146,Z4977,Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R Z5513 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,Z6220,Z2754,Z2754⟩⟩,⟨⟨Z541,(R (R Z4178 u60 60) u124 124),Z7310,Z541⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨Z2197,Z5642,Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z6536,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4410 u60 60) u124 124),Z7553,(R Z719 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5259 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3312 u120 120) u124 124),Z6692,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R Z6846 u68 68),(R u1 Z101 1)⟩,⟨Z999,(R (R (R Z4711 u60 60) u120 120) u124 124),Z7787,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5422 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6060,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,Z7132,(R u65 Z447 65)⟩,⟨(R Z1198 u88 88),(R Z5028 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2001 u40 40),(R Z5538 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2796,Z6276,Z2796,Z2796⟩⟩,⟨⟨Z560,(R (R Z4242 u60 60) u124 124),Z7363,Z560⟩,⟨Z1385,(R (R Z5145 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2220,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2220,Z2220⟩,⟨(R Z3046 u124 124),Z6566,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4463,Z7602,(R u16 Z789 16)⟩,⟨(R u93 Z1493 93),(R Z5294 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3363,(R Z6735 u68 68),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z165,Z3707,(R Z6871 u68 68),Z165⟩,⟨(R Z1037 u88 88),Z4907,Z7827,(R Z1037 u88 88)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5452,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2628,Z6102,Z2628,Z2628⟩⟩,⟨⟨Z489,Z4056,Z7165,Z489⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5057,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2150,(R Z5558 u102 102),Z2150,Z2150⟩,⟨Z2841,Z6388,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z577 16),Z4315,Z7394,(R u16 Z577 16)⟩,⟨Z1413,(R (R Z5191 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2242,(R Z5731 u103 103),Z2242,Z2242⟩,⟨Z3182,Z6600,Z3182,Z3182⟩⟩,⟨⟨Z906,(R (R Z4542 u60 60) u124 124),Z7692,Z906⟩,⟨(R u29 Z1510 29),Z5326,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,(R Z6759 u68 68),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z6768 u68 68),(R u1 Z6 1)⟩,⟨Z922,(R (R Z4555 u100 100) u102 102),Z7702,Z922⟩,⟨(R u93 Z1531 93),(R Z5332 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2503 49),Z5926,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z218,Z3716,(R Z6877 u68 68),Z218⟩,⟨(R u29 Z1044 29),(R Z4913 u103 103),Z7835,(R u29 Z1044 29)⟩,⟨Z1765,(R (R Z5464 u100 100) u102 102),Z1765,Z1765⟩,⟨Z2651,Z6130,Z2651,Z2651⟩⟩,⟨⟨Z497,Z4074,Z7181,Z497⟩,⟨(R u93 Z1287 93),(R Z5065 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,(R Z5564 u103 103),Z2158,Z2158⟩,⟨Z2851,Z6412,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z583 16),(R Z4332 u100 100),Z7494,(R u16 Z583 16)⟩,⟨Z1421,(R Z5199 u102 102),Z1421,Z1421⟩,⟨(R Z2266 u60 60),Z5742,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3207,Z6637,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z6802 u68 68),(R u65 Z29 65)⟩,⟨Z959,(R (R Z4607 u102 102) u120 120),Z7748,Z959⟩,⟨(R u29 Z1568 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R Z5990 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3773,Z6999,Z281⟩,⟨Z1120,(R (R Z4949 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1826,(R (R Z5496 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2720 113),Z6194,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z518,Z4126,Z7264,Z518⟩,⟨Z1337,Z5087,Z1337,Z1337⟩,⟨Z2178,(R (R Z5595 u60 60) u124 124),Z2178,Z2178⟩,⟨(R Z2969 u60 60),Z6500,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4378,Z7534,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,(R (R Z5232 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2318 109),(R (R Z5784 u100 100) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3264,Z6673,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z6834 u68 68),(R u65 Z69 65)⟩,⟨Z988,(R (R Z4662 u60 60) u124 124),Z7776,Z988⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5404 u120 120),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u113 Z2554 113),(R Z6026 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3843,Z7088,(R u72 Z334 72)⟩,⟨(R u24 Z1155 24),(R (R Z4999 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1947 u40 40),(R Z5522 u100 100),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2760,Z6238,Z2760,Z2760⟩⟩,⟨⟨Z546,Z4190,Z7327,Z546⟩,⟨Z1360,Z5116,Z1360,Z1360⟩,⟨Z2205,(R (R Z5651 u60 60) u124 124),Z2205,Z2205⟩,⟨Z3012,Z6547,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z729 16),Z4420,Z7566,(R u16 Z729 16)⟩,⟨(R u29 Z1477 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z6700,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R Z6852 u68 68),(R u65 Z126 65)⟩,⟨Z1004,(R Z4719 u120 120),Z7792,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z6074,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z465,Z3880,Z7139,Z465⟩,⟨(R u24 Z1205 24),(R Z5035 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u45 Z2090 45),(R Z5544 u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2807,Z6358,Z2807,Z2807⟩⟩,⟨⟨Z565,Z4254,Z7378,Z565⟩,⟨Z1395,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1395,Z1395⟩,⟨Z2229,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2229,Z2229⟩,⟨Z3051,Z6580,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4500 u120 120),Z7617,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5308 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,(R Z6744 u68 68),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z6773 u68 68),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4573 u100 100) u120 120),Z7718,Z926⟩,⟨(R u93 Z1535 93),(R Z5342 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z5958 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R Z6882 u68 68),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z4922,Z7844,(R u93 Z1070 93)⟩,⟨Z1786,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1786,Z1786⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6142,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z501,(R Z4084 u100 100),Z7210,Z501⟩,⟨Z1307,(R (R Z5070 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2162,(R (R Z5569 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2893,Z6426,Z2893,Z2893⟩⟩,⟨⟨Z595,(R Z4338 u103 103),Z7500,Z595⟩,⟨Z1434,Z5206,Z1434,Z1434⟩,⟨(R u112 Z2275 112),(R (R Z5750 u60 60) u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3216,Z6648,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z6808 u68 68),(R u1 Z36 1)⟩,⟨Z968,(R Z4615 u102 102),Z7752,Z968⟩,⟨(R u93 Z1582 93),(R (R Z5378 u100 100) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R Z6002 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3795,Z7008,(R Z298 u102 102)⟩,⟨Z1138,(R (R Z4963 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1833,(R Z5504 u120 120),Z1833,Z1833⟩,⟨Z2737,Z6208,Z2737,Z2737⟩⟩,⟨⟨Z525,Z4147,Z7279,Z525⟩,⟨Z1347,(R Z5098 u120 120),Z1347,Z1347⟩,⟨Z2183,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2183,Z2183⟩,⟨Z2979,Z6514,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z682 16),(R Z4391 u103 103),Z7546,(R u16 Z682 16)⟩,⟨(R Z1461 u124 124),(R Z5239 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2322 109),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3279,Z6680,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z6838 u68 68),Z88⟩,⟨Z992,(R (R Z4682 u60 60) u124 124),Z7780,Z992⟩,⟨(R Z1654 u88 88),(R Z5413 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),Z6036,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z3855,Z7100,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1187,(R Z5008 u120 120),Z1187,Z1187⟩,⟨Z1990,Z5526,Z1990,Z1990⟩,⟨(R Z2782 u120 120),Z6256,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z551,Z4212,Z7348,Z551⟩,⟨Z1374,(R (R Z5135 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2212,(R Z5666 u100 100),Z2212,Z2212⟩,⟨(R Z3023 u60 60),Z6552,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4439 u103 103),Z7592,(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5281 u102 102) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3337,Z6712,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R Z6864 u68 68),(R u65 Z130 65)⟩,⟨(R u24 Z1008 24),(R (R Z4726 u60 60) u124 124),Z7819,(R u24 Z1008 24)⟩,⟨Z1730,Z5437,Z1730,Z1730⟩,⟨(R u113 Z2612 113),Z6082,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3884,Z7153,Z475⟩,⟨(R u24 Z1212 24),(R (R Z5044 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2121 109),(R Z5549 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z6368,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z570 16),(R Z4276 u100 100),Z7384,(R u16 Z570 16)⟩,⟨Z1406,(R Z5174 u120 120),Z1406,Z1406⟩,⟨Z2235,(R (R Z5706 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6588,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4506,Z7624,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5313,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u112 Z2467 112),(R (R Z5851 u60 60) u124 124),(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨Z3422,(R Z6750 u68 68),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R Z6778 u68 68),(R u65 Z21 65)⟩,⟨Z932,(R (R (R Z4580 u60 60) u100 100) u124 124),Z7726,Z932⟩,⟨(R u29 Z1554 29),(R Z5353 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z5966 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3735,Z6950,Z247⟩,⟨(R u93 Z1083 93),Z4930,Z7851,(R u93 Z1083 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5478 u60 60) u102 102) u124 124),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6150,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z505,(R Z4106 u120 120),Z7225,Z505⟩,⟨Z1323,Z5077,Z1323,Z1323⟩,⟨Z2170,Z5575,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z6434,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4356 u120 120),Z7521,(R (R Z613 u68 68) u80 80)⟩,⟨(R Z1439 u60 60),(R Z5213 u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2299 45),(R (R Z5759 u100 100) u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,Z6658,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z6813 u68 68),(R u1 Z41 1)⟩,⟨Z972,(R (R Z4634 u103 103) u120 120),Z7758,Z972⟩,⟨(R u93 Z1592 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z6010 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,Z3810,Z7029,Z320⟩,⟨(R Z1143 u88 88),Z4973,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨Z2749,Z6217,Z2749,Z2749⟩⟩,⟨⟨Z534,(R Z4159 u103 103),Z7285,Z534⟩,⟨Z1351,(R Z5106 u102 102),Z1351,Z1351⟩,⟨Z2187,(R (R Z5628 u103 103) u120 120),Z2187,Z2187⟩,⟨(R Z2993 u124 124),Z6528,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z714,(R Z4406 u120 120),Z7550,Z714⟩,⟨(R Z1465 u124 124),(R Z5254 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z5798 u102 102) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,Z6684,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R Z6843 u68 68),(R u1 Z92 1)⟩,⟨(R u24 Z996 24),Z4691,Z7784,(R u24 Z996 24)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5417,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z6050,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7128,(R u65 Z440 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5018 u60 60) u100 100) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1998 u40 40),(R Z5532 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6270,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z557,Z4231,Z7356,Z557⟩,⟨Z1382,Z5141,Z1382,Z1382⟩,⟨Z2217,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2217,Z2217⟩,⟨Z3043,Z6560,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4459 u60 60) u124 124),Z7599,(R u16 Z778 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3355,(R Z6726 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3682,(R Z6868 u68 68),(R Z162 u8 8)⟩,⟨Z1024,Z4904,Z7824,Z1024⟩,⟨Z1736,Z5443,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6092,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,Z3888,Z7160,Z483⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z5054 u60 60) u124 124),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2144,(R (R Z5555 u102 102) u120 120),Z2144,Z2144⟩,⟨(R (R Z2837 u103 103) u120 120),Z6380,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z574,(R (R Z4302 u60 60) u124 124),Z7390,Z574⟩,⟨Z1410,(R Z5188 u120 120),Z1410,Z1410⟩,⟨Z2239,(R Z5725 u103 103),Z2239,Z2239⟩,⟨Z3158,Z6592,Z3158,Z3158⟩⟩,⟨⟨Z894,(R Z4523 u103 103),Z7688,Z894⟩,⟨(R u29 Z1507 29),(R Z5318 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R (R Z5860 u60 60) u124 124),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3458,(R Z6755 u68 68),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R Z6797 u68 68),(R u65 Z25 65)⟩,⟨Z941,(R Z4588 u100 100),Z7737,Z941⟩,⟨(R u29 Z1564 29),(R Z5363 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z5978 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3756,Z6987,(R Z268 u8 8)⟩,⟨(R u24 Z1107 24),Z4938,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1817 u103 103),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),Z6170,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4115,Z7252,Z509⟩,⟨Z1331,Z5082,Z1331,Z1331⟩,⟨Z2174,(R Z5583 u120 120),Z2174,Z2174⟩,⟨Z2946,Z6448,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4362,Z7528,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1444,Z5220,Z1444,Z1444⟩,⟨(R u109 Z2314 109),(R (R Z5770 u100 100) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,Z6666,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R Z6829 u68 68),(R u1 Z45 1)⟩,⟨Z983,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7762,Z983⟩,⟨Z1604,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2550 113),(R Z6018 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3817,Z7063,(R u72 Z328 72)⟩,⟨(R Z1147 u88 88),Z4978,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5514,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2755,Z6222,Z2755,Z2755⟩⟩,⟨⟨Z542,(R (R Z4179 u60 60) u124 124),Z7313,Z542⟩,⟨Z1356,(R Z5111 u120 120),Z1356,Z1356⟩,⟨Z2198,(R (R (R Z5647 u60 60) u120 120) u124 124),Z2198,Z2198⟩,⟨Z2997,Z6542,Z2997,Z2997⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4411 u60 60) u124 124),Z7554,(R Z720 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5260 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R Z5806 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z6693,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R Z6847 u68 68),(R u1 Z102 1)⟩,⟨(R u24 Z1000 24),(R (R (R Z4712 u60 60) u120 120) u124 124),Z7788,(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5423 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6062,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,Z7133,(R u65 Z452 65)⟩,⟨(R Z1199 u88 88),(R Z5029 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2002 u40 40),(R (R Z5539 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2797,Z6280,Z2797,Z2797⟩⟩,⟨⟨Z561,(R (R Z4243 u60 60) u124 124),Z7364,Z561⟩,⟨Z1388,(R Z5150 u100 100),Z1388,Z1388⟩,⟨Z2222,(R Z5689 u120 120),Z2222,Z2222⟩,⟨(R Z3047 u124 124),Z6568,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4474 u100 100),Z7604,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1494 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3373,(R Z6738 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3708,(R Z6873 u68 68),(R Z166 u8 8)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4908,Z7828,(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5455 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2644,Z6106,Z2644,Z2644⟩⟩,⟨⟨Z491,Z4057,Z7168,Z491⟩,⟨Z1254,Z5059,Z1254,Z1254⟩,⟨Z2151,(R Z5559 u103 103),Z2151,Z2151⟩,⟨(R u24 Z2844 24),Z6394,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u16 Z578 16),Z4316,Z7397,(R u16 Z578 16)⟩,⟨Z1414,Z5193,Z1414,Z1414⟩,⟨Z2244,(R Z5734 u120 120),Z2244,Z2244⟩,⟨Z3183,Z6630,Z3183,Z3183⟩⟩,⟨⟨Z907,(R (R Z4543 u60 60) u124 124),Z7694,Z907⟩,⟨(R u93 Z1527 93),Z5328,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3467,(R Z6760 u68 68),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z6769 u68 68),(R u1 Z8 1)⟩,⟨Z923,(R (R Z4556 u100 100) u102 102),Z7703,Z923⟩,⟨(R u93 Z1532 93),(R Z5336 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z5942,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R Z6878 u68 68),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z4915,Z7836,(R u29 Z1050 29)⟩,⟨Z1770,(R Z5466 u100 100),Z1770,Z1770⟩,⟨(R Z2652 u60 60),Z6132,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z498,Z4075,Z7183,Z498⟩,⟨(R u93 Z1292 93),Z5066,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R Z5565 u103 103),Z2159,Z2159⟩,⟨(R u24 Z2853 24),Z6414,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4333 u102 102),Z7495,(R u16 Z584 16)⟩,⟨Z1425,(R Z5200 u103 103),Z1425,Z1425⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R (R Z5747 u60 60) u120 120) u124 124),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3208,Z6638,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z6803 u68 68),(R u65 Z31 65)⟩,⟨Z960,(R (R Z4608 u102 102) u120 120),Z7749,Z960⟩,⟨(R u29 Z1569 29),Z5372,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,(R Z5992 u68 68),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z284 72),Z3774,Z7002,(R u72 Z284 72)⟩,⟨Z1127,(R Z4956 u100 100),Z1127,Z1127⟩,⟨Z1827,Z5497,Z1827,Z1827⟩,⟨(R u113 Z2726 113),Z6196,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z519,Z4131,Z7272,Z519⟩,⟨Z1342,Z5089,Z1342,Z1342⟩,⟨Z2179,Z5601,Z2179,Z2179⟩,⟨(R Z2970 u60 60),Z6508,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4385 u102 102),Z7535,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1453,Z5233,Z1453,Z1453⟩,⟨(R u109 Z2319 109),(R (R Z5785 u100 100) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3266,Z6674,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R Z6835 u68 68),(R u65 Z70 65)⟩,⟨Z989,(R (R Z4663 u60 60) u124 124),Z7777,Z989⟩,⟨Z1639,(R (R Z5405 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R Z6028 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3847,Z7089,Z343⟩,⟨(R u24 Z1158 24),(R Z5002 u100 100),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1948 u40 40),(R Z5523 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2769,Z6244,Z2769,Z2769⟩⟩,⟨⟨Z547,Z4196,Z7331,Z547⟩,⟨Z1368,(R (R Z5124 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2209,(R (R Z5660 u60 60) u124 124),Z2209,Z2209⟩,⟨Z3015,Z6548,Z3015,Z3015⟩⟩,⟨⟨Z750,Z4422,Z7582,Z750⟩,⟨(R u29 Z1483 29),(R (R Z5273 u100 100) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3328,Z6704,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R Z6853 u68 68),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z4722 u60 60) u124 124),Z7793,Z1005⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6076,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z466,Z3881,Z7142,Z466⟩,⟨(R u24 Z1206 24),(R (R Z5039 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2110 109),(R Z5545 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2809,Z6362,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z566 16),Z4258,Z7379,(R u16 Z566 16)⟩,⟨Z1396,(R Z5163 u102 102),Z1396,Z1396⟩,⟨Z2230,(R Z5703 u120 120),Z2230,Z2230⟩,⟨Z3105,Z6582,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4502 u60 60) u124 124),Z7618,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),(R Z5309 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R Z5848 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3386,(R Z6745 u68 68),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z6774 u68 68),(R u1 Z18 1)⟩,⟨Z927,(R (R Z4576 u100 100) u120 120),Z7722,Z927⟩,⟨(R u93 Z1536 93),Z5345,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R Z5960 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3725,Z6912,(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z4923,Z7845,(R u93 Z1076 93)⟩,⟨Z1788,(R Z5474 u102 102),Z1788,Z1788⟩,⟨(R (R Z2676 u120 120) u124 124),Z6146,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z502,(R Z4087 u102 102),Z7211,Z502⟩,⟨Z1316,Z5071,Z1316,Z1316⟩,⟨Z2164,Z5571,Z2164,Z2164⟩,⟨(R u49 Z2895 49),Z6428,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z601,(R Z4340 u103 103),Z7512,Z601⟩,⟨(R Z1435 u60 60),Z5208,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u112 Z2281 112),(R (R Z5751 u60 60) u124 124),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,Z6652,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z6809 u68 68),(R u1 Z37 1)⟩,⟨Z969,(R Z4616 u102 102),Z7753,Z969⟩,⟨(R u93 Z1583 93),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),(R Z6004 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3797,Z7017,Z300⟩,⟨Z1140,Z4964,Z1140,Z1140⟩,⟨Z1834,(R Z5505 u120 120),Z1834,Z1834⟩,⟨Z2742,Z6210,Z2742,Z2742⟩⟩,⟨⟨Z528,Z4148,Z7281,Z528⟩,⟨Z1348,(R (R Z5099 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2184,(R (R Z5621 u102 102) u120 120),Z2184,Z2184⟩,⟨Z2989,Z6518,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z685 16),(R Z4392 u103 103),Z7547,(R u16 Z685 16)⟩,⟨(R Z1462 u124 124),(R (R Z5244 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3288 u48 48),Z6681,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z6839 u68 68),(R u1 Z89 1)⟩,⟨Z993,(R (R Z4683 u60 60) u124 124),Z7781,Z993⟩,⟨(R Z1655 u80 80),(R Z5414 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,Z6038,Z2574,Z2574⟩⟩,⟨⟨Z406,Z3857,Z7101,Z406⟩,⟨Z1190,(R (R Z5009 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1994,(R Z5528 u120 120),Z1994,Z1994⟩,⟨(R (R Z2783 u102 102) u120 120),Z6258,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z554,(R Z4215 u100 100),Z7349,Z554⟩,⟨Z1377,(R Z5138 u100 100),Z1377,Z1377⟩,⟨Z2213,(R (R Z5668 u100 100) u120 120),Z2213,Z2213⟩,⟨Z3037,Z6554,Z3037,Z3037⟩⟩,⟨⟨(R Z773 u80 80),Z4446,Z7594,(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R Z6721 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3677,(R Z6865 u68 68),(R Z139 u68 68)⟩,⟨Z1009,(R (R Z4727 u60 60) u124 124),Z7821,Z1009⟩,⟨Z1733,(R Z5439 u120 120),Z1733,Z1733⟩,⟨(R u113 Z2613 113),Z6086,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,Z3885,Z7154,Z476⟩,⟨(R u24 Z1214 24),Z5045,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2122 109),(R Z5550 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6374,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4297 u120 120),Z7386,(R u16 Z571 16)⟩,⟨Z1407,(R (R Z5175 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2236,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6589,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4510,Z7625,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5314,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3427,(R Z6751 u68 68),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z6793 u68 68),(R u65 Z22 65)⟩,⟨Z933,(R Z4583 u100 100),Z7734,Z933⟩,⟨(R u29 Z1555 29),Z5357,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R Z5968 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3737,Z6952,Z256⟩,⟨Z1091,(R Z4933 u120 120),Z1091,Z1091⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5480 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6154,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z506,(R (R Z4110 u60 60) u124 124),Z7241,Z506⟩,⟨Z1327,(R Z5079 u102 102),Z1327,Z1327⟩,⟨Z2171,Z5576,Z2171,Z2171⟩,⟨(R u113 Z2934 113),Z6436,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4358 u60 60) u124 124),Z7522,(R Z615 u68 68)⟩,⟨Z1440,Z5216,Z1440,Z1440⟩,⟨(R u45 Z2306 45),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3242,Z6660,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z6814 u68 68),(R u1 Z42 1)⟩,⟨Z979,(R (R Z4635 u103 103) u120 120),Z7759,Z979⟩,⟨(R u93 Z1593 93),(R Z5388 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z6012 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3811,Z7055,(R Z321 u8 8)⟩,⟨(R Z1144 u88 88),(R Z4975 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5511 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,Z6218,Z2750,Z2750⟩⟩,⟨⟨Z536,Z4167,Z7287,Z536⟩,⟨Z1353,(R Z5107 u103 103),Z1353,Z1353⟩,⟨Z2188,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z6532,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z715,(R Z4407 u120 120),Z7551,Z715⟩,⟨(R u29 Z1468 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u112 Z3300 112),Z6688,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R Z6844 u68 68),(R u1 Z99 1)⟩,⟨Z997,(R (R (R Z4709 u60 60) u120 120) u124 124),Z7785,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6052,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,Z7130,(R u65 Z441 65)⟩,⟨(R Z1196 u88 88),(R (R Z5025 u102 102) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1999 u40 40),(R Z5534 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2787,Z6272,Z2787,Z2787⟩⟩,⟨⟨Z558,(R Z4238 u120 120),Z7357,Z558⟩,⟨Z1383,Z5142,Z1383,Z1383⟩,⟨Z2218,(R Z5681 u103 103),Z2218,Z2218⟩,⟨Z3044,Z6562,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4460 u60 60) u124 124),Z7600,(R u16 Z780 16)⟩,⟨(R u93 Z1491 93),(R Z5290 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R Z6728 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3684,(R Z6869 u68 68),(R Z163 u8 8)⟩,⟨Z1030,Z4905,Z7825,Z1030⟩,⟨Z1737,(R Z5450 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2617 113),Z6096,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z486,Z4051,Z7162,Z486⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5055 u60 60) u124 124),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2145,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2145,Z2145⟩,⟨(R (R Z2838 u103 103) u120 120),Z6382,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z575,Z4313,Z7391,Z575⟩,⟨Z1411,(R Z5189 u120 120),Z1411,Z1411⟩,⟨Z2240,(R (R Z5728 u103 103) u120 120),Z2240,Z2240⟩,⟨Z3169,Z6596,Z3169,Z3169⟩⟩,⟨⟨Z904,(R Z4538 u120 120),Z7690,Z904⟩,⟨(R u29 Z1508 29),(R Z5323 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u112 (R u104 Z2478 104) 112),(R (R Z5861 u60 60) u124 124),(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,⟨Z3462,(R Z6757 u68 68),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R Z6799 u68 68),(R u65 Z26 65)⟩,⟨Z944,(R (R Z4591 u102 102) u103 103),Z7738,Z944⟩,⟨(R u29 Z1565 29),(R Z5364 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z5980 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3763,Z6989,(R Z270 u8 8)⟩,⟨(R u24 Z1108 24),Z4941,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1820,(R Z5490 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2713 113),Z6178,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z4119,Z7258,Z510⟩,⟨Z1333,(R Z5084 u120 120),Z1333,Z1333⟩,⟨Z2175,(R (R Z5584 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2956,Z6494,Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4364,Z7530,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1445,Z5224,Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,Z6668,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z6830 u68 68),(R u65 Z66 65)⟩,⟨Z984,(R Z4643 u103 103),Z7763,Z984⟩,⟨Z1606,(R Z5395 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R Z6020 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3818,Z7064,(R u72 Z329 72)⟩,⟨Z1148,Z4980,Z1148,Z1148⟩,⟨Z1943,(R Z5517 u120 120),Z1943,Z1943⟩,⟨Z2757,Z6224,Z2757,Z2757⟩⟩,⟨⟨Z543,(R (R Z4180 u60 60) u124 124),Z7314,Z543⟩,⟨Z1357,(R (R Z5112 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2199,(R Z5648 u120 120),Z2199,Z2199⟩,⟨(R Z2998 u124 124),Z6544,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4415,Z7556,(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z5261,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z6694,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R Z6849 u68 68),(R u1 Z103 1)⟩,⟨(R u24 Z1001 24),(R Z4715 u120 120),Z7789,(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5424,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6064,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z455,Z3877,Z7134,Z455⟩,⟨Z1200,(R (R Z5032 u103 103) u120 120),Z1200,Z1200⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨Z2801,Z6288,Z2801,Z2801⟩⟩,⟨⟨Z562,(R (R Z4244 u60 60) u124 124),Z7365,Z562⟩,⟨Z1391,(R (R Z5153 u100 100) u120 120),Z1391,Z1391⟩,⟨Z2223,(R Z5694 u120 120),Z2223,Z2223⟩,⟨(R Z3048 u124 124),Z6574,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R Z4475 u100 100),Z7612,(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u93 Z1495 93),(R Z5299 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u112 (R u109 Z2409 109) 112),(R Z5837 u103 103),(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,⟨Z3375,(R Z6741 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3710,(R Z6874 u68 68),(R Z167 u8 8)⟩,⟨(R Z1039 u68 68),Z4909,Z7829,(R Z1039 u68 68)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5457,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2647,Z6114,Z2647,Z2647⟩⟩,⟨⟨Z492,Z4059,Z7169,Z492⟩,⟨(R u29 Z1255 29),Z5062,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,(R Z5560 u103 103),Z2152,Z2152⟩,⟨Z2845,Z6400,Z2845,Z2845⟩⟩,⟨⟨Z579,Z4318,Z7490,Z579⟩,⟨Z1415,Z5194,Z1415,Z1415⟩,⟨Z2246,(R (R Z5735 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3195,Z6632,Z3195,Z3195⟩⟩,⟨⟨Z908,(R (R Z4544 u60 60) u124 124),Z7696,Z908⟩,⟨(R u93 Z1528 93),Z5329,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),(R Z5871 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3471,(R Z6763 u68 68),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z6770 u68 68),(R u1 Z9 1)⟩,⟨Z924,(R Z4567 u100 100),Z7704,Z924⟩,⟨(R u93 Z1533 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z5954 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R Z6879 u68 68),(R u65 Z226 65)⟩,⟨(R u29 Z1056 29),(R (R Z4918 u60 60) u124 124),Z7838,(R u29 Z1056 29)⟩,⟨Z1771,(R Z5467 u100 100),Z1771,Z1771⟩,⟨(R Z2653 u60 60),Z6134,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z499,Z4080,Z7187,Z499⟩,⟨(R u93 Z1293 93),Z5067,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2160,Z5566,Z2160,Z2160⟩,⟨(R u24 Z2855 24),Z6416,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z585,(R Z4334 u102 102),Z7496,Z585⟩,⟨Z1427,(R Z5204 u120 120),Z1427,Z1427⟩,⟨(R u112 Z2269 112),(R Z5748 u120 120),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3209,Z6640,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,(R Z6805 u68 68),(R u65 Z34 65)⟩,⟨Z962,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7750,Z962⟩,⟨(R u93 Z1580 93),(R (R Z5374 u100 100) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z5994 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3793,Z7004,(R u72 Z285 72)⟩,⟨Z1128,(R Z4958 u103 103),Z1128,Z1128⟩,⟨Z1828,Z5498,Z1828,Z1828⟩,⟨Z2731,Z6198,Z2731,Z2731⟩⟩,⟨⟨Z522,Z4132,Z7273,Z522⟩,⟨Z1344,(R Z5093 u102 102),Z1344,Z1344⟩,⟨Z2180,(R (R Z5605 u60 60) u124 124),Z2180,Z2180⟩,⟨(R Z2972 u60 60),Z6510,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4387 u102 102),Z7536,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1456,Z5234,Z1456,Z1456⟩,⟨(R u109 Z2320 109),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3268,Z6676,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R Z6836 u68 68),(R u65 Z71 65)⟩,⟨(R u24 Z990 24),(R (R Z4664 u60 60) u124 124),Z7778,(R u24 Z990 24)⟩,⟨Z1645,Z5407,Z1645,Z1645⟩,⟨(R u113 Z2556 113),Z6030,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3850,Z7091,(R Z352 u103 103)⟩,⟨Z1164,(R Z5004 u103 103),Z1164,Z1164⟩,⟨(R Z1950 u40 40),(R Z5524 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2778,Z6252,Z2778,Z2778⟩⟩,⟨⟨Z548,Z4203,Z7344,Z548⟩,⟨Z1369,Z5132,Z1369,Z1369⟩,⟨Z2210,Z5661,Z2210,Z2210⟩,⟨Z3017,Z6550,Z3017,Z3017⟩⟩,⟨⟨Z767,(R Z4434 u102 102),Z7588,Z767⟩,⟨(R u93 Z1484 93),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z5816 u102 102),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3333,Z6706,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R Z6855 u68 68),(R u65 Z128 65)⟩,⟨(R u24 Z1006 24),(R (R Z4723 u60 60) u124 124),Z7795,(R u24 Z1006 24)⟩,⟨Z1723,(R Z5433 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z6078,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3882,Z7144,Z471⟩,⟨(R u24 Z1208 24),Z5040,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2115 109),(R (R Z5547 u100 100) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2810,Z6364,Z2810,Z2810⟩⟩,⟨⟨Z567,Z4261,Z7381,Z567⟩,⟨Z1400,(R (R Z5168 u103 103) u120 120),Z1400,Z1400⟩,⟨Z2231,(R Z5704 u120 120),Z2231,Z2231⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6584,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4503 u60 60) u124 124),Z7620,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R (R Z5310 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2424 109),(R Z5849 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3413,(R Z6747 u68 68),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z6775 u68 68),(R u65 Z19 65)⟩,⟨Z930,(R (R (R Z4578 u60 60) u100 100) u124 124),Z7724,Z930⟩,⟨Z1552,(R (R Z5349 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u113 Z2510 113),(R Z5962 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3729,Z6925,(R u65 Z239 65)⟩,⟨(R u93 Z1077 93),(R Z4927 u100 100),Z7846,(R u93 Z1077 93)⟩,⟨Z1789,(R Z5475 u102 102),Z1789,Z1789⟩,⟨(R (R Z2677 u100 100) u120 120),Z6148,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z503,(R Z4091 u103 103),Z7222,Z503⟩,⟨Z1321,Z5073,Z1321,Z1321⟩,⟨Z2165,(R Z5573 u120 120),Z2165,Z2165⟩,⟨(R u113 Z2921 113),Z6430,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z607,Z4346,Z7516,Z607⟩,⟨(R Z1437 u60 60),Z5209,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R (R Z5757 u100 100) u102 102) u120 120),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3234,Z6654,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R Z6811 u68 68),(R u1 Z38 1)⟩,⟨Z970,(R Z4619 u102 102),Z7754,Z970⟩,⟨(R u93 Z1590 93),(R Z5380 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z6006 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z315,Z3799,Z7020,Z315⟩,⟨Z1141,Z4965,Z1141,Z1141⟩,⟨Z1838,(R (R Z5506 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2746,Z6212,Z2746,Z2746⟩⟩,⟨⟨Z531,(R Z4151 u100 100),Z7282,Z531⟩,⟨Z1349,Z5101,Z1349,Z1349⟩,⟨Z2185,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2185,Z2185⟩,⟨Z2990,Z6520,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z686 16),Z4399,Z7548,(R u16 Z686 16)⟩,⟨(R Z1463 u124 124),Z5245,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z5795 u102 102) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3289 u48 48) u60 60),Z6682,(R (R Z3289 u48 48) u60 60),(R (R Z3289 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R Z6841 u68 68),(R u1 Z90 1)⟩,⟨(R u24 Z994 24),(R (R Z4684 u60 60) u124 124),Z7782,(R u24 Z994 24)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5415 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,Z6040,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7102,(R u1 Z408 1)⟩,⟨Z1192,(R Z5014 u100 100),Z1192,Z1192⟩,⟨Z1995,(R (R Z5529 u60 60) u124 124),Z1995,Z1995⟩,⟨(R (R Z2784 u102 102) u120 120),Z6266,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z555,(R Z4219 u102 102),Z7353,Z555⟩,⟨Z1380,(R Z5139 u102 102),Z1380,Z1380⟩,⟨Z2214,(R (R (R Z5669 u60 60) u100 100) u124 124),Z2214,Z2214⟩,⟨Z3038,Z6556,Z3038,Z3038⟩⟩,⟨⟨(R Z774 u80 80),Z4447,Z7596,(R Z774 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5283 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3352,(R Z6722 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z156,Z3679,(R Z6866 u68 68),Z156⟩,⟨Z1017,(R (R Z4728 u60 60) u124 124),Z7822,Z1017⟩,⟨Z1734,(R (R Z5440 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2614 113),Z6088,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z3886,Z7158,Z478⟩,⟨(R u24 Z1216 24),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2133,(R (R Z5551 u102 102) u103 103),Z2133,Z2133⟩,⟨(R Z2835 u120 120),Z6376,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4298 u120 120),Z7387,(R u16 Z572 16)⟩,⟨Z1408,(R (R Z5180 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2237,(R (R Z5717 u102 102) u103 103),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6590,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4511,Z7629,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5316,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u112 (R u104 Z2472 104) 112),(R Z5858 u120 120),(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,⟨Z3455,(R Z6753 u68 68),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z6795 u68 68),(R u65 Z23 65)⟩,⟨Z934,(R Z4584 u100 100),Z7735,Z934⟩,⟨(R u29 Z1556 29),(R Z5359 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R Z5974 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z265,Z3738,Z6954,Z265⟩,⟨Z1095,(R (R Z4934 u60 60) u124 124),Z1095,Z1095⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5482 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2681,Z6156,Z2681,Z2681⟩⟩,⟨⟨Z507,(R (R Z4111 u60 60) u124 124),Z7243,Z507⟩,⟨Z1328,(R Z5080 u103 103),Z1328,Z1328⟩,⟨Z2172,(R (R (R Z5581 u60 60) u120 120) u124 124),Z2172,Z2172⟩,⟨(R u113 Z2939 113),Z6440,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z4359 u60 60) u124 124),Z7524,(R (R Z616 u68 68) u80 80)⟩,⟨Z1441,(R Z5218 u120 120),Z1441,Z1441⟩,⟨(R u45 Z2312 45),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3244,Z6662,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z6815 u68 68),(R u1 Z43 1)⟩,⟨Z980,(R (R (R Z4638 u60 60) u103 103) u124 124),Z7760,Z980⟩,⟨(R u93 Z1594 93),(R Z5389 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z6014 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3813,Z7058,(R Z323 u8 8)⟩,⟨(R Z1145 u88 88),(R (R Z4976 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5512 u102 102),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2751,Z6219,Z2751,Z2751⟩⟩,⟨⟨Z539,(R Z4174 u120 120),Z7307,Z539⟩,⟨Z1354,Z5108,Z1354,Z1354⟩,⟨Z2189,(R (R Z5640 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2995 u124 124),Z6534,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4408 u120 120),Z7552,(R Z718 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5258 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,(R (R Z5803 u102 102) u120 120),Z2329,Z2329⟩,⟨(R u112 Z3306 112),Z6690,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R Z6845 u68 68),(R u1 Z100 1)⟩,⟨Z998,(R (R (R Z4710 u60 60) u120 120) u124 124),Z7786,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6058,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z7131,(R u65 Z446 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5026 u60 60) u102 102) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2000 u40 40),Z5536,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2795,Z6274,Z2795,Z2795⟩⟩,⟨⟨Z559,(R Z4239 u120 120),Z7359,Z559⟩,⟨Z1384,(R Z5144 u120 120),Z1384,Z1384⟩,⟨Z2219,(R (R Z5683 u103 103) u120 120),Z2219,Z2219⟩,⟨Z3045,Z6564,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z783 16),Z4462,Z7601,(R u16 Z783 16)⟩,⟨(R u93 Z1492 93),(R Z5291 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),(R (R Z5834 u103 103) u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3359,(R Z6734 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3688,(R Z6870 u68 68),(R Z164 u8 8)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4906,Z7826,(R (R Z1036 u68 68) u88 88)⟩,⟨Z1758,(R (R Z5451 u60 60) u124 124),Z1758,Z1758⟩,⟨Z2626,Z6100,Z2626,Z2626⟩⟩,⟨⟨Z488,Z4052,Z7163,Z488⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5056,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2146,(R Z5557 u102 102),Z2146,Z2146⟩,⟨(R Z2839 u103 103),Z6386,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4314,Z7393,(R u16 Z576 16)⟩,⟨Z1412,(R (R Z5190 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2241,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2241,Z2241⟩,⟨Z3181,Z6598,Z3181,Z3181⟩⟩,⟨⟨Z905,(R Z4539 u120 120),Z7691,Z905⟩,⟨(R u29 Z1509 29),Z5325,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u112 (R Z2484 u80 80) 112),Z5862,(R u112 (R Z2484 u80 80) 112),(R u112 (R Z2484 u80 80) 112)⟩,⟨Z3464,(R Z6758 u68 68),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R Z6800 u68 68),(R u65 Z27 65)⟩,⟨Z957,(R Z4595 u102 102),Z7739,Z957⟩,⟨(R u29 Z1566 29),(R Z5365 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z5986 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3765,Z6991,(R u72 Z275 72)⟩,⟨(R u24 Z1111 24),(R Z4944 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1821,Z5492,Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z6184,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,Z4123,Z7260,Z511⟩,⟨Z1335,(R (R Z5085 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2176,(R (R Z5585 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2965,Z6496,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4366,Z7532,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1447,(R Z5227 u103 103),Z1447,Z1447⟩,⟨(R u109 Z2316 109),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,Z6670,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3586,(R Z6832 u68 68),(R u65 Z67 65)⟩,⟨Z985,(R Z4646 u103 103),Z7765,Z985⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5396 u103 103),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2552 113),(R Z6022 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3823,Z7082,(R u72 Z331 72)⟩,⟨(R u24 Z1149 24),(R (R Z4988 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1945 u40 40),(R (R Z5518 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2758,Z6228,Z2758,Z2758⟩⟩,⟨⟨Z544,Z4183,Z7323,Z544⟩,⟨Z1358,Z5113,Z1358,Z1358⟩,⟨Z2203,(R Z5649 u120 120),Z2203,Z2203⟩,⟨Z2999,Z6545,Z2999,Z2999⟩⟩,⟨⟨Z722,Z4418,Z7559,Z722⟩,⟨(R u29 Z1474 29),Z5262,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R (R Z5812 u102 102) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z6696,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z6850 u68 68),(R u1 Z104 1)⟩,⟨(R u24 Z1002 24),(R Z4716 u120 120),Z7790,(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6066,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,Z3878,Z7136,Z459⟩,⟨(R u24 Z1202 24),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R (R Z5542 u100 100) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2803,Z6292,Z2803,Z2803⟩⟩,⟨⟨Z563,Z4247,Z7369,Z563⟩,⟨Z1392,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1392,Z1392⟩,⟨Z2224,(R (R Z5695 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z6576,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R Z4476 u100 100),Z7613,(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u93 Z1496 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u112 (R u109 Z2411 109) 112),(R (R Z5840 u60 60) u124 124),(R u112 (R u109 Z2411 109) 112),(R u112 (R u109 Z2411 109) 112)⟩,⟨Z3382,(R Z6742 u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z194,Z3712,(R Z6875 u68 68),Z194⟩,⟨(R (R Z1040 u68 68) u88 88),Z4910,Z7833,(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z1762 u100 100),(R Z5460 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2649 u60 60),Z6118,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z495,Z4065,Z7177,Z495⟩,⟨(R u93 Z1281 93),(R Z5063 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z5562 u103 103) u120 120),Z2156,Z2156⟩,⟨(R u24 Z2847 24),Z6408,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z580,Z4326,Z7491,Z580⟩,⟨Z1416,Z5197,Z1416,Z1416⟩,⟨Z2251,(R Z5739 u120 120),Z2251,Z2251⟩,⟨Z3197,Z6634,Z3197,Z3197⟩⟩,⟨⟨Z920,Z4547,Z7698,Z920⟩,⟨(R u93 Z1529 93),(R Z5330 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3472,(R Z6765 u68 68),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37722 ok37722)
