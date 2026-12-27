import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s22302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646433230915) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 1130500273559961622) (lf 16308953267) (lf 16308953267)) (node (lf 6241820701) (lf 114361021169712) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 13624254603) (lf 9371729710346070769708) (lf 13624254603) (lf 13624254603)) (node (lf 8120705081) (lf 138004280246376) (lf 8120705081) (lf 8120705081)) (lf 15638257863) (lf 3162439)) (node (node (lf 101165137297544) (lf 963869282075672628) (lf 101165137297544) (lf 101165137297544)) (node (lf 1613893) (lf 9076680864566774104072) (lf 1613893) (lf 1613893)) (lf 129757943038128) (lf 3219847)) (node (node (lf 11745452171) (lf 9150548947436481200212) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 936838892378947604) (lf 1744981) (lf 1744981)) (lf 8121147509) (lf 1144021519816441908))) (node (node (node (lf 1597579) (lf 1144008871808172060) (lf 1597579) (lf 1597579)) (node (lf 134702322573477) (lf 1130512369261789222) (lf 134702322573477) (lf 134702322573477)) (node (lf 1585320401457348696) (lf 127557308317784) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 385039) (lf 9371846803936382615596) (lf 385039) (lf 385039)) (node (lf 94905178124558540946620442) (lf 1130538762238869612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1117020816129425608) (lf 3424597)) (node (node (lf 1400995) (lf 9372062981116543303732) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 936826797213990924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 112434676557187076642734132) (lf 116561319460892)) (node (node (lf 130304007577741) (lf 1144052852273938528) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 6789194542823244169252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66527500640313) (lf 117658683621440))) (node (node (node (lf 13221666949) (lf 100059853537308) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508503) (lf 1130534360165761072) (lf 65424767508503) (lf 65424767508503)) (lf 1990891) (lf 3506477)) (node (node (lf 1220629) (lf 9371756733043346669614) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 7305649318299359805448) (lf 4094074925) (lf 4094074925)) (lf 16980484325) (lf 3408225)) (node (node (lf 819750800901554310) (lf 954873077803057216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 8560027917512914272268) (lf 128107132035271) (lf 128107132035271)) (lf 9298276040563618513076) (lf 963864884029186092)) (node (node (lf 91277957943850287122169870) (lf 1130538755527983112) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108007568553853078) (lf 1062963872275464228) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056427) (lf 954873085252239432))) (node (node (node (lf 11208351879) (lf 117654187327516) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 138001863344196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906676901) (lf 3391803)) (node (node (lf 1237127) (lf 900815589428756526) (lf 1237127) (lf 1237127)) (node (lf 12819292335) (lf 7305703361494888349704) (lf 12819292335) (lf 12819292335)) (lf 140203773452463) (lf 3244399)) (node (node (lf 3288637449) (lf 139646433230912) (lf 3288637449) (lf 3288637449)) (node (lf 182526178525196) (lf 8707691942095406694412) (lf 182526178525196) (lf 182526178525196)) (lf 140204444672183) (lf 1135002774548742190)) (node (node (lf 3288719405) (lf 1130511268139532302) (lf 3288719405) (lf 3288719405)) (node (lf 1810635) (lf 882796792335859750) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054) (lf 1144030866671910996)))) (node (node (node (node (lf 286739) (lf 1135043458626453624) (lf 286739) (lf 286739)) (node (lf 31339638579221) (lf 137998776336406) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353237) (lf 9076861034940148318264) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 1946263563) (lf 9297969755648862617644) (lf 1946263563) (lf 1946263563)) (node (lf 16711622837) (lf 138005219770486) (lf 16711622837) (lf 16711622837)) (lf 16040911015) (lf 3342663)) (node (node (lf 10478164998020038606868) (lf 1144013269854847028) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 8707754990291166740488) (lf 125908377215173) (lf 125908377215173)) (lf 16443662515) (lf 3506557)) (node (node (lf 1417261) (lf 1135023662652194900) (lf 1417261) (lf 1417261)) (node (lf 64327403610181) (lf 6493992586751244533782) (lf 64327403610181) (lf 64327403610181)) (lf 8121147481) (lf 954863182198366262))) (node (node (node (lf 4630585349) (lf 963865983540641820) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025301) (lf 1130531060959739942) (lf 134702591025301) (lf 134702591025301)) (node (lf 827459) (lf 9076870070726705397868) (lf 827459) (lf 827459)) (lf 3522845)) (node (node (lf 1006739465) (lf 9150548925446248644652) (lf 1006739465) (lf 1006739465)) (node (lf 2056381) (lf 5460866824533992112136) (lf 2056381) (lf 2056381)) (lf 15906726091) (lf 3424599)) (node (node (lf 88255274414894044026257412) (lf 1135007169977516086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 6789068428839538032652) (lf 57729259987013) (lf 57729259987013)) (lf 139104664576213) (lf 13087014940)) (node (node (lf 8707709976289488486540) (lf 1130485978969063432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426915254343) (lf 8560081973902582349860) (lf 65426915254343) (lf 65426915254343)) (lf 136905641238713) (lf 6442999872))) (node (node (node (lf 2617319431) (lf 109955995140124) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957927) (lf 1130512370469748792) (lf 101717107957927) (lf 101717107957927)) (lf 1876069) (lf 3440943)) (node (node (lf 10182981059645083369476) (lf 819750796135940142) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 9002749773083725561864) (lf 8389107757) (lf 8389107757)) (lf 1135037413930598572) (lf 3162467)) (node (node (lf 8486322024707295297670) (lf 1144024264971190336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 936839991353720844) (lf 114912455598217) (lf 114912455598217)) (lf 69827109511223) (lf 1144008874291871788)) (node (node (lf 97318524477583) (lf 1130504670935449612) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426882133) (lf 9076861023945032040484) (lf 66526426882133) (lf 66526426882133)) (lf 1139548161054703836) (lf 1135017070347386952))) (node (node (node (lf 13356032135) (lf 136347495694364) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 1130537660042870852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 3375425)) (node (node (lf 14429642887) (lf 9150548926545760272430) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 9002803816279254106120) (lf 17114325167) (lf 17114325167)) (lf 16040960177) (lf 3195253)) (node (node (lf 7046733833) (lf 954873078608461896) (lf 7046733833) (lf 7046733833)) (node (lf 183625824583750) (lf 114358605250572) (lf 183625824583750) (lf 183625824583750)) (lf 140204310421719) (lf 98966985769012)) (node (node (lf 4362477613) (lf 1130485979774369812) (lf 4362477613) (lf 4362477613)) (node (lf 2056415) (lf 7231952435987167510576) (lf 2056415) (lf 2056415)) (lf 8523817057) (lf 1117010368419266646)))) (node (node (node (node (lf 1138821) (lf 1144052852273938499) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 1130537656955863062) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523620447) (lf 114362363347012) (lf 8523620447) (lf 8523620447)) (lf 3490065)) (node (node (lf 3020136461) (lf 900814488306450476) (lf 3020136461) (lf 3020136461)) (node (lf 499755) (lf 138005084799064) (lf 499755) (lf 499755)) (lf 1908841) (lf 3490125)) (node (node (lf 1564823) (lf 9371900851529957670964) (lf 1564823) (lf 1564823)) (node (lf 8412670170696942895236) (lf 114358336815112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007157) (lf 3473791)) (node (node (lf 90673421238059478307651596) (lf 1117010363385905238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 936845489583030294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528440164409) (lf 1135007172595253302))) (node (node (node (lf 9463472261) (lf 1144009971319816220) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759972) (lf 1130538757541249062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1892581) (lf 3309863)) (node (node (lf 149534520999944) (lf 1144008871808598060) (lf 149534520999944) (lf 149534520999944)) (node (lf 1466539) (lf 6493893499862860808200) (lf 1466539) (lf 1466539)) (lf 1941613) (lf 3342681)) (node (node (lf 1026919682631049378) (lf 9150548930943806783542) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 6493929530858903093260) (lf 57729259986953) (lf 57729259986953)) (lf 139104933028021) (lf 139646432993308)) (node (node (lf 61026184060971) (lf 1130511267736879112) (lf 61026184060971) (lf 61026184060971)) (node (lf 103367511432038939215151174) (lf 8560118002699601379364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521933496) (lf 136352529055808))) (node (node (node (lf 2617434119) (lf 136347495432220) (lf 2617434119) (lf 2617434119)) (node (lf 101717107859607) (lf 1130531062167699512) (lf 101717107859607) (lf 101717107859607)) (lf 7852630117) (lf 3424565)) (node (node (lf 12147925125) (lf 900815587818078254) (lf 12147925125) (lf 12147925125)) (node (lf 16980091053) (lf 7305658325498614562824) (lf 16980091053) (lf 16980091053)) (lf 8523735087) (lf 3211625)) (node (node (lf 7046750245) (lf 1135023662652096576) (lf 7046750245) (lf 7046750245)) (node (lf 936859236700815496) (lf 7305703363693911605260) (lf 936859236700815496) (lf 936859236700815496)) (lf 113039213253971786519461942) (lf 95668450885678)) (node (node (lf 7010555477762724118670) (lf 76974069055500) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769429) (lf 792724799788285990) (lf 66526963769429) (lf 66526963769429)) (lf 9335178535360133824700) (lf 963886881576763476))) (node (node (node (lf 73733) (lf 1144050653250650140) (lf 73733) (lf 73733)) (node (lf 3825655861) (lf 138001997561926) (lf 3825655861) (lf 3825655861)) (lf 7047274535) (lf 3506497)) (node (node (lf 10134659209) (lf 1135002771931267118) (lf 10134659209) (lf 10134659209)) (node (lf 11806208975238779568176) (lf 8560117987306438590472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906709713) (lf 3211639)) (node (node (lf 7046897673) (lf 963880277863219272) (lf 7046897673) (lf 7046897673)) (node (lf 1504262754990080014) (lf 936838891976294414) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 140204310192311) (lf 954862082686738484)) (node (node (lf 11879702701) (lf 1130511268542185492) (lf 11879702701) (lf 11879702701)) (node (lf 1126021967398977738) (lf 8560118009296671146032) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 8389599297) (lf 1144031966183538774)))) (node (node (node (node (lf 1204359) (lf 94562295316508) (lf 1204359) (lf 1204359)) (node (lf 93091568025196665124454420) (lf 1130500274633703462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 17114587351) (lf 114362497564742) (lf 17114587351) (lf 17114587351)) (lf 3162391)) (node (node (lf 11543879818) (lf 1116987273641459756) (lf 11543879818) (lf 11543879818)) (node (lf 1007679) (lf 1130537662458789992) (lf 1007679) (lf 1007679)) (lf 15638257865) (lf 3457359)) (node (node (lf 319523) (lf 1116991671688233012) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1071931485487562760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727329169461) (lf 4496818204)) (node (node (lf 103915728511141) (lf 9372062999808240975958) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364932) (lf 6789149506826970382372) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528306077785) (lf 109964249595968))) (node (node (node (lf 10000375941) (lf 98962489376796) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424645268) (lf 138002669371440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1925351) (lf 3375405)) (node (node (lf 1204243) (lf 7822230230848925761582) (lf 1204243) (lf 1204243)) (node (lf 4362575925) (lf 6125057697579801018376) (lf 4362575925) (lf 4362575925)) (lf 13429788191944845590572) (lf 3473755)) (node (node (lf 3691372583) (lf 1144014369366736950) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745161) (lf 6789140486433576091660) (lf 57730333745161) (lf 57730333745161)) (lf 139104664461525) (lf 94562496806956)) (node (node (lf 61026049777679) (lf 1130531058946473992) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951430) (lf 936857585150640164) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040507) (lf 139648916504640))) (node (node (node (lf 10134560903) (lf 1144024264971190300) (lf 10134560903) (lf 10134560903)) (node (lf 135801968418983) (lf 1130538758749208632) (lf 135801968418983) (lf 135801968418983)) (lf 16443580645) (lf 3359031)) (node (node (lf 1237015) (lf 1116988373153087534) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 9002758780282980319240) (lf 8523358271) (lf 8523358271)) (lf 17114718439) (lf 3244397)) (node (node (lf 3825524745) (lf 1135024762163740736) (lf 3825524745) (lf 3825524745)) (node (lf 15772246155) (lf 9002803818478277361676) (lf 15772246155) (lf 15772246155)) (lf 136905775538391) (lf 95668451147822)) (node (node (lf 8781505959783715618958) (lf 1130537656284774412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 778323) (lf 9076590809066900946982) (lf 778323) (lf 778323)) (lf 1148555360443678942) (lf 1117009268907638868))) (node (node (node (lf 109960357789828) (lf 783720897457799212) (lf 109960357789828) (lf 109960357789828)) (node (lf 8120639543) (lf 1130534361642156102) (lf 8120639543) (lf 8120639543)) (lf 7986798631) (lf 3195205)) (node (node (lf 1220745) (lf 9372080992216517935150) (lf 1220745) (lf 1220745)) (node (lf 1614019) (lf 8560172030501967134728) (lf 1614019) (lf 1614019)) (lf 130857723298000) (lf 3309943)) (node (node (lf 90068884478223274941366282) (lf 1144024264971386952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7718232147) (lf 936845489046159374) (lf 7718232147) (lf 7718232147)) (lf 9150697582724241866934) (lf 107214464090164)) (node (node (lf 12282405043) (lf 1130531059751780372) (lf 12282405043) (lf 12282405043)) (node (lf 8389402717) (lf 7305793455477668479024) (lf 8389402717) (lf 8389402717)) (lf 3187075) (lf 138549404860512))))) (node (node (node (node (node (lf 90117) (lf 139651063988320) (lf 90117) (lf 90117)) (node (lf 8929043885775664726162) (lf 1130504671606538262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1024093) (lf 9076861030542101807152) (lf 1024093) (lf 1024093)) (lf 3350935)) (node (node (lf 11476787339) (lf 810742495222071340) (lf 11476787339) (lf 11476787339)) (node (lf 12416639157) (lf 138004548681836) (lf 12416639157) (lf 12416639157)) (lf 15638257831) (lf 3211591)) (node (node (lf 237595) (lf 98962489475124) (lf 237595) (lf 237595)) (node (lf 5704851525) (lf 936857583271591944) (lf 5704851525) (lf 5704851525)) (lf 1990771) (lf 3416479)) (node (node (lf 15772016811) (lf 9298122900026426048596) (lf 15772016811) (lf 15772016811)) (node (lf 48933972369477) (lf 6494001592850987663380) (lf 48933972369477) (lf 48933972369477)) (lf 66528440393833) (lf 100066497396790))) (node (node (node (lf 1597587) (lf 810743593928343580) (lf 1597587) (lf 1597587)) (node (lf 103916265447589) (lf 138002669289510) (lf 103916265447589) (lf 103916265447589)) (node (lf 843877) (lf 1108015264664830060) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 11745222795) (lf 954857685445673004) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 1130537662861443182) (lf 1564861) (lf 1564861)) (lf 7449976939) (lf 3539285)) (node (node (lf 1466531) (lf 9372080995515052818484) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 639588118806249484) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104933028083) (lf 117653516083228)) (node (node (lf 130303739076749) (lf 9372081032898448162936) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653250196) (lf 7305703376888051138596) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905775554793) (lf 117653516083264))) (node (node (node (lf 13221798021) (lf 100062001020956) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 1130537658700693552) (lf 65424633159703) (lf 65424633159703)) (lf 1925315) (lf 3522861)) (node (node (lf 46732801187861) (lf 819750793988456494) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 936838891573641224) (lf 4094074909) (lf 4094074909)) (lf 15906676909) (lf 3473761)) (node (node (lf 1035927981531652258) (lf 109957605818432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614601) (lf 9002749775282748817420) (lf 114912455614601) (lf 114912455614601)) (lf 9150688575524852891828) (lf 94568939520044)) (node (node (lf 91277957943850287122137102) (lf 1130481581190922252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 1071971071530221604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701) (lf 963880277192015939))) (node (node (node (lf 13355835527) (lf 1117010363385823260) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 1130531062973005892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443547845) (lf 3473723)) (node (node (lf 1499287) (lf 9371846805035894243374) (lf 1499287) (lf 1499287)) (node (lf 1564855) (lf 936845488643506184) (lf 1564855) (lf 1564855)) (lf 1144045712696983726) (lf 3285391)) (node (node (lf 7046832165) (lf 1135043453861691456) (lf 7046832165) (lf 7046832165)) (node (lf 182526178721804) (lf 8781478918390379118604) (lf 182526178721804) (lf 182526178721804)) (lf 136905775440087) (lf 1135002771931029550)) (node (node (lf 4362477615) (lf 138002669092878) (lf 4362477615) (lf 4362477615)) (node (lf 2056413) (lf 891803991590617126) (lf 2056413) (lf 2056413)) (lf 8523849849) (lf 117654187327555)))) (node (node (node (node (lf 548883) (lf 1144050653250650179) (lf 548883) (lf 548883)) (node (lf 29140480991253) (lf 1130531059885998102) (lf 29140480991253) (lf 29140480991253)) (node (lf 16913244372) (lf 936857587298123844) (lf 16913244372) (lf 16913244372)) (lf 3375377)) (node (node (lf 3020136461) (lf 9371756731943835041836) (lf 3020136461) (lf 3020136461)) (node (lf 136351858475188) (lf 138004279394392) (lf 136351858475188) (lf 136351858475188)) (lf 16577781959) (lf 3375437)) (node (node (lf 10478164998020038606860) (lf 7822320306140008218676) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1026937276696404162) (lf 8781541966586139164680) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16577880275) (lf 3539325)) (node (node (lf 59926672416805) (lf 1144030862041153620) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 936838892513165334) (lf 48933972254741) (lf 48933972254741)) (lf 8121147449) (lf 100066497658934))) (node (node (node (lf 1409392645) (lf 95663954444316) (lf 1409392645) (lf 1409392645)) (node (lf 134702859460757) (lf 1130533259983028262) (lf 134702859460757) (lf 134702859460757)) (node (lf 942183) (lf 9076897092324469669996) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 3288457229) (lf 9371909854331165917228) (lf 3288457229) (lf 3288457229)) (node (lf 1564851) (lf 6124949611188743929864) (lf 1564851) (lf 1564851)) (lf 16040943819) (lf 3178841)) (node (node (lf 99517413499013) (lf 1144014369366474806) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 936830095748923404) (lf 40136939708425) (lf 40136939708425)) (lf 139104664576181) (lf 136347495456796)) (node (node (lf 8707709974640019669132) (lf 1130494775062216712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 9002803831672416895012) (lf 48934106488855) (lf 48934106488855)) (lf 136905708437736) (lf 13087014976))) (node (node (node (lf 4764803079) (lf 116553870213148) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957911) (lf 138002669436984) (lf 101717107957911) (lf 101717107957911)) (lf 7315726437) (lf 3457327)) (node (node (lf 10182981059645553156100) (lf 9150404811357684154414) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107741) (lf 6494001586253917896712) (lf 8389107741) (lf 8389107741)) (lf 1957999) (lf 3195235)) (node (node (lf 3288653861) (lf 963886874261880896) (lf 3288653861) (lf 3288653861)) (node (lf 128106595131529) (lf 8560036924712169029644) (lf 128106595131529) (lf 128106595131529)) (lf 66528440148023) (lf 1144008871808360492)) (node (node (lf 131403519221927) (lf 1130512367516958732) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287348809) (lf 6789194543922755797030) (lf 53332287348809) (lf 53332287348809)) (lf 1139548161054703804) (lf 1144024264971190339))) (node (node (node (lf 7305658333200028598407) (lf 138546787385372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 1130538759554515012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449944167) (lf 3408193)) (node (node (lf 14429905047) (lf 9298122879135705120814) (lf 14429905047) (lf 14429905047)) (node (lf 2089151) (lf 7231952413996934955016) (lf 2089151) (lf 2089151)) (lf 16040927441) (lf 3277173)) (node (node (lf 3825606665) (lf 9150539933640156676168) (lf 3825606665) (lf 3825606665)) (node (lf 183624750645262) (lf 1044949472155336716) (lf 183624750645262) (lf 183624750645262)) (lf 140204310421687) (lf 98960543318068)) (node (node (lf 401453) (lf 1130494775867523092) (lf 401453) (lf 401453)) (node (lf 1728715) (lf 7305739412282139934768) (lf 1728715) (lf 1728715)) (lf 8523817025) (lf 1135024762163740739)))) (node (node (node (node (lf 1335429) (lf 1144052856904466556) (lf 1335429) (lf 1335429)) (node (lf 93089501971846011145191444) (lf 1130538756467507222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778327) (lf 1044949475913433156) (lf 778327) (lf 778327)) (lf 3522833)) (node (node (lf 94567463469188) (lf 954857684640202796) (lf 94567463469188) (lf 94567463469188)) (node (lf 1007677) (lf 138005219033176) (lf 1007677) (lf 1007677)) (lf 8121032777) (lf 3539277)) (node (node (lf 1564815) (lf 963869282746941492) (lf 1564815) (lf 1564815)) (node (lf 1026937276495052932) (lf 1044949471886901256) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 68727597867123) (lf 3211649)) (node (node (lf 90673421238059478307602444) (lf 1135024762163822678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762089264516544363790356) (lf 9076590800270807924758) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121131113) (lf 1135007169977540662))) (node (node (node (lf 10000343173) (lf 98960341893148) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759956) (lf 1130504673351368752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925349) (lf 3326247)) (node (node (lf 149536802717708) (lf 9372062976718496792620) (lf 149536802717708) (lf 149536802717708)) (node (lf 2056371) (lf 936826796945555464) (lf 2056371) (lf 2056371)) (lf 7315742765) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 9298122883533751631926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 936831195260567564) (lf 57730333745221) (lf 57730333745221)) (lf 136905641205973) (lf 139651063988252)) (node (node (lf 61026184060967) (lf 1130512367248523272) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151126) (lf 7305793448880598712356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905708339384) (lf 138549404860480))) (node (node (node (lf 4764917767) (lf 138546787123228) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669479) (lf 1130533261190987832) (lf 135802102669479) (lf 135802102669479)) (lf 7315693637) (lf 3473717)) (node (node (lf 14295408773) (lf 954858784151830574) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 936839991085285384) (lf 1564735) (lf 1564735)) (lf 13503584176538450182190) (lf 3309929)) (node (node (lf 3825606695) (lf 1144030862041055296) (lf 3825606695) (lf 3825606695)) (node (lf 1044945627757707400) (lf 936845488911941644) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 113038991888536552793096246) (lf 107214061174830)) (node (node (lf 8781505959783715651750) (lf 137998105247756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 8560081975002093977638) (lf 66526963769417) (lf 66526963769417)) (lf 2089087) (lf 116554675683395))) (node (node (node (lf 598025) (lf 1144052852273938460) (lf 598025) (lf 598025)) (node (lf 66524279136309) (lf 1044943973456347206) (lf 66524279136309) (lf 66524279136309)) (lf 7986864231) (lf 3522881)) (node (node (lf 1237129) (lf 1144009971320225838) (lf 1237129) (lf 1237129)) (node (lf 565315) (lf 7305793433487435923464) (lf 565315) (lf 565315)) (lf 15906709681) (lf 3228023)) (node (node (lf 10920940892388130586632) (lf 9371909869724328706120) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1712328) (lf 6494001589552452780046) (lf 1712328) (lf 1712328)) (lf 9372063017957968363734) (lf 963869282075697204)) (node (node (lf 11879694508) (lf 1130512368053829652) (lf 11879694508) (lf 11879694508)) (node (lf 1810525) (lf 8707691961886615994416) (lf 1810525) (lf 1810525)) (lf 8389402689) (lf 136350381572192)))) (node (node (node (node (lf 1335431) (lf 963864884028997660) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593222676) (lf 1130504672680280102) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827031) (lf 1044949476047650886) (lf 1827031) (lf 1827031)) (lf 3277079)) (node (node (lf 11543879812) (lf 1135001672419377196) (lf 11543879812) (lf 11543879812)) (node (lf 417835) (lf 1130538761970434152) (lf 417835) (lf 417835)) (lf 16712016101) (lf 3490127)) (node (node (lf 352291) (lf 1135006070466150452) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 1098953083654438920) (lf 118210990497927) (lf 118210990497927)) (lf 112434676557187077582389332) (lf 13086752796)) (node (node (lf 97318390243469) (lf 9372081014206750490710) (lf 97318390243469) (lf 97318390243469)) (node (lf 990909030104334484) (lf 936839992964333604) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528305946681) (lf 116553870213155))) (node (node (node (lf 11074117765) (lf 1116991671687872540) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 138000521166896) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3391789)) (node (node (lf 1543675923) (lf 810743596881182766) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 6493992579054663139336) (lf 4362575917) (lf 4362575917)) (lf 16980484331) (lf 3539291)) (node (node (lf 56628540203047) (lf 9298276005921082507318) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 7231862344203410636812) (lf 114912455614661) (lf 114912455614661)) (lf 139104664461493) (lf 107213926957100)) (node (node (lf 91276186993368266130636814) (lf 1130533257969762312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 999917328870719638) (lf 891802892078989348) (lf 999917328870719638) (lf 999917328870719638)) (lf 2072827) (lf 139646432993344))) (node (node (node (lf 11208302727) (lf 116554675683356) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418967) (lf 891820486613844036) (lf 135801968418967) (lf 135801968418967)) (lf 15638241477) (lf 3424567)) (node (node (lf 10256777044238822162438) (lf 1135002771931004974) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309039) (lf 9076545756577952743432) (lf 4228309039) (lf 4228309039)) (lf 16040911023) (lf 3309933)) (node (node (lf 7046897703) (lf 1144031961552699456) (lf 7046897703) (lf 7046897703)) (node (lf 128656485138570) (lf 9076590794773249785868) (lf 128656485138570) (lf 128656485138570)) (lf 136905775538359) (lf 95663954616366)) (node (node (lf 8781505959233624260750) (lf 1130485979371716622) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844770111514) (lf 8560118003799113007142) (lf 12765696389844770111514) (lf 12765696389844770111514)) (lf 1148555360443678910) (lf 1135023662652096579))) (node (node (node (lf 1138699) (lf 7895990184446622285868) (lf 1138699) (lf 1138699)) (node (lf 4362543157) (lf 1130537660177088582) (lf 4362543157) (lf 4362543157)) (lf 6912794663) (lf 3227973)) (node (node (lf 1515669) (lf 819754094670823476) (lf 1515669) (lf 1515669)) (node (lf 1630403) (lf 8707745983091911983112) (lf 1630403) (lf 1630403)) (lf 130857723297968) (lf 3342711)) (node (node (lf 11745468587) (lf 9298276015816687157320) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 8560081961807954444302) (lf 14430150867) (lf 14430150867)) (lf 9372063017957162926262) (lf 1135006073083625524)) (node (node (lf 12148170899) (lf 1130533258775068692) (lf 12148170899) (lf 12148170899)) (node (lf 6510321693) (lf 882802289893998640) (lf 6510321693) (lf 6510321693)) (lf 3195139) (lf 138546787385411))))) (node (node (node (node (node (lf 155653) (lf 1135043456478969976) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 1130511268676403222) (lf 1482805) (lf 1482805)) (node (lf 761885) (lf 936856486981173304) (lf 761885) (lf 761885)) (lf 3482023)) (node (node (lf 13624270987) (lf 7822230229749414133804) (lf 13624270987) (lf 13624270987)) (node (lf 136901614297269) (lf 138004682899566) (lf 136901614297269) (lf 136901614297269)) (lf 16577847527) (lf 3260743)) (node (node (lf 10478020865789331144716) (lf 1116991671687970868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6778691653) (lf 891787498916200456) (lf 6778691653) (lf 6778691653)) (lf 7986913395) (lf 3441021)) (node (node (lf 15771984011) (lf 9371909876321398472788) (lf 15771984011) (lf 15771984011)) (node (lf 48933972369429) (lf 6789194534027151147028) (lf 48933972369429) (lf 48933972369429)) (lf 66528440393817) (lf 100060054945846))) (node (node (node (lf 7158066364012550996100) (lf 819750793317302300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 91265370996763) (lf 101716973625493) (lf 101716973625493)) (node (lf 876645) (lf 1108015258624950360) (lf 876645) (lf 876645)) (lf 3473693)) (node (node (lf 11745222791) (lf 9371900847131911159852) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 1130538762373087342) (lf 1548467) (lf 1548467)) (lf 7315742763) (lf 3359063)) (node (node (lf 1351717) (lf 100062001102902) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (lf 136905641320661) (lf 10939531292)) (node (node (lf 8707709976289488486564) (lf 1130480481410842632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 936845490522554404) (lf 1761367) (lf 1761367)) (lf 136905775554745) (lf 117660831105088))) (node (node (node (lf 1105927) (lf 1135007169977434140) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855654) (lf 1130538758212337712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990851) (lf 3359023)) (node (node (lf 10182836931262867980292) (lf 7822239238048180518958) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389107765) (lf 738665111585325064) (lf 8389107765) (lf 8389107765)) (lf 16980484269) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 1117002666804314176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 6494001588452941152268) (lf 128106595147913) (lf 128106595147913)) (lf 9298262528114529304756) (lf 94564442988588)) (node (node (lf 97318524510375) (lf 1130484879725854732) (lf 97318524510375) (lf 97318524510375)) (node (lf 53332287348821) (lf 1098992669294493732) (lf 53332287348821) (lf 53332287348821)) (lf 8389566573) (lf 963880284506996808))) (node (node (node (lf 11208417415) (lf 1135024762163740700) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 1130533261996294212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16443547813) (lf 3506491)) (node (node (lf 1761431) (lf 9371900848231422787630) (lf 1761431) (lf 1761431)) (node (lf 17114325175) (lf 792708307113869320) (lf 17114325175) (lf 17114325175)) (lf 16040960233) (lf 3309935)) (node (node (lf 3825508361) (lf 1144050653250650176) (lf 3825508361) (lf 3825508361)) (node (lf 1495254456089477132) (lf 936856484028383244) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 136905775440055) (lf 1144009971319988270)) (node (node (lf 401455) (lf 137998239465486) (lf 401455) (lf 401455)) (node (lf 1827027) (lf 1044949473900167206) (lf 1827027) (lf 1827027)) (lf 8523849825) (lf 117660831187030)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050657881211000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638464533) (lf 1130533258909286422) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338135) (lf 891820484265033796) (lf 6510338135) (lf 6510338135)) (lf 3408145)) (node (node (lf 237581) (lf 819749694476828716) (lf 237581) (lf 237581)) (node (lf 516157) (lf 138004547862616) (lf 516157) (lf 516157)) (lf 16577781927) (lf 3391821)) (node (node (lf 85837127663780156267462668) (lf 900818887963639860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 954873085387358340) (lf 9002902895471056437256) (lf 954873085387358340) (lf 954873085387358340)) (lf 16577880243) (lf 3359103)) (node (node (lf 90671650296583557193433100) (lf 9372062998708729348180) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 64327403610133) (lf 6494001593950499291158) (lf 64327403610133) (lf 64327403610133)) (lf 66528440295513) (lf 100062001127478))) (node (node (node (lf 4630683653) (lf 1116988373152940060) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 1130534359494672422) (lf 134702322458773) (lf 134702322458773)) (lf 942187) (lf 3162407)) (node (node (lf 3288457225) (lf 1116987273641721900) (lf 3288457225) (lf 3288457225)) (node (lf 1564843) (lf 6493884492663606050824) (lf 1564843) (lf 1564843)) (lf 16040943787) (lf 3211609)) (node (node (lf 125906229502117) (lf 900819987475267638) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 666609716570521612) (lf 57730333745223) (lf 57730333745223)) (lf 139104933028069) (lf 138546787147804)) (node (node (lf 8707709976289488437388) (lf 1130500272620437512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65426915254295) (lf 9076590807967389319204) (lf 65426915254295) (lf 65426915254295)) (lf 1121531563521933496) (lf 136350381572160))) (node (node (node (lf 1543626759) (lf 117653516058652) (lf 1543626759) (lf 1543626759)) (node (lf 105015777091751) (lf 101160975794203) (lf 105015777091751) (lf 105015777091751)) (lf 7852597349) (lf 3522863)) (node (node (lf 12147925139) (lf 9297978763947629002798) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 6789149491433807593480) (lf 12685058221) (lf 12685058221)) (lf 7449960495) (lf 3309923)) (node (node (lf 3825524773) (lf 116554675683392) (lf 3825524773) (lf 3825524773)) (node (lf 128107132035209) (lf 6789194529629104635916) (lf 128107132035209) (lf 128107132035209)) (lf 69826975031351) (lf 1144021519279570988)) (node (node (lf 131403519221903) (lf 138002669076492) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769431) (lf 7231916401692590342182) (lf 66526963769431) (lf 66526963769431)) (lf 1139548161054572732) (lf 1144024269602144328))) (node (node (node (lf 1122313) (lf 139646433230876) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 114362497851462) (lf 1515577) (lf 1515577)) (lf 7986815079) (lf 3440961)) (node (node (lf 14429905047) (lf 9371909855430677545006) (lf 14429905047) (lf 14429905047)) (node (lf 4362592305) (lf 7305739390291907379208) (lf 4362592305) (lf 4362592305)) (lf 16040927409) (lf 3309941)) (node (node (lf 7046897713) (lf 9298113886230101524552) (lf 7046897713) (lf 7046897713)) (node (lf 183625824583694) (lf 9076861010750892507148) (lf 183625824583694) (lf 183625824583694)) (lf 140204310323415) (lf 107214463828020)) (node (node (lf 4362477613) (lf 1130500273425743892) (lf 4362477613) (lf 4362477613)) (node (lf 2056403) (lf 936849889374437424) (lf 2056403) (lf 2056403)) (lf 8523620417) (lf 1135024766928781398)))) (node (node (node (node (lf 1597573) (lf 783720896249823260) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337380) (lf 891802894427799588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8523604055) (lf 1044942872669519940) (lf 8523604055) (lf 8523604055)) (lf 3195157)) (node (node (lf 9463480452) (lf 963864884029161516) (lf 9463480452) (lf 9463480452)) (node (lf 516147) (lf 1130533264412213352) (lf 516147) (lf 516147)) (lf 13282196222757368004680) (lf 3359055)) (node (node (lf 122058542596238) (lf 9150548929844295155764) (lf 122058542596238) (lf 122058542596238)) (node (lf 1630279) (lf 1044909887320686600) (lf 1630279) (lf 1630279)) (lf 68727597867061) (lf 94568939094044)) (node (node (lf 97318390292645) (lf 1144031961552781398) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 9076861016248450646038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131097) (lf 1144014369366499382))) (node (node (node (lf 11074084997) (lf 954862082686615580) (lf 11074084997) (lf 11074084997)) (node (lf 9002839869819446395028) (lf 1130511270421233712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990885) (lf 3424553)) (node (node (lf 149536802717704) (lf 9372080991117006307372) (lf 149536802717704) (lf 149536802717704)) (node (lf 2056363) (lf 6493920521460625080328) (lf 2056363) (lf 2056363)) (lf 7315693613) (lf 3391835)) (node (node (lf 1026919682161262724) (lf 1116992771199860790) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166948361) (lf 6125057699778824273932) (lf 48933166948361) (lf 48933166948361)) (lf 136905641205941) (lf 810742495423397932)) (node (node (lf 61026184060943) (lf 138002669043720) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038389123694614) (lf 936856485638996004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905574121656) (lf 138546787147840))) (node (node (node (lf 4765048839) (lf 139646432968732) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669463) (lf 1130534360702631992) (lf 135802102669463) (lf 135802102669463)) (lf 7852564549) (lf 3506485)) (node (node (lf 14295670933) (lf 963865983540789294) (lf 14295670933) (lf 14295670933)) (node (lf 4362592311) (lf 747672310840082440) (lf 4362592311) (lf 4362592311)) (lf 17114718443) (lf 3178861)) (node (node (lf 3288653833) (lf 117654187327552) (lf 3288653833) (lf 3288653833)) (node (lf 1044949476249747592) (lf 792710506137124876) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 113039213253971785714155574) (lf 954858784151855150)) (node (node (lf 8781442908838841073806) (lf 1044912087619141644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900403601495457864) (lf 8707655927592038826022) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 8523800687) (lf 116561319559252))) (node (node (node (lf 13490004103) (lf 6641611587432091074604) (lf 13490004103) (lf 13490004103)) (node (lf 4362543159) (lf 1130531063107223622) (lf 4362543159) (lf 4362543159)) (lf 7449927719) (lf 3547567)) (node (node (lf 1515671) (lf 9298276001523035996206) (lf 1515671) (lf 1515671)) (node (lf 581699) (lf 936856483759947784) (lf 581699) (lf 581699)) (lf 15906513073) (lf 3252619)) (node (node (lf 1400875) (lf 1117002666804510792) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 6789149494732342476814) (lf 1728595) (lf 1728595)) (lf 9372063017957968363702) (lf 98966986031156)) (node (node (lf 1466419) (lf 138002669142036) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 9002839867066505691184) (lf 6510321749) (lf 6510321749)) (lf 8120967233) (lf 136347495694403)))) (node (node (node (node (lf 1597575) (lf 94564442800156) (lf 1597575) (lf 1597575)) (node (lf 101716973740197) (lf 1130511269750145062) (lf 101716973740197) (lf 101716973740197)) (node (lf 2089183) (lf 1044943972181147718) (lf 2089183) (lf 2089183)) (lf 3326231)) (node (node (lf 1171471) (lf 1144008871808335916) (lf 1171471) (lf 1171471)) (node (lf 1007667) (lf 1130534364192292972) (lf 1007667) (lf 1007667)) (lf 15638241481) (lf 3539279)) (node (node (lf 1351843) (lf 1144013269855109172) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 1107960283043397640) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 112434676557187077582258228) (lf 109964249595932)) (node (node (lf 130304007577765) (lf 1135043453861691488) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269653364884) (lf 8560036937906308562980) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121032793) (lf 116553870237760))) (node (node (node (lf 13221601413) (lf 1135006070465789980) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 1130531061630828592) (lf 31339772698647) (lf 31339772698647)) (lf 1892547) (lf 3440941)) (node (node (lf 12013723795) (lf 9150395804158429397038) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 6789140484234552836104) (lf 4362575901) (lf 4362575901)) (lf 15906726061) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 9372062982216054931510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 936838891842076684) (lf 128106595147973) (lf 128106595147973)) (lf 139104664330421) (lf 900827139401121836)) (node (node (lf 91277957943850287122169894) (lf 1130534357481406472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951382) (lf 114360215863332) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089211) (lf 139651063988288))) (node (node (node (lf 13355786375) (lf 1117009263874179100) (lf 13355786375) (lf 13355786375)) (node (lf 135802505322663) (lf 1130512371275055172) (lf 135802505322663) (lf 135802505322663)) (lf 15638241445) (lf 3473719)) (node (node (lf 1252047979033059334) (lf 1144009971319963694) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 8523341879) (lf 6789194527430081380360) (lf 8523341879) (lf 8523341879)) (lf 17114718383) (lf 3342701)) (node (node (lf 7046750217) (lf 136347495694400) (lf 7046750217) (lf 7046750217)) (node (lf 7315431437) (lf 936849886958518284) (lf 7315431437) (lf 7315431437)) (lf 140204444672231) (lf 107214061436974)) (node (node (lf 1450033) (lf 1130494775464869902) (lf 1450033) (lf 1450033)) (node (lf 1827037) (lf 9002839861568947552294) (lf 1827037) (lf 1827037)) (lf 1148555360443547838) (lf 1135023667417153620))) (node (node (node (lf 1006739467) (lf 783720899605282860) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023605) (lf 1130538759688732742) (lf 66524816023605) (lf 66524816023605)) (lf 16040927463) (lf 3260741)) (node (node (lf 12416360585) (lf 9297978767246163886132) (lf 12416360585) (lf 12416360585)) (node (lf 1663171) (lf 8781532959386884407304) (lf 1663171) (lf 1663171)) (lf 1071986469257216176) (lf 3449251)) (node (node (lf 11611234443) (lf 9372062992111659581512) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 9076861011850404134926) (lf 16309199059) (lf 16309199059)) (lf 9372058511608756486326) (lf 1135006070465912884)) (node (node (lf 16308936883) (lf 1130537656821645332) (lf 16308936883) (lf 16308936883)) (node (lf 761941) (lf 936857585955946544) (lf 761941) (lf 761941)) (lf 3260675) (lf 138551552344160))))) (node (node (node (node (node (lf 155655) (lf 1135043453861691459) (lf 155655) (lf 155655)) (node (lf 31339638579237) (lf 138002669158422) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369885) (lf 1062963873617641528) (lf 8389369885) (lf 8389369885)) (lf 3514795)) (node (node (lf 1155085) (lf 810742497369554988) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 138005085552756) (lf 16711622839) (lf 16711622839)) (lf 16040911047) (lf 3293511)) (node (node (lf 10478164980977407000588) (lf 1135006070465888308) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 8560181037701221892104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577896691) (lf 3473789)) (node (node (lf 8633859947400709554314) (lf 1117009263874277460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 9076861015148939018260) (lf 46734814781461) (lf 46734814781461)) (lf 8121147497) (lf 107214598045750))) (node (node (node (lf 1409359877) (lf 95661806960668) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025317) (lf 137999850078246) (lf 134702591025317) (lf 134702591025317)) (node (lf 942181) (lf 9076861061328427384936) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 95667109314694) (lf 963864884700430380) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 1130538762775740532) (lf 1548459) (lf 1548459)) (lf 16040960235) (lf 3408215)) (node (node (lf 3557138469) (lf 1116992771199598646) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 6493920523659648335884) (lf 48933166964805) (lf 48933166964805)) (lf 136905641320629) (lf 6442999836)) (node (node (lf 8707655931444491223180) (lf 1130484879457419272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106587207) (lf 792723700276658212) (lf 48934106587207) (lf 48934106587207)) (lf 136905775456441) (lf 10939531328))) (node (node (node (lf 1543577607) (lf 1144014369366392860) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855638) (lf 1130511270958104632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8929278100447367282850) (lf 3408175)) (node (node (lf 10182981059645553156114) (lf 7896026214343152943150) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094009373) (lf 8560027915313891016712) (lf 4094009373) (lf 4094009373)) (lf 139104127590573) (lf 3539297)) (node (node (lf 1035927981061849222) (lf 1135017065582231616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 6789149493632830849036) (lf 128107132035269) (lf 128107132035269)) (lf 2023543) (lf 107213927219244)) (node (node (lf 105015240155303) (lf 1130494775330652172) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106603593) (lf 1107999868549251108) (lf 48934106603593) (lf 48934106603593)) (lf 114852565098911132447113276) (lf 109964249792584))) (node (node (node (lf 13355901063) (lf 1144031961552699420) (lf 13355901063) (lf 13355901063)) (node (lf 9076626847213796245654) (lf 1130534361507938372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369543845) (lf 3350935)) (node (node (lf 12282159239) (lf 963865984212058158) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 8560081958509419560968) (lf 1564847) (lf 1564847)) (lf 16040960209) (lf 3482023)) (node (node (lf 7046897701) (lf 1144052852273938496) (lf 7046897701) (lf 7046897701)) (node (lf 7449665551) (lf 882782498684698636) (lf 7449665551) (lf 7449665551)) (lf 136905775308983) (lf 819754099167117364)) (node (node (lf 4362477615) (lf 1130537656418992142) (lf 4362477615) (lf 4362477615)) (node (lf 1827019) (lf 9076861025044543668262) (lf 1827019) (lf 1827019)) (lf 8523849793) (lf 1117010363385823299)))) (node (node (node (node (lf 1106053) (lf 1144052854756982908) (lf 1106053) (lf 1106053)) (node (lf 64325255864341) (lf 1130534358420930582) (lf 64325255864341) (lf 64325255864341)) (node (lf 794719) (lf 8560181070686570725444) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 368653) (lf 819749696624312364) (lf 368653) (lf 368653)) (node (lf 499763) (lf 138004682096728) (lf 499763) (lf 499763)) (lf 15503777959) (lf 3457357)) (node (node (lf 1237135) (lf 954862083492184116) (lf 1237135) (lf 1237135)) (node (lf 1026930679425286276) (lf 9076689871766028861448) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9224480056519836713138) (lf 3383707)) (node (node (lf 90673421184014633310388236) (lf 9372081013107238862932) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 64327135043605) (lf 6789194535126662774806) (lf 64327135043605) (lf 64327135043605)) (lf 66528440295481) (lf 107214598307894))) (node (node (node (lf 4630814725) (lf 1135002771930857500) (lf 4630814725) (lf 4630814725)) (node (lf 6936804533563976614036) (lf 1130537658029604902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 106994141370981130044981282) (lf 3211559)) (node (node (lf 3288440841) (lf 1135001672419639340) (lf 3288440841) (lf 3288440841)) (node (lf 2056383) (lf 936825697433911304) (lf 2056383) (lf 2056383)) (lf 9224444023324234301610) (lf 3277145)) (node (node (lf 810742502000967812) (lf 963870382258569270) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 8559955859918876213260) (lf 48933166964745) (lf 48933166964745)) (lf 139104933028053) (lf 139648916504604)) (node (node (lf 1433647) (lf 1130504670667014152) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 936849888569131044) (lf 65426780905495) (lf 65426780905495)) (lf 136905708437688) (lf 136347495456832))) (node (node (node (lf 2617368583) (lf 6442975260) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091735) (lf 138001058037816) (lf 105015777091735) (lf 105015777091735)) (lf 7047258181) (lf 3391797)) (node (node (lf 14295408787) (lf 9371765740242601426990) (lf 14295408787) (lf 14295408787)) (node (lf 16980091061) (lf 7231871349203642138632) (lf 16980091061) (lf 16980091061)) (lf 8523735143) (lf 3178857)) (node (node (lf 2617548809) (lf 1117009263874179136) (lf 2617548809) (lf 2617548809)) (node (lf 1044949476249747652) (lf 7231916387398939181068) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 113039213253971786519593014) (lf 819750794189783086)) (node (node (lf 131403384938639) (lf 76971719745548) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287332425) (lf 7305703377987562766374) (lf 53332287332425) (lf 53332287332425)) (lf 1139548160517701820) (lf 963886874261880899))) (node (node (node (lf 73735) (lf 1135043453861691420) (lf 73735) (lf 73735)) (node (lf 35737953558581) (lf 138002669551686) (lf 35737953558581) (lf 35737953558581)) (lf 7047274567) (lf 3473729)) (node (node (lf 1237141) (lf 1116988373153349678) (lf 1237141) (lf 1237141)) (node (lf 4362543153) (lf 828737104132898824) (lf 4362543153) (lf 4362543153)) (lf 16040730801) (lf 3162487)) (node (node (lf 7046832137) (lf 9371900862525073948744) (lf 7046832137) (lf 7046832137)) (node (lf 1504262754990080014) (lf 6124994650483552600078) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 140204310323383) (lf 900827139937992756)) (node (node (lf 532529) (lf 1130504671472320532) (lf 532529) (lf 532529)) (node (lf 2056395) (lf 828759094365454384) (lf 2056395) (lf 2056395)) (lf 8389599329) (lf 1144031961552699459)))) (node (node (node (node (lf 1138823) (lf 819749693805658140) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337364) (lf 138002669273124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1040479) (lf 9076861041537218084932) (lf 1040479) (lf 1040479)) (lf 3277077)) (node (node (lf 94567463469188) (lf 94564442964012) (lf 94567463469188) (lf 94567463469188)) (node (lf 516139) (lf 1130534363923857512) (lf 516139) (lf 516139)) (lf 16712016103) (lf 3408207)) (node (node (lf 303139) (lf 9298122882434240004148) (lf 303139) (lf 303139)) (node (lf 5839069255) (lf 1062924286098604040) (lf 5839069255) (lf 5839069255)) (lf 66528305913909) (lf 10939269148)) (node (node (lf 97318390292621) (lf 9298276023513268551766) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 6494001601647080685604) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121131065) (lf 109962102112320))) (node (node (node (lf 13221568645) (lf 963869282075574300) (lf 13221568645) (lf 13221568645)) (node (lf 9002857884217955877012) (lf 1130512369932877872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876163) (lf 3162411)) (node (node (lf 149536802701320) (lf 810743594733699118) (lf 149536802701320) (lf 149536802701320)) (node (lf 1126004373065187498) (lf 666607517547266056) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 8389500973) (lf 3440987)) (node (node (lf 1368103) (lf 1135007169977778230) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 6493992581253686394892) (lf 57729259970569) (lf 57729259970569)) (lf 136905641074869) (lf 94568939257900)) (node (node (lf 61026049810471) (lf 137997836812296) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 882795692824231972) (lf 135804116066455) (lf 135804116066455)) (lf 1024123) (lf 138551552344128))) (node (node (node (lf 9597689991) (lf 109957605818396) (lf 9597689991) (lf 9597689991)) (node (lf 100617327796375) (lf 1130537659237564472) (lf 100617327796375) (lf 100617327796375)) (lf 15906709733) (lf 3522869)) (node (node (lf 954862087049461892) (lf 95663954591790) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 8560036922513145774088) (lf 4362592303) (lf 4362592303)) (lf 16040943791) (lf 3195245)) (node (node (lf 7046832167) (lf 1117010363385823296) (lf 7046832167) (lf 7046832167)) (node (lf 1044949476249731208) (lf 8560081960708442816524) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140204444672243) (lf 954870335063883822)) (node (node (lf 8781505959783715651726) (lf 1130531059214909452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1007709) (lf 9002803832771928522790) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718) (lf 1117009263874179139))) (node (node (node (lf 13490004101) (lf 6715398563727063498796) (lf 13490004101) (lf 13490004101)) (node (lf 66524816023607) (lf 1130533262130511942) (lf 66524816023607) (lf 66524816023607)) (lf 7986798663) (lf 3178821)) (node (node (lf 12416376969) (lf 9372062977818008420398) (lf 12416376969) (lf 12416376969)) (node (lf 680003) (lf 882780299661443080) (lf 680003) (lf 680003)) (lf 15638077617) (lf 3277175)) (node (node (lf 3154485291) (lf 1135017065582428232) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 6789194530728616263694) (lf 5839167571) (lf 5839167571)) (lf 9372063017957968232630) (lf 98962489499700)) (node (node (lf 3691421747) (lf 137998642118676) (lf 3691421747) (lf 3691421747)) (node (lf 794717) (lf 9076626843361478115376) (lf 794717) (lf 794717)) (lf 1729451534465302592) (lf 136352529055840)))) (node (node (node (node (lf 1335435) (lf 1116987273641295900) (lf 1335435) (lf 1335435)) (node (lf 134702591025331) (lf 891803993939427366) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510338137) (lf 9076861042636729712710) (lf 6510338137) (lf 6510338137)) (lf 3375389)) (node (node (lf 122891) (lf 900814489917128748) (lf 122891) (lf 122891)) (node (lf 1007659) (lf 1130537662727225452) (lf 1007659) (lf 1007659)) (lf 16712016073) (lf 3375445)) (node (node (lf 1368227) (lf 9298276004821570879540) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 9076861008551869251592) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 112434528969722038816768052) (lf 116553870237724)) (node (node (lf 103915728511117) (lf 1144050653250650208) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098995421161226388) (lf 9002758795676143108132) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8120901689) (lf 116561319460928))) (node (node (node (lf 11074183301) (lf 1144013269854748700) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508519) (lf 1130533260654116912) (lf 65424767508519) (lf 65424767508519)) (lf 1892515) (lf 3457325)) (node (node (lf 945853788350218387) (lf 9297969756748374245422) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389140541) (lf 7231862342004387381256) (lf 8389140541) (lf 8389140541)) (lf 139104127639725) (lf 3375457)) (node (node (lf 127005875364007) (lf 9372080996614564446262) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 738667310608580620) (lf 110514274869385) (lf 110514274869385)) (lf 9298276040563618513108) (lf 954857684640227372)) (node (node (lf 91277957880799342247591950) (lf 1130537656016338952) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1108003719927611542) (lf 1044949473765949476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056435) (lf 954873077803057219))) (node (node (node (lf 10134610055) (lf 1144030862041055260) (lf 10134610055) (lf 10134610055)) (node (lf 135801968320663) (lf 138002669535300) (lf 135801968320663) (lf 135801968320663)) (lf 16443613413) (lf 3359035)) (node (node (lf 1237139) (lf 7822320302841473335342) (lf 1237139) (lf 1237139)) (node (lf 8523341871) (lf 7231916385199915925512) (lf 8523341871) (lf 8523341871)) (lf 140203773485231) (lf 3211631)) (node (node (lf 3825606693) (lf 138546787385408) (lf 3825606693) (lf 3825606693)) (node (lf 182525104783372) (lf 8560117989505461846028) (lf 182525104783372) (lf 182525104783372)) (lf 140204444672215) (lf 1116988373153112110)) (node (node (lf 35737416622125) (lf 1130504671069667342) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810643) (lf 7305793449980110340134) (lf 1810643) (lf 1810643)) (lf 1148555359906676926) (lf 1144030862041055299))) (node (node (node (lf 9597722763) (lf 9150368781461153497132) (lf 9597722763) (lf 9597722763)) (node (lf 8120639541) (lf 16846028888) (lf 8120639541) (lf 8120639541)) (lf 16577798375) (lf 3293509)) (node (node (lf 1515657) (lf 954862082686713908) (lf 1515657) (lf 1515657)) (node (lf 1728707) (lf 9002893888271801679880) (lf 1728707) (lf 1728707)) (lf 130857723101360) (lf 3187075)) (node (node (lf 15772000427) (lf 9372081006510169096264) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 6493992585651732906004) (lf 16309215443) (lf 16309215443)) (lf 2039929) (lf 1144013269854871604)) (node (node (lf 12282388627) (lf 1130494776001740822) (lf 12282388627) (lf 12282388627)) (node (lf 8389369941) (lf 891809489148756016) (lf 8389369941) (lf 8389369941)) (lf 3285391) (lf 139648916504672))))))
set_option maxRecDepth 524288 in
private def p22302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46411d8cd7035e04f4317870119fa2ef20e6c07b08b62ed4179848100722e6c0aa8ba502b22ebc038806f19e62f045de82290cfe19f435e86e30d9a18c43728617039a2dc412bc11909da2f0c23a81b90946140c09e84d30476174c2ba41cd977a116c5da811919ae06bc0e68bc308ea04f411d828b040a03ec07a8b81171602ec1c580c880f700e4038806f17722e6c23d82f502aa2e940ac8baf023203ec07a8bbd17022e2c05d83ab199e0c645da86830d0a00f438086e30d9617ec30d800d01b601ec11d824319922f1c5e0847f19d9071605d80da807301c450b811f090605140a382e100722e9466981c5178602e422d8bb5177a337435682570aa11ab65e38473142e1ab412485518aa20ada356cb8b178e0eb411d8baf04ca16440fc82011a0219fc33c86bd0e021be4356855307aa141466f4d0185e633041838cdf978a0e0466f4cdd8906047c0a281c5028e285c12c8551833e026205cc483023e051466e8bb88073120c08f8147047601bc0b580ad175e2dc463f825300fe2e2c5e3833d17720bec5de8551075a19dc37f861901b602e405d803900490cf6241811f028e08ec19e83af0d0a1b8c30d80dc99ff02bc0548ba516e2195e0e486568aa3120417d8bbd19fe154219ec2f504d2043c5c5430f85f6115c01e833d061d00e601c8b8099ff00a417980af167a0c1c1c58b81007202b464b8b7099fb19e4183838b170200e404a4cfb88b62ed42798453178133e62ab844684bb012c66a425984b2097415b4cf78cce1bea67ac4f3174933ce23f84f3174a05ac0aa8baf1736094c678c11f028d146e01483891982146c300c6010cfd33be37f86ee88b7120419e845b094133b62818ce90ae933ae22d8bb499d3285c276809a99af01fc05345038a0610bc2768cd6991b2ee40ac816b17362e94315c11f090633740a243c1890218ac19e8bb505e600a41e0462b85f60c8431583811919339e129814699cb0bcc01483068af70a1c0a3422985e600a41838cc1071615ec5e282291701338e07d8b80991b0e241c68bb5191a2e022aac183056d15465da833d063d10ae2aa842b0aa133860148cc08af700a41838cc107022f1422c857a99bf11642a14cdd99a6336e0e48bc306ce2dc266cc48318fd335e2518bc299ab0bd423b83a90631334e0e58656808301040804ccd99a62b0c02d8ccd1735334e0ae8073173601a45dc846f05ea01945c58045177a0eac18c86870d7a1b4c2ce849499a303ec5d74197833e065c15b4ccf85e603ec5de8b8107560e2c18c830718aa1a0a666c15b01fe2eba663c687198e1252665c00f002e112c5e08cc98342025a663c6bd0da5331664586ce99870d9c5e14cc185e611541e0c389060d0efe1df83e5078132fe0348c68997b141c2318446997703e45c04cb987160c1a65bc269196b036c657868484d311dc1d7831884cf099c1558268996711642d484a099631774271431d85f60c72657c6e30c3508e6031831e846b08e4152823498a701a46294cad81ca106c1de4cab87c60f7417285dc9953158463d4ca7823a00ec0974ca58322328e383863f8dce18fa321c6750c8532860bb81c0993f0b84130457b8a0e150a2bbc577087615ea0a4c48d02913276053817d00fe06aa32dc6fd0cb5326e0d281ad02fa025264cc5750ae6097c1dd4c9780fe02521bec37d0a1d325634186e98e021ba2649c12102fa0092648c01b088d323e17a805506311bae37186ea8d431bf43504c8d80820c42645c6ff0d01322629e85cc990f0fdc1af45df81ca106c08a409b883a0bac2ef40998132004404d45cf8b7a10642b885dc8a5314e4294844688bf16ec2e685cf0a0e117c2234c85823a00d423282270269320e020830c8647019c1914c818b7a155c2ee83e50a1d0ede38686be86470bec1db848b0645001e174800698ff047c128814698fb0a1c2d94c7b85ca176a63cc483028d1abe24685b28caf047c24181448bff17fc35783d48bc30234047881e800f16f42f04001800e000432b46ed8e021852300c6010dd931de2338043061d31d635e867e8caf032432b83d48c570e941ea43418682120463846038c0618aa0e3c1c7038a0ada62ccc59060d31ce37186ae98e30bec18f4c6f890e123c0e94711823e1c42634c2fb18d11c460a38483091e0d4a34cc7110d3131b62de85de98d716f40a48489091a1782634c48f063d319e246814698cb047c0a446958d2a1c3c35f4c6382f6075a630c2fb0645317e17d848f0645317608f848f0291316e387869498b3032433e8c4b8dc6185a36cc6f50db1195e62586148c13182432b4c578b76173a62ac7010cf1314e247814698a31afc352c70f0d49313e30386c08c0b181434c463b8e0618ea626c3d50cf2312e38086ac9893194437e86228bb716f42ed4c478cf21c0436847058ca21bf43824c4582f6074a31bc12102460ada310c17b0351091e16a82468c2319ac303c7030c4117e6303861082f317e431b81788c9f1c0c3274c4385fa0bfc1f84c418592101c61843b386ee0eca61fc067063d30f60fc8c3b82f60b3415b4c398206101c084424783ee091a316c6ff0c5919ce30486728c9b182432646c98bf21b2421747118dce1c4261bc7110c971b9c32546458e1e191261ac37b07391c36387870c9867181c3134c318206022c0858c2f816630b631087030c19) (q (ReplayFast.packedGroup 6 0xbd40ae8b9b023e05c45d78229174a009c5e38269075e1a14371861b01b608ec0a381410912336a013c11f004d0e7e179844f19710d2e30882f080930bd4024430785e60c1a18fc2cf056d0526032811f04be052212bc229174a00246658ccc84a3056c5cd4229801205bc56140c9823e0322024c3ab0631011e0248047023e2e6a06ec3db0d521bf435b40478092011c5cd8b8b01930944629407180c63182013c48d19cd002e0348c5e801301c40138325177e120417d831f04522e940648bbf04ae169c5e380dd048611e402885a9178a14142bf8bbd075a154c37d86670c3a036c00584ed09e62f0c5e08451001108a606e8bbf00e2120417d8027064a05541144257977e01c424082fb004e0c9412b822984522b0a12bcbbf00e2009c22d8256861f0bec187431f987e2e2a06ecbbf00e2120417d8027064a03745cd40c980e22efc2408027064a0bec064822980ba0c7a064c22901910c3e192831e84af2ed419a8bbc84532efc038848105f6009c19280dd80d20c7a004c473001101c612b8ac301fe095c5618baf00e22e94114805b01b901c65dc822904ae2b0c02b8b7100e22efa12bcbb9004e0cbc5de42378e021b5a114cbb9004e2ef41938bb5064a0cbc0228ac281bb054c5cd406788aa0e3c28f4045806e01e2019c70f0cbe0a82004c4a30aa61bc437d87010cce1b2c30e842f0012036a013cbbf00660114013806900ce2e6c5c58237045215fc2d385a9177a2f1c5e2824308f20eb428285530df6199c30e80dc845308dc0318b7100ba2b0c0338b8b00d22e6c2408045177a05545d2845b176a0c3c18d8229178e090c1d684ed178616242ea893118f62662114c2f309e62f0422982290cfe19e438086bd0c5e1b7c3668256861f285c2508cb308ae2f145e085950b8a0e244bd896b0812172211bc05d00d203265cd839f1585009e0198bbf046e03fc013408981760e2c01680c8804f2efc013803280f70e341ea406b8a0e15ca013cbb9061e2e6c23d8ac3046e009c2bf85a70b522ef45e38bc504ba0ea428286870d7a1be42a9824300f5009e11b80f5061e2e6c11b8045001e2e2c0358ac3177211ec17a8bbd07560c6434286e30c36046407d8b81004e02ec06d823b0112325c59e430f80c22dc4561834b177108de5dc830f00b62e6c23d8baf00b22e2c11e82f5008a08da1cfc159175d0d2e056807117490c461d78241196d0c3e5618baf02b22e6c0308b7117722b0c038816b174901c62768cc280730b3c1174033977e00e456183c100722b0c5df80ff01e62ebc5dc8033171601c45de83ab00a60d2c5da8429197501c611d823d073d00ce0388baf00a601e4009803700662ed45c084250afe0c3c5de8b9b0756120c0a3823b0621109603c8033170200dc5da801300a60bd45de83ab084a2e6c11e84298b3e0c42212c483028e128411d844900dd0f0617d8481068a0c7a1d1c11f18a50e7e5cd811f18f10cf61cf83df07450c4605d838b01b60f5430e86670d610c3e5d7823d08f6014c17a8237977a0eac18c86850dc6186c06d80bb197507362b383be835f0be418840c5806201e2038c0f3171501be016838b01760c1c06d86770dfe186201ccbbf00de00e403880c50b522f14228845517822ed41878b3d015e33d2062c06f090200e422484270846109403684a108b62ed45de8453178233cc27284f3178e2f0c5d2815503ca16242ea8b9b09a61c44370823b0dea1bcc2a74071975e01c403780b989020732038c06f007205ac67d8ba480df01bc2bf8bb900962ef403885a70b522f1c1e08bc480e332345d7406f80e22e6c0ac8baf1772012c5de806f178e33541d480fb01ea1a145c08b8b0dc602ec121861b01b501be0378ba5009600e4214842319e62f042288bc50a0e03d45c583ab06321a14371861b01ea2e2c23f80fb19d22e042ba80bb0476036a038cbb900de02e45d2406f809605ac0aa80ad175e2e6c5b8811f090631fc0a38b8b04a60cf45e34039807215fc0388237177a16a45e2806f08562ee42d38bc7090203145d28475173601ec23c83ad048606ba23ac481023e31fc669814717162f0c11d83ad08e606ba062c155018a2e6a215c5a7178e16a45e28bbd0afe0f0666a83a90d021bfc35583d5071a338a11bc039175e05640b58b9b174a120c3158bb9039b0bec24f831e835f14142a986f10dde1c0437f86790d5606ba0dcc5d5085506be1e08cc119d5031608f857a80f703d45c5403980722cf40578ba500f6116c5da84f306ba2f0203dc039167a02bc5d28cff173605645d7811900e201bc5dc847b011201ec5e38bb909da2f0c63d85d501ea2ef41df83a90b12266203dc159175e33cc0d7807a81130bd4145820501f603d45de8b8117160eac05d83190d061c042fd8615001a022406241af835e11ec17a81190476095409e8b8b0c66199c344831907562ef203dc47f03e601ec1458503059a03ec5da81ab05f20ac4090817f197a08da03dc47b05ea08ec12a8b8b01f62ef45c083ab017632d418c403980e201bc01c8b9b02b205545d78ba500f607345de8b9b178e11e422d8bb505e60464281823b08ea2dc40dc81af027a18bc3808679060e0e2c67141b9978e13b463d8bc30baa06e447b85891779140e179828b040a03ec07a8bbd17022e2c05d838b18b111d603f8b9b178e11e422d8bb505e6) (ReplayFast.packedGroup 6 0x88e0cc8223025d0d060068b1f0bb22f240a78be700d20d0461145d9801a2c7c5508c2309ee300c0aa8be700d2036a224c063001a2c7c0ae816f17ce300c0e483c1891e051219fc00d163e2a84611836716fa0cfc613815d02e205bc0b48be71812300c5e48061039205040a28249049a10c409a813304460d160ca82b6867f0cfc27b8c02867f003458f8aa102aa05845f38bc900c2036a190c6bb184d0c6635085d8861f119409a41c587ba0ef208bc2cd0c4101be22e8132809b0e2c183400d81e6045c5b68031038a307c02e800d0d6a309a006c1c5183e017400683a50d62317c5f3400d801a300c026815717cd01360e28c1f172a0c3c5be804d184a0c64192833f182e0bcc22783a3047601bc35b4319838a112460f41c5861e045c5b68031184a071418c866117cd0c660068c0302a61ab20e2c325172a0eac5be804d03890c3e08b8b6d0062325a08bc11716fa0c3c02b800d180601e401a8bc902be1ab2187c11716fa015c0068c03061e307c1a28343184e13f40ab863517cd0c3e6128b95064a014c1d581c58d72309c23781c5198a0c620e2c00d180605b40b18c091792321461585990ce9045e00680ab1805036e241845d00fb33c40a28135085204ca022c467026900360228be700b60034611807d182e309419980da801b01145f3865118520c3c5be800d06ce307a06dc4f7184d01f601b834900f100ae2338132801b01145f386511852016c07c8b87001a2db40188079067e0d1460b8c25184e11ac227839f18aa1b443598494801b01145f383a30476016c07c8b87061e2df403e802b18460d0c1908079074a00dc01a80eb182e2f245ca82f3022e013405d800d01b5013e0cd8132808b03cc3588c27172a011460f805d0781011607c8b87184a01141878b7d009e11ec02483ab0d0a32bc0e2823d0d591b1602483ab0bff17fc34246bd806a04ba022c325184a1aec613832d0666307c60b805d00891aee27b8c228d6b0d1403c430f8d5a015c550830f179200d435a8c2702b62f9c0d681c908620504099813503f206640ca82e3056d1ad635a86b9869a308a35bc0f9170d1ad602b8079006a2f2407f8c09061f059c0a68c27061e2f9a359c5a10d591ac60ad86ad81fe30220e7c1cf0912319231ac1cf0c69012602980488d57141466085530bba19f2354c62902150a8631f82a08d37173436046918b0e1252347c20106f91a360c184468d130e7c343cc4709291a0629b83988cff0e2c1ea467985ca0ada33ac44d0929199e22584948ccb11541834451974e0eb45d641ff88a21714290406b88fe168c03540bf83fe02fa32cc65917622e640ab8ba08ca3016c3284663850e099a330c05b00f1197e20e8114801b32bc00646598cae2ea40a98b9c8caf056c0b68b968ca3072c31ac48902890c862478320828f123464c405f80be051a28dc3350a3518ce1638c308c63047c635462f85f232f2134c2f504d118ae2dd8c888213040c08445c78b6e171a094c1170251042e081810a821b040c086410582060412083c103020d091e1378246827b046409e431985ea0c622ebc5b90bad0e7e199839e8c5319d431446138cea184a313c6c50d35187636286908c371af434346198dce1a3a307c6e70c1d185e37e86508c2b1bf431a45cd8e0617322e5c7030b9517f6381868c8b9f1c3c2e745fb8e1e19622eec6e30ded10be366842e87b71aec1ed45d98d6e0f6a2e8c6b907b5173e35983da8b9b1ad41ed42a18cc60a822e5c661054100362fe800c84bb0cbc12e423985f608e21bec5bf06f9172617c8c828af7019463f450f8b7e143a0c3c121030d15462de85d886b716f42ee4145823e05120a1c11f02850bf617e835a826b047409a4131823a04c2099c11d0265050608f8140861b0be4186431385f20c4a257c5c1095d153e2dd85cc8a0716ec2e544d38b761722190c2fb0641080e0918202825f047409744738b761742185c2f9061508a6032822888b7019466c430f80c2195a12bc2e50b9d026e2de809a84a301a462e404785f231da004c04701e600220a3c11f01c60502004c00904ae2ebc02384731716051c0268b7100a62ee4247845b035b016c08f81c90289051e12b804708e6016c0a38251091e0c3a0d3c1a7054e06b223ac33f18e111ce12b8b9b0012056c5d7425180122ebc1288047028e01742478c7108e6051c0238baf067e2ed4004844f023e051c247804700ba05140e58bc308d62ef42d084950da21c0433c839f197511ce0048baf08b705b45d2439f805a0e7a22bc48718e1112602e8c6888530b8461e43118c4e0a84362866484bf016c0134147808e03e40a3825781fe011a0dcc24304ad051e0048baf04a22ee40048baf177a0cb45c0846f05ea011c08f805b04be2e2c05d83ab03720c645e38685091a1b8c30d81c50476051a12fc0f3008d095e06d855319ee1872114c11f04be319a0dcc2f50621011e0048ac302e22ebc0dc804b008e2ee20dcc429158600240b88baf02ba2e6c12b8069004e2f1c5de858d01922e2c1d68229174a047c247814503962f0c629823b038a187433386fb0371095e0048ac302e22ebc07a82568857047c129848d0285095e5c5825708532e040048ac302e23342212c11f028e051412481c684af10940048ac302ba2e6c0308b710152095c59e4425958602ec0048bb90662))) (q (ReplayFast.packedGroup 6 0x33461668cd0942f23bc49a82d7142d337e050875c99bb0afc10e84cb0be20b3413685bd11de079c16b80a105e219a432281c102ea0bac668421d859a16f417481f102f6069410e8c3a987f327461f805719390d16166821d0689142e285844699b70d5c1a7805d18c1336602d8140830f0a6c0de40838106061a668c1a5043a0ada667c41d0aa1138627084469997096448d8903199e332c66c456b8ad6111a666c0a10169332e48d8903057e332c63b88bb03ce0b5c668888702ee333466bc63907fd334624f87750ef212f42618c5d0b65332e48182bf19950ffe25b83fe999b19146684ccb9206333424f8ccb18ee22ec2d985470ac223ec09c827505e219a432285fb19ad333e48d890304b2333c66cc5f11231333e1368903057e1dd43bc849f199a18d42ab855d199e12c4351888718fe023c335863b18ee2e9445d4ccf920609b46668ccb199e0bc444386690c8a31dc45d817719a3334404d4ccf920633341368ccb05e219a432285fb0c6a151c2b088fb199e22ec09c8cd7848a0a6c0de8cd38996026a668c4cb196d333e26e81f109f5333616b8c771175332e0ee81e709f6137445d425984b22472664ccaf10d9330e3358cbd8c0e319265dc17f095d09664d0896104b232e62f8899e809f00ec0274cb78142070265ac0d5067932be2038bb8994b111c2b2813f04c51b2e15881aa84b309644d045658ab6159422343ff811e0642176c1c10c8a19a212cc49f12c20afc40187ff04b20a5c16b82ed05aa23cc49c82850b6a16cc28885370a6a149c2b2898b0dae111c1ff8caf097a12c445885c7011e329212cc961093e0a242da85270a6a14442d982bf0d9622c40f7825905e219ac3038c6510d90966166828910061ffc13a893903f2159422385c102fe09641304caf89f607c445886cb811e12dc3654c99814206ea648c2cd03e204b4629c17b03491b5e26b84db088d199e19c8c528caf0b1c36b43b3881a0eca026c46b0ccd00b6016804c82f3059c32b411b823605e25dac2c7176931a61678c6898cf0b2c633467580c219d2646c33519c10936016824c8e070b24381426988ba04d2029c05304d100ae021802a8e231c440c64bb5880a2ed2644c40506962ed2641c2cf01aa14f41194c7f857607b41784c7988022ee2632c40518c931de26e809a93a7274c1f843b3878a0eca635c3fd07b51bee29b86fa84c3038c171826098d314c42814c67880e042a632c08d0215317e17484dd0bb531762ae8cf898b30bac20e809b06b6136467c465f85d6197a629c44f19c216643434b1f803a32420d1c03b034518060218b1e80cf180403341a388c2068c0994b1f833a2c7a626c5910bfd311e18a83528d5b119435640318062025261fc06306a930f63568135044a0e721e0c069078130c633582f0983f01a424780c9183d30ae2af83b8983f009c60f4c298a46143a613c5230a9d309600a844698470be417d8352983f0ef463047e9875e1fa260bc52f0a9d146e22a851a8c571024167862a8bff0ea42ff8cd498130bfc17d83ba8daf0fdc048810b0dae2f0a601c41b0ace03b41de466d8cb619b25f3c5c1179312ac1f84bc7882216e408183fb0b992f161bd839a97870fdc1b14bc1898212ec2234bbf8a5614ec2234543881a10444ad443b887610c42a1435186ae0d442408c60977b0fec5dc419383d601cc05b418f83260a440c74bb9858e2ed6045810a8d97100c3658702974b0aec0ef8ba4975f0ba40ecc55f08320d6a0eac1d9055a07525d2c17703212e6e1bb85ce972b13745c5c2e918d92e1e26881c09703145428b896c96fb12340a14b718a32085a5b6c06102812cf60758264963f118409946df83821b7c1b64ac388c204c2550c56106b5285e09c81ba8e0b1c1410a4931811e0d8a388c29b04291c3e32281c08e0712dc20185c68e03137465446ff8a62153a37ec56b0ade1a8e26184bd088d182610b86090d451bee06a839c8df312240a146f789ba0ba40e9806103ad1bd60a78bd28de718a435146f186f60eea377c13904891b9e2628c56863b122c18e46e586d21a642eb46e383ee00ca370c2c107fa0244061810c8dbf193434e46d78c321892366c46502611b2e38386bb8c320d8a35cc03f025d1ade22e81308d6b04c40978431001e0512332c38b005a3134183431f8a8614fc0fc831e839f01840e7463585d610741ad432180c6115a126c38f0cc9088e0308634801b003458f822317ce09340ae8c26835f119c0d7424d849a0c822ecc03f0bb11ace0a2842919e108b601f8465045a04d2353c6a707611ac601e830c8493119c02183128447088c60183210492309c126c4eb18450926006816f163d088e1908489001a2c7c55081cb028a050c00b800f09da309c0b8816918122f24126824904460adc0ca84ad030d10ce22084330a851ab61138134835f010c0d746758392335a27ec19b09f919861d28c608bb31174224c2250269109606a8232868307e4132433f8b520a2a190cc29001a2c7c19f8425184e0c845b6803b179205841a04321801a2c7c19080af18050c861908425801e00440068b1f02ba05bc0b48be718062f2401d8b6d084a307c1b38b7d0392029a212c00d163e11240548b7c867f0cfc61443418d76300a19fc00d163e2a8419f8c1f0682309c0ae817102de05a45f38c0918062f24034848f084a) (q (ReplayFast.packedGroup 6 0x177a68ac1250469342e079865e9a0b07c40bd8d0a99af07bc06f85e70be2335c16681f91a2a341266bc1f102f6335c685c2e909ba346462f4cd7857e21b449c82751933319416a834a988309d43c54c0586ba3012384c7091866319206fc0df057e31040fc8d0b19fa179c47988b105ae05dc66b88f30c8a098409b8c989a170b3462081f901be179c2f88d058ffe200c4cf8cf59962332a673c26707820732665c2e301c609942b28cc98b8205fc15b4cb1859a04b429a8230992733244584c4181be179c43685e711e624e467b82bf03ce1e3e13a870f99860bc2070c05700f1037e04d84cb01be038417281f901c6197c132809d0ac217c469040e181be026c26585c3040a174c24e82eb01c202742ef80a110fa238441588e7195e0c5c209861f18b60da2070c0df19fa310404d82eb19ee037c67e84d909aa132c2f88d211a160384699870f0e8d03862f88d291a41037e1668d050136136426a85c3040a174c24e85bd083a0bac06f878f11c20384665855f1961038641584070eba0bac16685bd0c6e107426c84d509960afc473831708260dbc34b8607021203046658cb11a4e317206fc2eb059a16f431b809b083a136426a809d19be04542ef8a1701c2037c64981fd1a36349c2234c93859a0adc117812b19251e3e0f382eb0b7a33dc26c84d509960afc3c785df19ce0bc431a855f1a6d339e16686370cd219bc322860f038205d415b81fd19ea34ac04380b28f1f079c17582cd0b7a18dc67b84d909aa132c15f878f0cd20bc431a8ce71a16342469a4ce799ce15e23c7c1e705d60b342de8637083a33dc26c84d5099619140e08175056e07f468d8cb10a8e1e3c69ac4471a5314d424d85b48f1f2f743c74d27825a14d411a4d1b83fa13642bc8634988321f4620882a9a0b07e40e74ced862e0daa665c5f111dd2f762fd8645027209d469a41b7853606dc12241fb83f630ea051c0a50145096609580d10469001e24e80071a0a0962003c21d199609640038d151a5118c613080e31a4d073e17285bd04c2038c15b865f02fa01840534007893a087466582590f4e1eac003849f0b6a16cc29a8c5d09aa026a003c41d05d6073c26e8d1b000d073e175841d124a257413c87a711ae079409c809b09aa13640e78bcb09da13a4277863517b618c42c9850717b9127610e8ccb04b233b4694849c9a772e9469cc63f0c4918be04e865e893b18bc24e85f1013623bc26580a11a4134de1408275126934d6377829b037530fe63288428e1704ac64b449d85d616f416686370c5e026c31a84d509b2127427684e909de18c40fe8507056e065411846318af2177c1668cf5025a30fa24ec09b05d610740e784d909aa132c31a81ef0b7a0b3431b862f19ee1c2c68980a10c6212746738ceb8af233d42ef4ce7857e07f428382b7046605d406081c10c8e181c67546318136136426a863505d616f416686371a6a339c28084c30c6233d2673c09b09b2135431a84e719cd34d65b9815b16f5339e17585bd059a18dc3188cf5025a326c0078c9c8c630b3417585bd03fa141c15b8233046205f406a82490c62029a385cce7179518be175849f1a16026c2da84d509b2144429a862f059a1d1c6998caf0c521c2c3814d3381361354394872518b118be31a855f013613641758d0b0a6a135458f8c61093e10742de863719e618bc08a8d3181e60d4a033c5050b06019a338c747088e05dc3ae46278c4e19c2697cbf30b8a2fd267dc8c919f6079c0594d2d8be21fda695c2cd098604b40d54cf38136136426a8c59163e33ca694c1f904c20b9407182650ade349e32f8d2580c20512691c53f0465348667e88ef115a21a416b870f82ee1c3c6574d1f893e15842d9407f83e2324403f4d1d84ea0bc268dc1f102f634666228d17891a340268ac1f905d216f461d4931880612dc4984cff86ee31aa675cc3919fd18c603a8ceb01c105260a4863100c2197a0e7c1cf0c62019408a4d1384ea2322051c0a3004934460fe850e80cf019c1264d0f846208cc01f81328e8f1d0c3a384469a1b14d42da4d0b83fa149c640407f82f60b3462281d7022e069408f807f00c204ac03e8c3b087a07ec0124d0984ea1e3a070c41d01c2045250bc41d142d341e1668c3b0c6e07f42234a1781de045210ecccb04b2087450b8d0598ee341230ec61d11ad341646b861d112d1c3e387861e8c3b07840bb82c9080612dc04783ff0c8218741b1456b8ade15aa681ccdb001e00dc63083548bf317e43384d0183a60d140eb4cff8be221a2346c6370d1a0ada50bc259199608746768a1699fb079c0f6887c942f0a0c15f826d03de33dc17886690c8a0a2407a841d05d6045404e85f1142e23bc0bb88ac99f702844644cf785ae33da676cc7704b133ae031835299bb0184013434580c233c210ecceb068a3374676821d0b7a0bac668817d014e018400788d703ca0a0c492884f012a04e40468b4499bb33ac66e4cf989d2026a673c5f119ce23ba67bc2d5119133ae675809a99eb2c7c2238cf38042029a675cceb19db03d432f4ceb859a16f417586370c6a136427384e501fe308c1aa86a300c615a46304ce983fa0ada66ec34519b9339e09c893499c7319442d4435886a10c42bc43458136087427684ef059a16f420e82eb068a03d461f811499bb0a2466e809a99c30adc31b817f088d) (ReplayFast.packedGroup 6 0x235c49281dd04a20c7c4b085e312ba1274092806d05b604e406f84930c92151c30a85b3092205ca24ec0cd12c2249416d8139019a094407c884f046a144424e86cb010e319c30f864501bd127620382cb09621c242e3449389a2105c06f8c370bad0c7e06688d7124a04e43d387ab04a208142e9800712860c7c4ae827909262f6c276809a863f316407c8d2684a303344af422b80b633c20fac1c709ae136c36b85bf1a0d073e2b08634838f130c64840df89a2037a0c0c5671679039e5be8251028201941df40df8142070a068c1f9196210a42df81ce819b07bc1158535038e0b64066826d0512346c33586070bd61272066c22b0a6a037c0e385550bd607d4068849d10d2189431f8619019903460fc86b2819b1fdc3f988ad011a101466182e103f218ac16785bb0a0614ac29d831f0d1a228c0c0813f019a034401280e7193d07d606f81c70456155404c8671103a210c04785eb10d231a426084b1103a1c9439482d90d6609d40fa81fd18fe2d3436b86690cd613cc5b185fb0c762d7c2ea818f02a20912338c0df038e08ac16c86f90cd6346c69b853118d21acc684812303fa2f0424b85b48aab037c0e385eb04560b640f9855503f21acc33888688d670b3c2988c690982343a338c22b038e0b6406f86f90cd6346c37b86250c7e07e404c81f30bd614d416785bb11de22b40468177031a0b8c0b288a301f22ab22aac0990aaa210c40e8275011e2d322aac6f90cd6346c69b8d130ce209d44474535857a0aec40e422b83de037c690822b038e0b6413685348457071c06f8555045607e426282cf0b76038c13082e304ca047c15b848d02fe1acc00e8061177e04541ee84728457030416c8d370bd608ac43482bd069604122aac0df0b76155421480df059e15540fc82330a7614ac2dd8c3e80ff05ec16785bb098a07c464881a5022e047409582e7187607f403f809500421b5a2aac1c705b234dc29ac5eb10d20af4387422b8bd6023443441cf83f210a417085c1194906f614882f081bf2e940de80df10d6332c457808b133a0af45968ccf0c4a183c17081f905121ff43fc81cf045614d42938ca50b821552596c0df1996267443582bd038e319431286290c1e186443588af0116073c29b898910d622bc0458b2c998712c41b14b2d90d6100408185b90132105c635835f070618e61c38b2c839f22bc14485b5093e064c4bb41bd81be21ac66588af011607b44ce8289057a071c16c88f102ee330c0fc81bd0c3e18e40e78c79031a34544c441bd8c8a098409b84d10379337e29b80d50469332e4ce828901be1ff43fc82cd19962e960f780df174a24da665c1f919e9330e06f893711e2079c5d2c86b057a071c16c8d1d01be21ac50bc2bd19851b2e16686cb045d267606f81c7044717ac4ce41c7838e088c50b8ccb0a622e94458886d01160b3c634854f09620fcc37b86bb8d761892665c1c71a42285a641c4e50b692e9629882cf0a9e0f745ca4a1781be268463b82228f1f127c1aa4223838e0a2406f822303f21e3c29882cf190608cc11880c1023a285c401886d11e6262c15e84010212189431f8c69096211840468ba5199622c250bc5611956153a3c7c9a105ca15842d6c0e304c9088e67b8223127216b44794671811631a437b84b11a7516b60f3886d057a1e3a111cceb038e14c4167854f1a6633f41ee83df18d233dc14480df0446130425d85ad0dee187c32286710c6a0bac50b85570c6e33ca338cc690976130429882cf0a9e0f7411a8233023a0aac0fe835b18da157462e84cb0ce21d7466f81c09a6733ac0e38d21898a31a22d6c7290e4a31742a885ad1a2211f42234ceb99ee071c06f89a1126e348447881e7134209d46754d158a6e3452695cd2918b1348606f893719ee23c40f3886b057a348466786070cd63472690c0df0512349c3fe87f918b3026c26a8c58999f030406a810908022622451c22f056e04940ba818c8e0f310c22f46f98c0e1bda0e7c0c101aa042408284010116228a0a4c2eb083a1be40a48cce838f037c111870703f20a0c0e7842918ee26844cf886d11620b3c04581ed013209840e382811699088e2de85bb1341073e38381f903de073c11185bb059e34844cf886d11e622c415e82d705023222690c2e501c6026c15b865f09aa020a111c0df0e0e26840fc80e304c2026c111865e839f1c1c0fc82cd039e16ec26285030a5614ec61f41cf859a037c38381f9039e268261fc0e304c20b8c15b8265091a05fc58f81448e0f30fc3838c7712711c1e61f82d50e0e31dc4cf886d116209dc67dc2bd03da3222383c2d51a0a267c436870704ee0af4303866b19af07bc1784c3f83de335c42182bd187e1894046860f19f5335e69b8cf719ae346c33586070e0e33ae68d809b099633aa68dc2f118fe0af440e4ceb8cd219ac32286070dee20ac649881c99af33dc66b886d0e0e0af41a54cd781be16f41668cf705d6026c31a863709aa13642a38cd7098a140c295853b19d5335e43588f1057a028465bc2f117ba19a2649c177196d1c1e43686f7857a319224ecc6510d1037e06f8283051209b42f88869057e07bc64c8934804f0b9c0f8817b09ba1bdc66780271889032e3838702818f0c0c1b040058196001406340df99ae037c2e182050bce127463b897910da324c458808b0c4a183c0c94d1985ce)))) (q (q (ReplayFast.packedGroup 6 0x70c14b81be9147159c0758ce6848f228c1234aa181862dc24cec6ef114719b4178487d8a6616d23ffc2c30802030c08440458086011237cc6230c2e084a35dc6bb11f609ec49246bb84e209d448145219892085a28ec533088d13860d481a5084f00ec18742d3803e004c04a421f8a42109c28e421d969a08745bb40cd89be1382003c0070df203344278103000e225c16982e70d7618ac63b894d043e258420086290b72105c31983db013a0ddc2ef89548e1314c42494473859e14f420484728e0f184463f4703937e17144dd46ff85aa0bc237cc1ef0c61110622084390af11bd63d385e70ffd1b2e090811f03a51aee066895f000e225c4278caf0c4a1864498467185ba105c2a685d68c6307ac44b46158b7e33a22c4c1d703a212246784429859e1bfa111c429044502a65718b7901522d4a29ac0d90c5d144e28986c884472684111895e885310a429a418185c606022a4c2e5154108be1178465046514d665c8960893b0b7c05084d1082e1b7a214c5e709390ffe45785e7116108c611884611a1d0c7e04784b7031d0b4e1ff8535063e0b3c169862b0a0612c421482c7011607840bb821f032334e40c8453585a60c7c167854f07e6140c258862b000e21f404586bb043d0c7e18f83fe8a4f104c279cc5b06d9124e24f85b485a70b4c1ffc0cd109d0b4e18f853d07fe10a4163808b03c205dc10f86250c7e064425882cf18ae0fcc1694429800e033444b43ff819a235a18fc007019a257c46b8897080e0b4e0f080a10c650b260bb825985be02845c3422185921c0c65183fe81db106c0768114843f0b1c63c8ce283f734e40c6416782ce2f4a0facacd1572059c56b419787da0f8c1cd4137883a310a089c0a10165019661680b6800f0334003403d807a2ea437a8ae6807b044c0ae8169172d001e01e8065000e07c409b4143829e2d2209bc17b098a0b9c09b403d800e00f4032828301fe213c0cb808d0285065e26282cd0a05050e46b8925027234840bc87a70f5616ec1668227043e050c0cb861519922aac59a8bbf00e605a44a184991695050e46b892502720b6c4ae817903f500f60328007098a235c1418925027203ec0bc82cd007a11cc204894d0c2a2f445c1838d17ad00f646b8283124a04e407d8179059a14f4113894d034e326c01e861517a22e0c1c58bcc80cb050c00385bb019a08840fa81f904c230ec03241f5828607c400382cd098a140c06680070286348411087a70f5607740fa8635083a31b424284d5177d07d6492895d11ae0b6c09c81f484430b8c1738d2112ba235c16981dd124a04e40fdc2eb03eb25842a48492828703343d387ab0286001c2dd831f03f605ec1108259014607d40eb422182860c7c0bd80070b760b3461d8221098a069218fc2e7028509461588221034905162dd8635013610742428706828705140bc8007019a235c0a18535124a04e45e582791a4225720a2c2e3028908760548adc82f307bc0f288d6828b0ab400382cd098a34840d281a90256033404a88d7124a257400b81e5027209e40a08bca826f16ec6684113957605445654107859a14ec263850281a302340834007800e0b9c06841118596319206fc16b02de05545ed40d1800e0bac12880cd0222033446b81e501a204dc4b0800704a20b8c4928cd901bd034606680d104a2044610e896081a303440ee80cd12c2235c00382d305c6044c0888925027202842498b7504822dba068c0cd000e0b8c089892511ae079409c80a116e5009e1bf85590a4e3442003c00701a2009c066896101a2087412840d1800e03442de8429000e034426e800702f20514068817b1a2e176a068c0cd12c21e9c3d5800704a20c7c068849c863f03344b0814502f21e9c3d5800702f609440fa8d01091a120c2f185b312b90876144849c82f303343d587a7000e05140fa8c44828b07c4003c0cd028a001c46b81e50c61001e06688d7028a001c12882050512127410e894300e603fc141892503ca04e45654145800e03340bc814389e6050c032c1f911ae079409b814500c2019432f826512c2151c18f414583f2051424685ac8287235c0f2814316da120c050867082f303340bc8535124905e606688d70272001c0f28bcb04f2257416d87a70f560b34365854702f233246588c5d0b111b2e5ec8635048225845c6854d01ca25520bcc0cd11ae07943d387ab04a207f40bc85a308fe2f5c2e286a317a905e65e58bd302f208842da46b38d1a26bc0b689b88ce32ac43388b768d1b26b45198171147913ce66c805b03f213ca338c17116f505ce5198a1902b226b2003c0cd03ba05cc003863185061856492828912ba039c4aa854b11ae249416d8137029216262498960800f05cc141817304a2033410288d7124a04e430a895d01fe162403989430bc6001a2c4cad50b3a16242ca85e315ae2b6c56c800708fe32ca30ac28902e515562468d248a6b07e413044f3828a1234079826482e7033446b81dd02e607e4071826104ca04dc2a3848d0c62258418fc2df092505ce06688d703ba249409c82db02e605245b689610bbe25542a6849282e7033446b892503ba05cc0668139063e2584066825101bf213c16582db01be124c323854d0c0e255461c80e50182040224ec5e312b90c7e06687a70f56094410285d3000e250c0398acd04f234ac4ae4173819a) (q (ReplayFast.packedGroup 6 0x17042df84470b2a1f6219bc3ed07c60e641f4831507722a7c5328a8d03860032135c5bf0b7608b40cb853e836b0d744e9417380d606d427b84f100da09ac241847f092e0cdc51f8173148a277412d8a42866f11fc241815502d628ac5188a1b13ba096c517426b88ba015c2e085bf0b7616f408e84470f921f342f38798836b1174275806b00ae17042df85bb023a13dc52084f1153a05540b58a2d14aa120c6598447154617143e4406b89e206d403589ba836b117418a85c1056a16fc1f482af05660fb401a834d09d619e403c805900b6076c58f84f708fe125c1e1826b01fe06d450c8a45127a28ca0e1c3890b0a0ea44c0406b9362117402b85c10b7e0f8c2dd85bd023a13dc27589bd06ba26940e18337138211fc223858b045a01ac2d18bc50a7d162e2dd89bf0e061f2424f88090b2a26da19bc9b100ae0f8c2dd85bd07da175419b85d9044e0e844d389bf0e060e3c4c74337935a16f44d7858b05de252424f896480af0c9419b8057008e34224eec5d50b7616f42c085c5092e268a02bc2af158e015c1f483af80b204520dac2af056609ac0da89ff02a6280a0dac1b513ba054c4ef41b59a1e286c5188a2d075e09040da88c69a1f0d9c0a98a54958f0c945634337864a0cdc5738d0e9a370ad4154812f026a11840d443379a36120419b8a63064a011a68dc337064a05740238cbf1439345e27a8a349a1f0cdc192804713610cde6878337064a0ccc57389b69a1f120468789b9064a2b9a240c11d08ba1202190c4ef064134562cc8a4e97cb17042df82fb17c90ca6194824c84b716fc2dd825a9a2729ec2c18a7c84b7089c12d43218b820ad415785bd090e0c840e884e2890317042df82fb0901343e19a8a8a927b08fc2dd85bd0b16249c49d85e71279342668489b714e20cac5304d099a1226c41978a5c9a130c9c19a89b29a0f03cc5054d019492015450d4cfd94460154537458f8b1e16345274cf58b8216fc08e82f908ce111a679c46f08e22882675c44f089a29a202dc05b158d33a66638048991f0ea423b8552988308946534bb78052114c1834427844e109a5b8c23d0ecd2c1662087a695db066c01543b587560f5206ec0dd076904a623d8c8e805f00bc0944aeb862e2c12568cb7105e12b3e575832715d92b065688327159d2afe55f8327158103161958bb68127024c0624ce7962e171458d4ce3989e1082670c1f90506109266fc2e90bb5334604e831506d5333e1618108826304bc098800f086233c2068c40501a1332e1428d1e898f0b44263471185821c42355c5850d5532261638c8899870b744614cb98ace0ee2652c2d905ae0b544674c0d858e042a0e6c0eb03991f4618987c5078a1f02231c28919bd0c4e1e583cf0fa102b62318312815702a405680ab155d024e00b800f01252f96247844682d305a40a78be4830b06142574b1595ee303458a4ca383c22272648c1e703da220260ec949079e254a385c2cd034a1c2c0d446b382ba2862346c6b30d1911ce262847295970fec31946b38d6605ac0b78a5081bf037c5654c15857a042a198c331182a0cac60e4c0d86522c12198c331066e3032624c46109912056624881903ce2052624c1ed03c2209a603cc3317690c2e023830b0b92118c11a4af1811a2152128c2cd04a12b5e56b83cd07a2261256bc999078a263206fc0df15ae055c0b68acc95af037c56b815315e13016632882697a70b346704bb1980a301a5cecc1918420cc45884ae780ba2b1e01a80788cf300d407041f58b7a07e433c416582ca2b9c563815102d207d2573c16502e2056c0fa4ac7957a05745cc4165958e2b9c0a6816503e92b9e5ed814f15e12b1e5d88b9d02b22b1a565cae717962f4c0b88aca95cf3124573815b15b931260ae815917e130b6616895707a2252a621c0e5077530fe04688189877078446a4c3983de07940f58878986f30dc4a783cf128930de1e983d112811bbe16d86ee985b0f341e2894e845f08bc69143b1881a0ec2613c445087a15e200cc019001e035a28ec5250a392b6e2048ada817b02f408a4c25881214a42a746f981861be43ff430f8a2e148212dc4650a8102f615b825b0179091e16a824685430c3c09a84610a05004600882a08a1703fc01e43f19886142c1f84c1784f609fc4ae4509823a1424356c6ad08ca3092263c4c70a1b14b42814203968a2ab40ae8b56817b02f4286820296fb105c0508b7c830f04e413c81870ddd2f562048398956314dc212420982062ac4104810c979b14442694ba981fe0d4a5d2c15116252e1e0fb852085770ae415d88868d4715642b186a28b9705dc16085ca96fb13441b645c7858a171a5bdc2d1184d2de616882b696ef30b4089424784de091a290c2c30a421ffa042c08505f9051617585bd0c6e315c25f81448dc70b6c3714aa185861ffc6248aa096eb1314270850296e707dc10a4b718c221ffa5b7c5670b651bd637a87f896db102460b4521818614825b1c0a702292d2e16a82d912712cf648c85eb12392cd6071865e965b14b426942178186145c10b44818902111a571c86d0bd621a256dc52f09a50a8600780a681db0b8c0764209841a0824150818c95630b045584ad58a0e10ec2ba420b8416063255dc4cb09f52ae616b8c7e9563187c31280330c7e081e14d820703192aae0bd8621034a070e01d8268837f) (ReplayFast.packedGroup 6 0x15c1f185bb07da0e6454c8389191a25b433b867d191631cc12e83b51536282c1148a2902aa28f427a85c515290156035804914c6016c18a802d06a6015c1f185bb07da15fc02f839915322e042cd83890b0a242c5288a9b044a01544fc4049805a016c18a85bf07d216f41f680490afe16642c6805f137e2a9c0ae8147145d017e232826a809311bc016805b00ae017c4d8815d02de287451a84ef09ea299c532804d0d9e322c12e804914d608a4502405f80be11bc035805b005a16fc2dd808900f6070e232822d035b089c0cb854480f701ac02d802d08de017c044844f00ae01ec23084f5089206b44df89a7036b1a1c12641ad82de199c521407b80b60fb41f1839900d600b418a835300ae01ec0d689bf02de290a0d6c1ad026726ec0b78a3e80f7016c237802d00f62a7c33389ba80f7016c1f683e3073201ac016831506a604cc0da807b137d06d602b81ad8b7604f61c485c512d904ce02d83ed07c60e64035831506a6015c2dd84ef026626fc1c4870312d904ce0998aa306ba0d9c4ec867513cd04ce237866681131a344d784f50b0e02243338a5681131194027835d1391017e237806b00b600b402b826d02e2056c0b685a10d1a26c44d5858b00be1194027835d1349017e4d8826d062a0d4c1f183ed073226fc1c486c512d626a411485b0805b016c0358057006a00b4232822d04d63214099808900be06b44f7816d13da13d40cd89fb06ba271202fc05700d6016c016822d08ca09ac642808908de15fc523813d02b605b450e8a350ca2299c02686cf191601241b38a0513c2072402f41ad80ae01ac02d802d045a1194135808908de15fc2278688811315fc53189f9071603cc50583ab0d8a108c332400187520004626402d80b601ac02b83e307da0e640d68a63153200b46838a510b3611541d5866501f227e2016c38908aa0c5402b83e90b760fb407e89f9005a19f46258c7301ee0eec50583ab0cfe022428a8982835b016c02b846f19d606d453481c30092284407b81b500b6015c2378ceb14d2070c0248a1114ae056c0b68a2f148608a427a8651153e06b455141c380ae1a0c30d8c550da600b44fe80fd14ae056c0b685a1145e290c27a8651153e013455141b599d611bc02d80570b3233a40da805b0b3233ac0e180f313fe056c50141c388de016c02b81c301ee03f434489e8838703dc50241b580b61664675846f07da0f8c1cc806b00ae06d40e180490d0a177412a8389071a29ac4f88505191e08ec120822b148e10c4224425587560fa418a83ed077216ac4c041c387d20c5402d83ed07c60e6467581b50772166403581c301ee284c1d485ab0b76265c4c0851907120e3448a822513e1070e02d83ed07c60e6467581b50b3201ac2d8825502da0ca40e1425587d20c541f683b914b2095452341c383862912194c06b00b616c41f4831507da0ee42cc83e3073213d43288337035a2a94533825587521f320d6c03505520acc1b3825501e208cc09a812f0862066c0d689c306ba278212ac2af056609944ed81c919b106d6237805b00ae097c2468229036a0124501816d140219440d68a0f06ce276a0dac05b0b3211bc02b8cc6827b291c532816d1a2d016e02d81b504aa293c549817102b605b44db8a271476123432881ad151e0d9c4f2412998a2108202aca6308aa0fbc514805508f6046417a83e30b7616f41f680c1071e09341d086770c5a322c1948129090a0e9454b8577047604f426884cd131a144c4c743ef8b7e16f424682530ae90ca62df85bd0ae615d41d28253025228a20dac05b00d62a2c549846f08562a445308a8b00ae06d419489f707de26da215c5a504b50fbe11286b902ba05bc5138a3b03e210aa194ca6100ae321454881b501fa27da0dac44f049a315436885930929016e23b806b00ae2a2c530844f00b62824029861b0da61a4202dca6100d62a2c02d8329136e0fbc1f483e307da05740b78a27147615ec27a8431151a013c0da405b88ee01ac18a805714c22a2c527858f089e056c24a8a270d9e322c0298a091a6205c402d89b686532984227847700ae32145488583092a1b443678c5519160ca402989f701e228222c5c9bb09ea26b2224c03f0891161e5298171137509560358a8a82e7161c2c08a9880f70574517406b82e601ac22e805709ee095424f826b038601ec5308a910b1627dc2ec816b149d162e12686771916014c2c58a0880f705cc27b825500d6127c22e826b0386015c1d4825d0d061a1462a8c7302d61f642c28c8d00f6291c2ec89f08fb301ac12a81730a8e13dc24f845d04d6070c0b5825d0d06315402b8a6914ae1f642ec838b13f91f665db84f1066d070e1f683e307320fa418a8547077228d451d81c314851f361c489808b1705540b58a2708b6293a12ac173093e13dc035845d062a0f8c1f6811d04d60e643ec858b04aa13c400642558b820ad42df83e9055e16ec2de83ed08fe15d42b98147088e302427884eb04aa2a3454f81d30f991f6618a85bf07d216f41f68a3514d6051c0aa8a1c8b1712c41f683e308ba09ac1cc84f700d60c542e082b50b7e0fa415785bb0b7a04742c5847f0aea15cc0a38447181213ac12a81d30fb21f34517815514851f6651d8155144d1f361c487d90fba1d5c2cd81e51a5d162e0b983ed07c611741358399023a2a4c55383890932))) (q (ReplayFast.packedGroup 6 0x17640a989f3074229ec126838f0cee01840a3844680c311a423e847f090629e453e8a210946141408c86c880b700b452484f702d628da02aca49090605645104029809e1204531802914a205645148a8b090204745f28465153201a42478a5100ae32341c4859b0cfa31cc33083d48053014c0068481009e00a454b84a314c6114c0a98a99151632341c4867b0cfa1b6437585c50b2a12e410f835d0312081465389d68053013c2408a630052014c006845305f6015c2e085bf023a121c2778447147a119454c8a8b0b8a33042ca851b0cf610b40f586d90971013e029802d009e016c52e8a6700aa13bc4d8816f1469016e027805300ce1244016805b00c229e4524816d0191018602a89bd09de1a3202dc06100aa26f427789ad00d6016a030c153001a112c0168057136629ec0308c550da229c42cc849508da33cc12f8a7c80cf1244029800d005a015c036806700f6054c04440c989de28da044ca7b07c616ec1f68a7106a60e6409e407b805a0222033c04f00a6019c0a9807b154603f45168471019103f61d18253154a11b4064c667151d01ee277806b02de1aca033c04f00a6019c277817114a9019e03684910d19013e029849100ce01ec07e868d00a6019c07e80c900f611ac006804f026631540ab8171148e293c52b839f045a27ba0abc053001a019c06480fd08d601ec027813318aa05c45238c8d149d04ce235844b00ae0474368849502ba05c450d8be508ca345452b404f801a112c02b89af009e1b4424a85a1136d013e4d8800d09621ba41ae89a50336013c6538465136e08144df85a107121c0c10f40fd819201ec235800d00ae03f43688c550266054c0358173136226fc1ae824d134a055c4d3417382a63154006805702ba2874517835d049a271c4f58157833631020a9c5bf0b76070a099c9ad00d61aca07ec00d0896015c24a857f04b603f42c989bf154e05741f78a2e81fb15fc12d849102e5032603d846b001a112c016805714ba28dc4d9808901923154368815d092a28842bf83ef04b6344a064c05706ba272c0cd8427194e29ec112824d13e502260b88a4880f70034016805700aa297451b8a7100f629242d0804d0da23154374835d073e272c4f9819b045a329c53d8205071207fa03dc00d005a015c642806114f631542cc86d1009900d601a83e9055e0384037c3af00f101ae1f483ed183d019e029800d092212c40ee8aba80c300b452e8057190a29ec12680fd13e500360168057001a297453b846109ea28dc2788a7500c226cc01a8135040a05b40ab8a491442097c642822514fa29ec03389f280c313c453a84f502de28da006c11d0902003454a846109ea2f9451e8a2902aa017e02a89b8801b0bec2e085bf023a0034243844708c213bc0308cbf0641003602f84f514ca2a7423584f500aa26ec01480570b8216fc08e858702ba28ac24783a30af61ab411d8253141a2a7c0068a8d075a1aaa02fc11d00be2f942308cbf00c30d0c099405f80b628640ae80550b15016e0ab816f135601561a18ae680a700b408e8a6f09022a040298a8308c2017c5f28a3902ae288a029c05514be00b453784810962014c1ae84fd1399014e0168a6f09022a0402980611495014e0168a6f09022a0402d8a8700a6297c227805700d6288c1d180c90476094c5038a890a0a11b424a86cf19de154c1d68a7e80d700b4537805b150e297c03584811502057407e89b480d71204540847100a6113c02b81b513e9016e0168a6f09022a042df85bb023a11941168be5035a288c0ad8a4a80ab02644e6805b00aa2a0a030c16d02e2056c51c89b50ca2288a02dc5c10b76312202ac35d14bd014e2cc8a7e805b00b403580551502016c543806100a601bc04c89cc80df00b403580551502016c543806106ba2a0a030c0570346118402f8a3902de05b40ab89b51496288c01a825f0892346c544807b13e9014e035802d1506065c016805509fa00b403580551502016c543844f08de015c03089cd033628e40b7816d02ae26d45258a2304be1224544857b0b06281c24a8cc500a5018601680551502170415a82a90b7a021c0d48089144605740ad89b501fe292a02dc46500b628e402f804f032e2a0a02dc16f02da26d46428a4a80ab01ac016805708ba0154116805b13e90156016805708ba01bc2728a8500be0d9c4f185c1062a16fc1f483ed023a2a1c02a848300c233c42238015026a054c66e845b050a2a2450383c30b021fa20a9ca3914960bbc2cb819d0f3101560168a8700de1394542805f147201ac02b82b5055e0f8c1f68a2303a606cc0a98a4b0bb227d41d0838f11be1d5c02a406f805a2a0c035845d00de013c0cbc35d139901be01684ff005a2a0c22e80570b820ad42df82a90b7616f408e847d088e005403784ed147206a40cb8a4b05de1edc3cc87bd0bc6067624f87b0832f01ac01683e30b760fb42ec842713ea0e84543838f028f17143ee408983961224271407b840a019a035c02d14bd017e2e085bb08c20674264405b832e16fc2dd853f0a8a15fc2d185a9040a29fc5448a4b0716000202ac5c10b7e047422e8499088d012624f834e805b016c03580570b7e16ec016804914c626e4025805500be1194116819713f215141c58227020217fc5288a9b02b208a4514405f80aa01ac0248a63005a26e402d831506a6) (q (ReplayFast.packedGroup 6 0x34b2034c0690ffa1ca40608437088a0be401a820501861f5419e80530a8101a639480c100d21f54061803480d7106c621406985f20bfc204839a80cf1c74048873c80af097c1a940538052014c3cc804f05f60be417f849f06a6015c07c839a80af0bec01480530f320be424f835300ae08142e18437088a151407f849280c313bc04d405f8222016e1b68c5b0c3d015e02980290f32014c2db843d003a0be417f803507f2179424f804f0eda1ef434082890086332c207879f0b661e94678878706ee151c1e284210d7e1a942e783b3144a08f452640558a6e32d2029c05305f60be42f98729093e0d4c036811103de02340324053805217cc3e3404f8e361eac014879905f6005417c80210206014c3d8849f06a601b404a808d009e10243db81110c4a183c05880a10ea6179463b87bc809f0f743d5840f07e60bec17f879f00aa0f14027405585f210844e88b670d7e03e431c85ce80a71eac1ee801d002a00842f787b708121e7c1e88095011a17a43de8b950ea6029c0508b22809f1e9407983ba805f17943db402980520c9400e801500f100a617d82f9005200bc02784f700aa014c0b0805680a700a417c82fb005e013c21b843d09ee01540298d09003a005403e805b065605545f1405b85f205545f0405780a600bc17d82f9018a2eea02ac053005e0bec17c8bfb06562ffa029c02f066a0cbc17c82fb009e00a4684801d002a13dc5fc815502c22f7c06d8bb2809f0cc41978339066a303a017c325087a10dc017804f09420152027c02f064a10f421b84a100bd00be02985c3005210dc011801505f201640278af700be13c427b84eb18d22c5c5728b19026a035c22984a3158a2adc0c584b90dba180c017815f04222bbc2d48b1a809f014c17d82f9005210dc00a805509e213dc0278c69026a16a455f8acf00ae0c9c0af8ade80af057c570405585f60be402a8327065a2be2027c05300b2015c014843d086e0bec00e801505f20bfc2788c6909a604d41ee8abf0772013c2d38cf1159e053456040598a5e0162029c02905f6014c02d87f700c2200c02187e515d61f9417d82f9013613ac18b805480c3014c02d87f70ffa0be4014806700c20c9c1968af909e213ac57d8afd0b8a175457f85a31601019e029805b0fee1ff4014805f09e213ac6738b190b46175458e406185f60be45798333160e13c42758b09161617142ea8b0d0b462c3a02dc0530ffa17c43d54053864a10f421b80530942017c1e988090be61ec2029c05305f617942f987bd00861e941e58aea80a71edc2f6881300a60f2c02d40538052017c27b81ef15c900a6014805280bf0bec17c8b1480b7010c3f6405985f20bfc5ea405786261f941e387d480871064021405595e60ccc583405396220bec17c8c1106563062027c2fb05fe32e2014c02905f60be457a8327160500a619a8028809b07c408b404b870e173a021c2fb05fe30aa01ac0070ef100a617d82f9065e302a006c46d0666113c2c68688800b14f46704001801a01ec0008029149629fc0068cf500ae0014540848108fe120c01a4005800200a45258a7f001a33d402b8005150a121c2448485006b29bc67e8c4d151100160008029149600140b68a38800b000401a822d13ea010c0068045040a015c5768601139a2a0c02686d10dda02340024035800200a4525804314fe003467a8045040a015c543844d00962a1401a804d02da016c54140358002015c0068cf5008a081453f8043150e11341548029056608cc24884690da21ba428f85051512122c53786c5140e03c401a404b890e12242428a6f19fa014c5444043800229fc0068cf5008a012c5258227150e16642c28042809716442d08043951211fc5404001801a011c006804f0002017c0228227068e019a000c00d00b20cec02180550096017c0068045009e08b467a8057049208141c0817102b6269c4d989ab000212344e04059809e003402280570b7616f40d7853700c1010e006804307d20abc1a4867900dd0156006804500ae0f8c2dd85bd07da01541a481af0df6018202ac04b001a0114027822719ea119c08e805900aa12045f28069137101564d9805514e90166025800d008a013c113822d19ea16fc15485bb056601640d7822f068e01ac3578a2880d705644dc40598096017c0068045009e08b467a820500ae0e0429b8059068e27e44dc800115361234034c1591451016602b85bb0b7a0182025c05f001a0114027822719ea015c02c89af00962944240847f09060d1c02a8a591a0206bc1c085fe80b3017c0068045009e089c67a84690086015c1a48ae700f206bc524805907021b14501404b801a0114027822708ce04744d7804b14922f94034404b809e00340228227135e017c02b804b00d629642ff807b87020922035c04f001a01141138cf5091a01a60ae8a1a80cf167c2ce8a5080bf013c0068045044e293c02f804680c325d44be85e512f5017e1a48347136e05c4545404f801a119c1f183ed009e0034124800d008a0aa4159842480b7180451c40538a0a335464a851e809f11241ce8248805300340148248806b0d54023402d8a6e16d2014c00d08ce010c1f183ed187900360168053009e0034014805f14e900a624089b3069a00d2006c04f00a6003401680570b8216fc1f185bb07da04740148a5d14ea0bcc229845d00b6) (ReplayFast.packedGroup 6 0xa24119c2330ed108b62f9876082470b9409141f584ea2c142f987908247158409141cb824e07ea0b2c27b19f503d60488d3b1769029e0e5811f023a0bac20e809b014e04542768d0b01ea05920e5c013012f025c37a407783ea01dc3d34097839608f43dc4023823e04740118097045900fe015803f0679096e6328872849b156c1008264848f10242978adb098212ec2a785ab054a125c1be8048847f126c43e422b83e21882023c5370926011a0e4cca9050e158426a84d902d616ba0c5c1c90a5e062a114c2db0451025e0ee809681b7000406d41ff881207fa002c2cf000908261638208830f0b6c0c3422983c62f72112c2b9048d081e1478206841b104c6764193811e064a0dbc2db036d074e1448ab082c30a1c5b7414585a205120a5c419035a0d6a091c123023e0932090c5bb16f1025e08f811d0046052c0b08acc80fb047c09081d280730b4403e401f84de3222009c01305a2048408e84c505a606aa009c013003e025c01c41db81f60e6a0a1c1e101422b2a01cc22b007208a40f98c77041a08940f982e703ba047c09083f7028613bc0ed809d0c6608fc38b4143823e04745578143001108ae11481dd000e1d0c3ba808f0f4e1c945da86250c7e0b04093827b031a0a5c644420d8e6e17b43a440f38586319201cc229044a03fc07c803901e6047c091811d03e6327c10f8b47167205445af84f70419087e10f876904ea1d9a114c25b045203fc112811f023a08aa01cc123023a00e2114c25b044a08a212dc1ef03d61cda112c08d04490956285802084a70a1c45141d385d2074a126c28704c508ce119877481df03bc1df424986ee01ba121c2d50e0e32ba120c61f176908fe2f6872e83a713740e9423d8bca1eca119c5f30ef5072e2f985ed101d01de0e587f30be21fe203ac23300ee01d45c74077848601dc5e5423397ee01dc5c94229823e04745a28aad029e2cda03cc07904522f5c0a78ae8845f008c116cadd029e2f2a106c11f023a00245a48b5d16660834595422b966e2d140a68b4c841b08345b8422982c2052c56c40a78036007c63b80a6844f07dc5504225811e1c5210fc27104f61e0a0ffc52f186901f60f8807c83eb072c3d985ef0f59072e2f985f5100907262ae855701e22b6a0e1c4bb038631b41ee83e718ae0a9c25741c385460ab462b81b587c212ba0d9c15f18f502be2b681a2815709bc5c340a9815202ac55980af1641028e047808d104102560078588802f075c36580a2801f005c0078094808f0154023846280b7016c63241af83ce044a058c60f0c321814058835f06d601b41808c46835b15b42b480488323022c0c88bbc834710642a8406f8802030c0374077848208f45ec4075972608fc5c6402580ee01d4012419d8a9e0f741ad863702ad065e1688b7b098e315c25f8048831f129c243804883172db456d82a5054632042ed84d901e105ce2b08c7c82df15e40fa8572810312a404082fc802b00545e9416d802a30920b5c0150a39059e00a86a2819b005406640a3802a028a0b1c01518b1057e00a856a82b3005437e4157802a31720aac0150dad046600a856481e300545e04067802a2efa02ec0150a51016600a845e809300542234025802a009201ac4190abe1542014c05d08e90076093818e802b00d401480150092019c00e8059101900762f6801c80cf005403340498bea0072014c01d006a005407885ed006a0124014801d0e661fc43f08053857a0f142108cbd0d8100be17180e305060d0200ec01d002a1ef200ec02f0e361e7c20085d3006a0074033841101e21e941e284210d82181c3ff80531a421db200ac015013500be01a802f00b2007600e8118826b0b9463640218cb200840af816302962f6a010c021029a059a024c411081a1fc200ac0150069008e5cc8ba102aa2af2010cbcb02a22fc200ac015026a00742f680490231005609a802309d2007400a802100ce1ef4262874d012e07b40478b528047007409a80150042019c08c8c6915b61ccc04a878100461f8404680c3165504d627784e709d60074033811918d22b6c0338119004610dc00a802106e602540ab8135034e056438d879f0eda1cec04680c303d62c9a0acc5ed0e661f843c0808d018609ec594415781fe308a08cc1190f7a17a43d841198bda17d440640c983d6049c59b4067805e204c2f987bc805f17b401740538e362ed439d404f881e1082021cce30ffd00a61fd83f50e41007608c8043009e00740108c77014e342c064802900a61f2402c871d057a1f441fb87c50f82103421086c10c0e042c3ff80671a421dba0a9c6190d85051e18b836881130ba404441198c6a046407280e3184d04f62658368826f0bac0ec41338c0a1b0c210404985f60be401480490f3103f60a78008809f013c07e4119803a008420e82eb18ee2d8a08bc0a106d9042617180e3068103f62de813681e30bec17f806a81af0b442628502818b0b44373406985ae0bc201ac069006901be3ff86f3072901a639482c300d2101408486070cd61eac062827b0f560bc40ee87ab00de110c21e8437002a111401081e718fe1d743a3817b05a2131404a81a88193127c61140c585ae0b643ae8c77100501be3d5806f0ff9008e011801505f20bfc06b852f17a9022626e81d680fb1314629407b859e08ca03ccbab173e0554564406f80a6))))) (q (q (q (ReplayFast.packedGroup 6 0x141e2823c8483067411e81f502e61cd211ec73f02e7131c03c40dd833a05cc0ef80dd0ee506762dd842918d20b3c29883df07ba130425d819d00ce0aac287855109b201420efc00503be1f3c3b883cb051214c424987be83bf00141e283cf0ee61f0c144870882e7084400283fb02e61f3c3ff81f50c460f3c35087c304c61444249826d19f505ce10882bd000a03741e583c50f7e127c0b9878904de08f4303866b05e2077c63b8754847b00145de821081bb0844120800505ee0bd406e41f5800a08443ff80c30c461a8411e418f800a1f7c3f783c503ea063c3a541f584220bdc06b8d210a2201bc3bf418f842200141fd82f301222ed431286230c321a841b2823d0962030c634877e828b00142f685f304220fec179818f1022102456d80c509621d2c04881451769063e08f80050be6084415e81190f2609d4023877d03ee18d42a38c770ec6078c4ce40478512011a0a2c18f0c4903760fa8634810304dc3ef881115b6004c26084bb003f158c2ac801a800b007c04087f50f52001440085b90422040c17982f70bce1fec20285cf0c3e1a2c34f80dd0eee31a469084b10e8a03d6048836481bb084420280dd0e8a031406b84090a22098c3e940dd8422101417980910dc20d943e980bb89622b6a040c7a9000a17ac400401f800a105c40040058f5203743fd8211000a1fd40e786350f1a155c2ae82d518ee01e4028875b098e31a43a2877703be007a002c0050fa602ec3f1821105ee0f2400381970eed001606e87fb000a047c3fa400581ba1fec20480050a220bac20e80dd0ff61ea4108814509a631b43a284b109ba03d43ad40058f5215fc06e87fb081202ec2de8211000a03143a2841d18ee18d404d875b0882121421a81df00460334269808109d202445ac400581ba1fec002840901761f8c20982f504ce316c071809b0cbe132c04e837084cf19a406e87fb18ee05143ad8ab90e89001613e82770eee00143c640bb84ce10641ad81a305460ba43d4875b04d6135405d426b81ba1fec281821101ba1fec25880f501ae1d1205dc0bb0fa6084413387a904ae1e340d180dd0ff61444055877709b2012205dc26708320d6c15181a301ba1fec1bd840917ce136405d42678ae21e342af87f50ada03743fd821105e6099c3e9840104d6135407882730eee0b3c08380490e8a140c16384b101220d94354869284e7084420082c303ee145c13980c30c12098a154c1f704e60c3a135c2670fa6106406e87fb0f5215c43c685690ada084463682a300a2070c28180f10a2214ec055877684cf15a42b680dd0ff6102402884d30046099626a81c281bb0bac20e87a90be20d6c63687f50a8e157c26587e30422101c2db810305ee0bd420985d101ba181406c862f06e1037610884070b6e040c17b82f501b9098e10882f305ee030c1cb42118e4e084439585f50e31084610882650e460f1438f82630e5a17cc38c42658e3217b409b873084c71c642f6811f0e61097e3d783d10f39097612e87e707a21f3a12ec3cd078a1f5a123c7a3078a1e7211ec2f305ee0fd41c940af89b202ba11cc4d90069084610887270e461c642f685f50e6204dc395423585d6177a116c40f06d508461088718825304a41d84211842208b43938233881a026c265813284230844393422d87ee1c9a0d6c2f305ee0fd40d6413385ea04cc1b442238be617b4408421f8426049c3a542118bda1cc203dc28500f507d63528547076106ce17b82f503650726291805c8377122c11c41b981421b7a0d9c1570d4d06b618c8392832f145c037418183f206020c7c61906c9062e2b883be82db106c3784029891600a20b5c40f09e619a20b1c22302c617cc2fa85ed1345058e111816312c617a44b3416783ca236a0b1c5e50bde259203dc1f900f5057e0bd81f109c1056616d813903ca06ea0abc2f70b99055644085ed10f105360bb81e10939052e20286328247001c48640138026091a08fc01303150476009814a8233004c0e440fb802606ca012c013004903de009818e81e3004c0d640ef8026065a066c01307e102ee009816c814f004c0b540978026059a03ec013019901e6009816280ef004c0af407580260562033c01302ad0176009815480b3004c08c4051802603c2024c01300cd008e009805c8043004c02c401b8092004e009801b0042078c011822d0eb1008600d80210047029c03e8096804307943a8401b80ea025c03b802300a2006c21f80a7023e0474010849f18e2157c077402380ea10fc00d8c61014e047c08e802100f2008c03b80970246127c0fa8797062e1e82011c051014e03e40114079814e047c08e8ba3179e05345f5407581f60146053811f023a014403b8097024618d403a80f70b4e00f203ac0a7023e047401085a3046a087c5d0821117090146028811d023e029c12a4051814e047c08e8051174e2f440a7814d15ca03fc5f74051814e047c08e805116fe2e0c0a7814d156a03fc5c24051814e047403c8b8900ea014412e8baa80a302ec2ca80510b4e01da028c11d014e047c5cb805108a22eb423c8505037101d608e80a7174201d411a8bab041e08ca03cc07900ea084608e8235047a08441194075814e047c03b85a304ce01d43c187910be61e2a11ec0a7023e2f5c0a68bf480f3029c08f811d01fe08f403c825d8b5201da11ec21100ee) (q (ReplayFast.packedGroup 6 0x40c2078c65011a0344149804b190d09ae04e85de84d30dec601426787f20fec429426387f60fd442540e9877a0ee4074845684bf254c48487ff10a908ae16882e70072070c11585de84a324844c687ff10e106ee072841b195a06ec1dd410f821e0efa115c03b192d088e48480f310a9082e1378226810b12ac042411d85d612f4261811c83030a140c041c587be07120ffc269008a0d4a0fac1ef03ca23720efc0a111b9075616f8cc28387131411541b98a8e1bba0c7c27d18f20c3c3038295186104ce1688b6c81df03bc4aa80f510c2023437b86250c1e06bc473813318ee2652099c861011a1bdc312860f035e239c003891305b204bc0b288a6825f0b44262815f01ad048626e81c3172a0f7462f855d0aae082c0288b2c81df04840ef8099044617b42fa83f701ea03bc63b88671156266408186f703da103c32b86250c0e18a4258860f0c321b0456d80b7190e10844c28303070625cc635849f053227540b88c8881df048411185ed0bea04bc09980ef10ce22ac47680a1029504ce431813311d103be04d84cb01ea088c2fa85ed03fe048409781df07ee067405c807901de063c24d81d5182a06e20eac6070cd607d417841b9903620a40bb840f0371048611185ed0bea048407a40db81b60752033c4c700cd048606b84c505a207fc0f8817b05ce0484128815e83ff097c43381ff11da02345bb86f684bf18d404d85070996136426a801b009214b4077886311d2097620782478142016a111c84d011a040c1fb80f50446256c2a185b90bd2255c1238895177a187c31286070c321b042108657190e173c258838315b6252a123c2d1098a035c690890102be03cc46a82418c3e08f662d8b7c844731dc04d88d50996136426a840f0286028444a805b01ae0b0c0248900843f0fdc1e783030842054c1b0420b80ce337a094c63b05720b5c0bb820b0b9503be15e82b9106d01f626380ef16f601f42ae8cde81eb04a407a81ef12b104be097822283ff256c0f388ec825303d410f823d18ee04a40ff423d82522552111c87b03ce225210fc21f03ce17cc473421f83ca2352108c40f0596334c02d41998c4a183c0d7413b8586042a07ac1991326256409d8c7701e905be62786f6827706644ac8199132603d40cc8993027617d44cb413b8332219415e899307f623ac16b857f0136073c26586351266103c05085470402245c137822502de0bc421086690cd619bc3228c5b0c0e183c0df836f0ffe02d409d832f0d89080603c849b051234320fac26d0b690736181835e833307340cc81f518ee07fa0fac1cd0332239c0fa81ff8bce26520fac00712260b5c15f85f10c6a26442a38561014224bc1378cb6831f0b5c0c741cd8be606664aa8129039906560ca8199056d077e047808d1035073646a884d011a02840d941c180ee18d2002c005085d06f6312860f011a06ba0d9cc2f18cd06b61a7848b19b5063e16a88c6825331dc094416f85ae1afc36386450ce606f40e0415783ce0b5c0bb82ed18fd05460fb86ee828b18540b74133828622a2097c1ed187504a62f285f312b503d62f6899a807f04bc366803e81bb122c07a40c186fe006a040c09d1a3101ee20c837b081216ec2698c570a720a8c08e8bc918d9001603d8005010203043d785e90f76103c06e8c6d0bb610642a387a3079a04a206ec0c100f600143d785e90f7617bc3da821109b2135406e84090292031425886570e71037603d80050182132c12f8005081e08441fd81328183020403d800504220fec08182f705ea17d42f985ed100e202c20780c101ba132c26e83690ebe1a5c34e82d70b9a193414f81450bbe02740f381c08293102401184d2828b18d426a84d9000a01ec17a825d01ea10240118a6d09ce134a06ec00500f617d42f6809b10150306002807b0bea02042f6880b081e08441fd8133099631b42ed84190a8e04a43f3408180f6001404085f50bda0bac405408180f600143d785e905d61eea03dc0dd0102084400283fb02060bdc3dd85b9082217942e787b50c3e05143d180c10f3a091c03d81b30a9a1e12060c211081203145da873880f7084400283fb05ee040c2e7869f0c3e0bcc0d687ff072203043b5851100f50516108800507f60bdc08185cf0c3e0514108800507f618ac0ff876b0182333a0a2c79d0ffe08cc3b54129842200141fd82f705ea04a206ec005081e037411d8211000a0fec08182f5026e18d404d8c7700f215742658149093603d40a281570d2e0da20a2c2f305ea296c5398467143e054450a40f598c20c8c031865e81bb02040e78784817315842a483e5014a32ac65484d909aa0144596801a814b08046144081800a17cc2f6808105aa029411181cf0f25029616a82d70532029416a82d7039e31dc3a740a5842200141fd810305e60bdc3b28795014a1fbc0c7840d08122b6c2e780c509621a2c07a874a814b03b4052816101720732040c0050bda084415e85f307f6040c17b80dd010205140ef82330efe07d43ff80c3083e0f3c30f86230f96173c30b86a1093e0a7413181610a221e5406b826f043d08ce0138c690a620a2402885630b5d077e09b80dc828b001409b822281bb00142f9821107f6051406e82230fb61fac1e2823281bb051400285ed04220fec0c780dd0482077c11e87cf0e821ffc06b86230a221a84131423d8482) (ReplayFast.packedGroup 6 0x23f405082750272078c0df828f01e2192215ac5ed0be6248a0fec1fd05690b4e050804f0a4e1afa0fec5f30bda0b340db840d0006080411583fb057a074c4c783c519c6096a0e9c2890a6e074c67085af0b6a07f424b857c856b0ad42f98889028620f215ac20105690ade6948078856b17b412881430455055e2658156852331dc0b140df8d6a037a080c2870201032e31f80ca81572c44055829085672c4c5ce832d16050ac668180ac855f2b8c42742938bfa07320a4c409018904a61328635013612140a4401f89761304028801f046d008e13280fb004504163038c0d020a0f5c0944281982e0a0448c41478ce21a640a3402184ca317c5ca83dd004103c632d86ee80ef16e4202810306ee173434b836c804709940a48023098201dc02840af815e03c210bc2bd05250716161821680fb0efc0e280f718ad019e174807d07ba2e2c1ad84df00cd01de03b868e832f0ddc1e48196853b104c5cd41cd87fa07320a3c413028d075e2658c4503ae13ec24b8344845307bc68e41e3845219a416b81e31a390a6605084130dbd0a4e3ff827b069507ee04881fb17690a466098c21066a2c4a07dc43109b203ea142cd2104630b3c2988c69050a07e41184107820e2152146c4dd1952341213bc0d704ca18d404d8485009109ce14d821280272b6c00984c10976016212fc5230b550946128889d0be622d2128c5ed0bca226a11bc37f185108b60f5801c8457088c2f9887281d708ac075889c845717b42f488988447214c2f28854830b061442a41d590aa17d443841c382060c445dc414b83da052a095c2b9025506f616881c2825f348409741b7800603ba052c55b0149005e173801683230b1c0c841af87f61082078c265059e06bc02483df0a06130402880f11a2106be16780490a9d068e4a485e5128d066649585e51251062e49485ef124d06165da889c82cf059c46d4181811e078408941678bca23720afc9530bca25420acc8530bde214208ec8d90bd2237208dc1431131041e2f4885081d717d445940e7811e21e206acca311b903461ac8184812f315c28184090875018e1e080e701d6062a013c0a70b5500562da834f06aa00dc05640038006009c0318015098a035c06281070c5614ac1f9806b01a2035404b40d18bd221544a983d1081e012e21086bf0d82181c2fe804a812f21444a7896511b210445be86970c0a2f1c30386c301a20e1421040158006018c0b18419172a027c050840f0b7a009c04d8635023a132c00a811b03ba0a4414686de80df06dc0ac4063804e000c2fa85ed00c6035c083852b00d621c437b808d0c4a183c0d7822b11ed01ae13280f1003613640d140638be617d40b1886f08322e5437b808d033223d2013c02705a2131406b815f012e009c0018063098a035c28880c5081201bc1ef82d102ce03b400882a100d60c6c64e40638006009c06b80c5081210cc1ef84c505a2018a037cc37030217a442a89531212252403783d9006506064828851129e25944a284110065059e56a8cac812f009c06b84c505a2057c00185f50bda009c06b80c5081210cc1ef84c505a2018c4388251037a23da031c635046a03c42328c9d00c601aa013c00302c610645ca8257004e025c04f80a10256334c08d412b858a0b0c429411b881e046c2f7805b10a5046e02d8850813f236c2f788d8812f24142f78906804f17d42f9893b123e23d416a826f0572079c17886690136316c265840f022d000e0018027012e104406283e107ba0f7c690812f098e13140728cad18060eec2a3801f03aa0c540bf84af09961b9204bc003098e035c291812b1a4204bc09983f70b86009c2bf818915e217dc12f895311ba1c4c30f8625046e316c30c81df081e0db46438363099a0c1425c4043814206fa019c3fb079e010a014c7050b8d000e0018029004e1794429808d012e236c5be81670d3a184c089402980060fdc013813712ce2bc442a80db0b6e103c081861f0c4a181c2e786190d82321c21083830052254a001c3f7004e04dc0c4812d030216e42f2841110a6040c16180f3011a187c312860718b6173c30c86c116fa0dd464383630842114c1c18c0312520b740fb8033094a12e436a86db023631d4001809f060e0c9c116418187ee259c1118af110aa16dc207861f0c4a181c314810307b6316c30c86c1190e10841c1895301ca05b418a822d013a34640ef412d9212179448340ab86720ccc57a4027804e131c06b8523025603141f083dd07be1444690812f098a04cc2f680e5195a300c1dd801f062a05fc25784cb025a0ae4207818104e602ac12388ce84e7091c472418185723294418884703ce028413782f10c4e08b2096c8c1107e103c05082bd00b504ae11c82650035043e24f80b0804f17cc09b85ed07ee043c01388730dee0234312860f0c3206bc1b188f90962071c06a410f8bda04dc2f9840f07ee248c15c887304b6023431286070c3219ac3608c870842043c4c7837b180624fc16a826f19ad043e1c48303015625fc49f849f02c1036e42a896715e2319a06ac05d0099025e01381c700ba07c41738181009a177c62280970746043a02ac95307a22592026c1f102f60b3402681a50e1613ec007812b01b50056166823505d615a42b680110e16326c158812d002900a61bd80d500aa0a240728cad02da00a4080404b87f6))) (q (ReplayFast.packedGroup 6 0x30401a85f500a603bc04d8635090a15a4028807b04ba08d40db809d09960b5c0f380798bc202cc305860d0c8a181c06d813b103d014e04d84cb0c6a12142a3803518ee03042fa83a50af2141c06b8079119621fc0f68052810b121420e82650b7a102409480cd19f2139c042818a812f035c2628507012e15e2060c035003e03bc20680b9023e05cc09086350136151c26580791872014c43b88c504562092029c2250a6a014a03cc40d05720b5c0f380a100a601e40bb829880f3016c40b405384de05ac0484035806a31dc04d80530996103c05080f10256016a031c2b904f6335a021c1e700d100d60218003175e157c0318035187207cc1028078806b00d426a82390832127c24d80c101d101e62d586cd04a9010e0e7812b01ea103463b8635013603742a384cb02160f2c1e280d900f2010c123884080f301e424d88d111a6061c1848ba88087076409c81e50cba192c02140d98136132c31a8547025617cc06c8845048e233206cc2d504f607bc17882250cd203642fd865f03b2027402d882e82170fdc095810b08421afc36085fb0c0e30140ec8c6510810766138815082170fdc09585f308421b04303810b18ca2112085c27b0d8e19cc0f7809080d30ae413d806881230ae437f406b858e0fdc048810b0c4a1864314810300d505960f48165024e0a5c0ac406b80de07ec635401f8472076415582a30402007c286806a84570f140374195824e07dc138819484470f14124421192a617a44a7412d856a04b20cbc8d3032e00ba06ec0dd0c6906be0d7882083f70e0c643402185a2131404b802081d3157c074803480930b442628265018a140c27f850107ba116426c80490036138428382ad06b5027e1fa809e832b0b0c37c4159858e07ea078c0f102b1035664880d4800300040ca40fb887203ea100c559046d07f601788ba831f0af40c741f985a22dd20e6c2c1024e07320e9c273031907361388b72835f049c41f41a3976a224c3ff88828317342c0544187847e01e20b7cb9118020eac5fe4167839a21620afc2930d81051e45283c51155051644983c51129047644983d11131046e27a850281cf057c2f980e6805b127c0164111834617cc2f6897e80df01bc0d74109845617b411140e78bda263a06dc1e11941031e42883d11095027e1e78420810705bc0b34053813e17d40a2402f805e014c45b808311ba036c06385e51a42236a063c0db0512020c46e887901ce209c2f28bb511b618942988c690c56186425888d30926031c46840db823a020e100882711b2020c0db840d079a06bc3608607022209dc46d40838106027a037cc4f177900be017806f00a6000c06d81b7081a026c265883307f6046c48283cd0211046e017805300de000c06d80a1106605cc108890681b7242409689010096150c09988ff10660f140d780af847a1afa037c02f00a6220c0a18832809724242f48904805f014c02580af01de036c13b8201005e01bc1e6811a80df09dc0a3815907f6062c050804f0a9601bc35f414784ee046e428896301420842017c1f90506038c01782610aaa197a06dc0530096080404180da815f04dc00180af01b7056408d85ef01b5042608b8695009d036e42981431135012e02980db03fa0fec0a389650212000c0db8543079a058c239804b12a501be2fd864503ca09e40378186828f07f41fd81030b7210440848003036e058c2f48473129e30b41bb869b035d04260fe814301d5036e02981fd0212051c00182cd036e074c4a983c51a420fec02786c10c0e036a0a3c1fd02862272084c05303fa0b7c20885e5051e03bc0a382cd021234840e9892902be153426883c50bae0edc0d74147851e03bc2f2828909a2050c44d85310462124c446814711210a3e0018233028609420fec1070512088c298862b18d2124c4258d2110920c2c40c8099102a0c0c0478b4f09ea2d920c8c3c5079625020b7c5ed0be623e20a2c5f311e9014e0a2805302de17d445e416f828a014c2f685f50be623dc47a82770105051602981450bda17d4490809b032220ea0a2c1fd00a6051400181b7081a17b4315827703aa2b5c0b781ae828b07f402985ed051e020e31a809b05d602641678265015e13640a280490106140c6858cf909ce02a2147c0eb0286075213ac5ed10bd09761fd83f510b907f6029816301e2026c0c8c2bd09960972078c5f50be621ba029c19101e2014c690817304e9014e0db8d2100a617b4147405387f6103409981730bda014c488419d99c61bda0c8c0f10322067443a81fd104509d62f688c083fb03c41fd8bbd0c0e1b042f688c1026e047c07788b9078a013a0cec1fd033a17b441841fd846603bc206853105120674249862b18d212c42f6815511c62394045821e832303c40c885ed03fa09d4077828f907e047c04d883509960fdc1474275826e20fa0fec0f1032217b413a80ef07f607f408f809b0996050c442828f878a0b4a13ac13703fb050c4454191851214c42f6862b18d212c40c8823301de103413a885f03fa124c047821f10b1064663484b10c5617b4298828903ce08cc077840d032207f413acc83013507f645284930146078e10f88a0832305dc0c840f181e2078c2f988be82130b3414482e303f204246588cc900b1078e14485ed0be60adc47c40f183fa079c15a809b039e132c31a85470be6) (q (ReplayFast.packedGroup 6 0x674084404f800600bc17381090296041c04e85df01e901360028003025a058c144802f05ce020c16681b702f6071c00f861502120174046804f0099020e002840f02c6000c096804701ce00bc128810900ae02ba027c4b10181012e1e5896e804f000c0134033800620cc2f6883e805b012c2f685f51241009e44585ed1105007e001812d02c60f2c1e28111005a039a002c00318ee00ba001c083004e000c097801f000a103c1fb8081013e17b441086f70c4a181c30c86c11786013c25882e715b622940a380330bbe2284051c09d021d027e1fb840f113a20642dc80f30206187c31286070b9e18643608bc3190e013c258838315b6224a040cc3f0bda028a002c083004e000c0978099019a0fdc06a85ed08220014425808f013e212424f80d901de05844208081011e027c42481eb05ce177c04e80b30162183432985fd039a0e241af4081809e0204361409f82be027a002c0d5019a0fdc001808301b60c9424f8005177a18940458411010100165de86250c32183c30f8c5b082201bc04581030bda16e407781070cae321c3cd85cf096212d42598379074e0da426584cf09f600140ee8c7519ca02da06dc0d5082201bc04585ed019a0fdc041819101de0b9c2ef809d03d601e206ac0cd07ee007c0418027000604bc04c80af03da035442f840f011e025c24f80d901de05844238091010219ba06cc3c506ee013c4e789d10d35025e207816710b217f404b40d5803e020c0018027025e03340b280af87ee21540c28953081e02bc5788625020e3074077849f0103020405840cd8006009c56d84b1011e2f0c3498643045902be42a840f00dd000e013801f015e03ac00181b701ae03142888409018e042c11185ed0bea2632060c3f71786054c0274035806a031a057c01f03d6049c0478189004e081404c80c7177a05940ac86250c460a7c307863f0c2e02dc060803f015e2cda060c3f7006a107c0358210815f0074258812703120814204803f09a60304288826d0e2100d601a8bbc80af16e40354027803e058c057849f004e039c084840f003e0fd40b187ff0c0e1b0421083c501ea06dc0b08251032a015a057c01f004e039c088801f0212103c01940978d82027a02bc1990bda17cc49f40278106007c05782b9019a06dc20681f102f6000c08483fb02c617cc2f6825b011a189430386190d82025c088849f01622f0c643809d09620c0417384fb03a2135c26d800b014e015c01340cd815e007c1288165021102be00f80af0212099c00f8163036e103404181f102f603cc046861f0c4a181c62d86190d82025c088849f1786321c05884b10602027427d84cb09ae136c1738369014e009c0e8831500af015c24940af803e04241288bbd0c4a022c1338163010602bc07a837b081e0b9c2ef809d021e06ea057c01f021209445de86070d82189430c863f0c1e187c2fd8c5b0c52040c1338163081a025c088849f013201bc06689310cae259c25885b909f602bc1ed40cd82c6022c10281dd016e00fc09380c102b22d0418f826d050e0a5c14d815d12ce24a42a68244815f0e9c09e4083803e03340db80af01b2020c09980d70a2203542f688e5044620c206ac8270446234a057c0cd036e103400f80af0bda079c07880c507e6102406a80db10bd03c6057801f02120fec06ac1e701e102be06681b7081a007c06a80d7018a14441f9840901fa047c1e280af0841047e425811d848203ca085c01f01fa17a461688510492084207ec8550446254a06ac01f021203cc30f8c5b16fa259c0fa808d03be06ca066c01f01aa03f42f6883101aa03f42f6801f192205541fd8bb90c0e19ac04888cf01060334009825311ca041c077409184de0242083c40d045503f600f80d502aa209c46e84110b72020c06680dd00d6234a06ecadb0962195a06ac0d50bda037440c8c3901f903760a680d5803e035406e882101fb0fec078c08d01d3028403c40dd803e035410282c101ba023c0bb81810c1a18ec0d7818c81bb05dc160801f01aa0fec5dc808b0395036e1e284210d8e19cc03440cd803e033406cc0d90bd217b446c40d991ba17d447b40cd803e03ac0a180c7820e17b40ea40c180122ce427b81711681025e1e5804e810b0a1c03dc0590b6501e6617813a80a705dc0e140358c0e1b04027401f840a00d40298c77003e026c31a8485010a03bc12b856900a201ec03c88d311b2209c15488c280f3081401a8053010a03bc04d8635090a15a4028807b046a06dc63b809d003e081403c8097023a031c0f08aca812f098c027408598ee007c04d8635074a025c0118409086a031404c8084812f31dc00f809711b2065c4134097812e0e94060409784c60e9463b801f185a103404d84cb0c6a099416880d7098a025c21081c1166a1afc3618465013a0044322860f1936077403081bf01fa02d200fc01f02e6047c077840f0182234c413822b10f10306131840f00f210841e281450286212a03cc6c10d86181c30781a303022062029c2b90bea030463b809b0996014c2078b35013a01e402d882c80f300d40298b35013a09940e080c10bea008c12e825701de026c26582d703ce01e463b80110982026c26582d101ae325c23281ab02ea0a62029c09b0c6a121401a8c77018217d402980ef036e15a411a8051013a01ec12e80cd105a21fc0f68632819b) (ReplayFast.packedGroup 6 0x32c07380dd01aa023420280e481cf039c0f385eb0161039e04885eb0cd6181c0ef40e583ce03a206fc167000e04a40a182b90376285c0c840cb82be17ac0b5408f8142036200fc01f025902060e7829080bf001c079812c809707c4631403f87ba00fc0ba814301fa0b2c1f9808d08163194312860f0096058c5ca80d902f2044a025c0fd00be09a40a282e30596319430f8c5b0c4a02340718115013a0834087813c807f00fc11d80fd0286001c09681f7009605640ce8aa08097017c1f983dd0095017e2098417028a04dc063404b81fa0b2c632861f18b6012c0a28137018e2df406c82e701ca177c668816c809703f41658c650c4a1864307861f0e1a0234003812d0476040c2db83631262012c258810b01b207c45ca817b05ce031c0eb86708097316c37181130362045a01fc163007e051407e808d07ba2e540a18235013a05e40d9403f81fa0f740b18b9501b20284209809b0996017c0a1402b8182057c07a82bf037618446334027800e0644094814318ee030416c8a1700c50076040801d025a03ac67d82d905ae048463b81fc803b009c0258165024e07b4015831f003a0642015c0810096059409382c10c7a18ec01f86170cd6039c01580cb042500ae09381890132023c01540278102012c0b2812703da0b040138191003a18f431d86170cd6037a01fc63b0cd618f430b80810096049c160803f01bf0854065c29518fd00fe31d866b0c8230cc040804b02ca049c16081890132023c06580dd007e2ce414381bb03a9032e0938189007e165459f401d8102012c0b2812703da0b040c48099011e00740c684b1052e0a6c031866b0c9e084c388802b01ce10245e6402b871e0e3459f802b16cd012e07e804b180e1902025c1890096013c047808101fa101406580c302b20b0400e818d063e12c414d814308120b045e68215180e1952065c2c1036e0432040c08f031209b401a8007033a026404082c101be013c02580fd080a04cc065810d164a1894311863f0c2e081c18f82190286144400981590926172409e83031675032e01a808f041e030c5a181590a5e050c065831e826700ac35c86cd0d7a1adc19e81710186056206fc27b01030204003819d006a04b40758103176a1894314860f0326048c380849f024216e42f381290026058409980ef082a33fa040c007033a00d406f812d039e020206fc18903e60264136808f01921af435b80de829b07f413d80d8810309ec090814d03f900b60f28081005907a60f480d905be031a0f4c2d905ae02c20e5c1cb02790796046808f020d078e2dc85b70181078615e80b10242052c0f382d715a1077e37b80f483ab1bdc0c341d380de042a020c1ab032100de01b8040839b05443368068839703340e3c5e7015505a60048169174a2b4a0e1c2b3173a0ce41978c1a83770b541144171965e2ca40b88aa8836f1894311863f0c2e074a082c60703ce0af4081808b195e04140944035800e00d20d7c1a3032106ae07e85e701e9068e07e85f101b9000e00182ae8247000c091419d80061aea0ccc003169505e60018178832f000c67b4195800623c20c8c00310d5062e00188c8830f000c4214185800623ea0c0c003125905d6001892482d7000c49a4167800624da0afc00312710576001896882b3000c4a641558006261a0a9c0031311052e001898a828f000c4b84145800625520a1c00312bd04f600189428277000c4ae41398006221a099c003121d04b600189028257000c48c41298006246a090c0031239047e001888e8223000c457410b8006225a084c0031159041e001881c81fb000c42740f5800621b2078c00310ad03ae001883881cf000c42d40dd800621a206dc0031055036600188d681ab000c47740cd800625da063c00312c1030600189a08177000c4cf40b1800623ca057c003116102ae0018978813f000c4ba409780062382041c003113d020618686b1006e2aba002c059000901fe00189a110da24e448e820b131501be00183fe80d7000c44b861d12bd015e001895d1206145c4a6405583de012a027c003112e049c481404d80060aea025c0030c61011e00189750bd625e201ac0030502257413f89028067000c4a181e711c100be0018943121a09f44ba402d96ca2da41998b6a805301cc0554027858a100c25b8221053600a200fc0031679001e0018006800b038c3314003800a007c013862b000601fc01685ed005e14c46348289046612c424980ef081a00cc04081e3114900ce002802d0bda007c013802f0a620a24249823301de18ac0198275011e025a019c40d020e012c037402f804e00b42fa85ed003e000c03f82e70c5600144c680c701d6041c026814a805b007c013800300fe0014315802d0a6231a4258802f0102227444982890822124c10f8890805f007c013802d18d212c429880050c5600bc42a884b011e10441448493043e2122017c01f004e14c43158005051208cc24980ef0a860644037402d803e009c001807f000a03ac00280c7003e009c315821107ee00d420f805700a9000e001802e804f011c2f68005000600b400f802f025e009c1738033029602742ef80ef020e0374488404d84d603ba023c005000600bc00f802d025e00cc48484110b72009c0358657017623fa00fc00502c6000c096804701ce01341fb8289081e013c12881b7003e)))) (q (q (ReplayFast.packedGroup 6 0xa1c01b4013800e00ec09680fd00be31942028103011a008c30f862500f205ec0f88619013a0d7c0448301018e0b9c2dc84170bbe173c0fc8375007e076c009401b8036012c04680fc8097006c003808d01d609ec0f28017009600340c3809103ee17c433480dd0bf606ac14686350372036a025c08d01d609ec0f280870096018431a807517e6069c1ae804517d1012e075827b007603d416c82f10cd2316c5be80db037a010200dc0070096006c02fc01d0215006e003804b01e609ec0258099002e2d3427a8b6109de026c02f800700ce001400d4067804e12dc037405f800e03cc04c81f3169a00d4002827b00d5012e00380170096008c07e80eb01b6016608985f90085008e0038023025a023c20280788047001c01d80590c1e02cc04e805d00be19ac303802280bf0bc4089814c80bb065c59a81e880b31894011404b802e001c02580b30c1a183c303866f0046015607e80eb00c631dc16c80f48097001c025804d83e205ec04e808903f20102025c09d03e2001c01d801718ca189430780b700da012c0ce821d05ce0132025c017000e00ec63286250c1e02dc0368619080a07c40bd809d01120b8402584eb09ae136c0fc802700aa031c20b85e30276124c053801880ab0b842f885e701760d7c0b0830100160d4a028c4d50381013604c817b0129011e03480d4802f05e400b800703ba01540bd8c77006f07e40b1401783de005a019c5e700fd005e0028143000e03f42038103007e31dc06381e300760b9c0ee805502f6105c0468c650c3e18942e7861906ea0d7c180801907360e6406980cf0a66149402e8016803300140a180fd080e0234003803b18ca189430c835f0206056400980190146177a017c19d044e05d2016c5f1021100a62f38158804b17c40b5401580e60052005cc6f0015008e37b805e802703f40a1814502b216dc201801318cd008601483570029002e005807103a1006e00e80e880330c0c00ac13d024603c400a81ed0032006c0668005001a027c011818f02b9006e00c80f1002a07b40918caf0be2181c04f866b0122060400d82d70e02025a00dc01503da048c0788caf0c0e19ac04881810be2027c20385b70032022c63f82090e0205dc04b40198036072a00ac015019a006400dc005008d006600a80cd010603c400c801b0066048c15c8007000a00bc387401b800e019c010401985ae31dc04b40158b86005416a82d905ae06040558081012d00562f8809f010600540c081cf0099005609185f1013e0ae413781c7051a025c01982f10cd218d42fd854702a1004e14e861e800b170c00682850026131414384bb09820b8c0718005049a014409f8ac303e60052009c287002600642638077018a0f8465d801b092e01ea00cc019004a14b402c8084804b004c02c80c909f10066009805909f200b400c811b09a60a9c0da4019802600941ef80d10872016427c8adb050a0062012c01301a210e402c84f915b60a1462b82a7095e0fac00cc373003203e407180bf004900661b980370032038c080401980320584630403786a602b414380e3006d016603b802d0026126c24b8059003501de29180a507be134a02cc1f305c2060c25783e109a6315c2d485a3054a16b2016c01309fe13ec24f8372802b026402a80148027170c00680b9050a004c24b84ed005a04bc0fc84ad09c500b602a86b7013200560f280f3166e0a1c027827b1699004e00a85c3001a004c14280b90196132c2dd8161050e16d42d9852d01520c7402c8077095a070c01682d1018a0f7417180bd00220382016c0cb0b8600340098015050e16d40b085b3063a132c05c80a900ee070c0368093005901de055815d01e2051c04b8417014201da00ac5c3001a004c065807d050e005203ec5c3001a01f429682870b6901f624385c3001a004c06580df0a02039429180a9003603dc2d981f305a2043403e824f04963322086c2b119b503de2b382b10359039606585010b86003406b85ab00b2135c0f940df8b86003425d80f700b2097a065c5c3001a032c29684ef09ce02a463484eb050e058404284ad03f2038c0778c3903ca02645ab8b4d16622d540ad83ab168a002c5a840cb8b860034064c28709260dca054c52d039101a62f880d8805700342e180f5018e0234015404d838e04f201ec5c302c5003606f8007009a00ec00681dd02f205ec0fc403b807604b415e80ea80770ae416180fc801b001c0068185025a03ac37b86110375003606f804d000e00340f8819d007a00ec0f880db01fa00f40dd81cd0cd2151c62d80fd03e2039431a80ca807b05d40ea818b0c0e19ac034403b811a319431286070c1e19ac0dd803182260362006c0df000e067402684c50062069c006804500762fcc1ae8be88077131416881a902fe069c02281bd0516131c06b82a1002232142d48523015213ec00d8373090e0d4a018c19d098a0b44007803b007206940a0817d006200f406b833f045d00ee168803b0541003626281a7169a01141458b4f098e035c22485a90b4a2c9c5ab8b5b001a2d52026c007021a067402a804d01e602640f2810f01921af435b81310405043e085811f1932041a086c1dd03e631dc003804d033a0074085810703321c3a079c01d0271013602680fd058604b2074c10b015e17ac08440e786020d5a072c12f02e6036c5be80f48197) (q (ReplayFast.packedGroup 5 0x3400380110046001c009800d0006006401781588033004c00685c3000e00440194013800e000c00b80110032006c01a801f0026056406380d900ae1ffc290861f0536191412c40138022001c00b803b0032006c00f803503d2000c17881e10cd6181c009401b800e00440028021003604a4011c1210bce04b2010c14b0052054a00dc0110032000c3ff861f080200140f181e90206005c12980ef042e0ddc06384150b9d00660038003002e004400c801b0242052c3ff821704f6188c14a8617038a2a8405d80050181006e00c80070076000c00b82d90036001401a870e80271ffc009401b8bce009a00cc2e3000e000c008812d02b2031c3ff84170c46185c00c800302b2001c09680c30022031c01d803500ae04ec10d85e3024a013c01c8142802717ac0aa4011800e00240ce800700120034001801102b205d4113812c8023001c00b800918ee00ec00181970e1d00260e780350012000c00780128013026c2658c77011e095c0a28413000e00ec02d80038006107400d8187000e004408380fd039e04d463b81af00a2036c06b81e7001e1194004401b800e03ac008810701fa08ec00681a3051a036c0f380910c6a19a42a385fb03b1004600d80db0022061c00180fd0142073c04d803502ad006e63b8002802308ec00685c301fa0b540f6800701d6024433486450082026c63b84cb1926036a007c01106e500060088001093e001c007803b002e10140468c650c4a183c30c80b706be01b4073400f8002001c07e801d020e003c0e78002801f03ac13d80170022061c048866f0c1e003c03680ff199a2fb40f880da801f127c008878f06ae0e8c0228168800300d400b8011000e00ec00080fd025a017c632808d080a189401180790c1e18640f8809d016e0d7c5f68b5300da0c04145800f01da0d42000c007003a00d400b80110026041c00481a3008a03ac00e8107002e00440c882d1098a00040f88aab17da03fc0104001801a0b8c0c8800301b6016400885c304ca1314024800d01ae03ec5d885090001002600480eb0036000c06d8043014219a433786450c1e02d40a78cd3037d006e01c82908027001c01d8017006e31940468bed16ba181c04c800f033e06840cd866b03e2327402e82f08007010400280028023005c00d801301fe09b4003801d006e041c075803f010e012c06d80430cd2316c5be80f50c6a01842a381cd030e2cd403a856f0ae200440d3807103fd012e00b80070036004c01b801d020e00fc04381bd032231dc0d5403f81d6016406d804d0166183c3378054806f001c00e826d0076023463286070cd60bc40118c7705b202bc0cc817b03e2) (ReplayFast.packedGroup 3 0x24005801102c618ac20480c5001e004c2f5805e80270074084400f8016058c0088409018a02bc315801c8017004413482e301c603bc00b8013003207c40bd800b001e05ba00cc003011a07a400180170032319c312860f0062000c63386070cd6001c2f38063024100660038003000a04a40ca8005023a0302009c013000e00ec001800503c6006c00c808b03a5006e0098003002e001c00280c10222050c0ca8177020a191c12c4019802e319c30f86450032179c06c82c90215006663386070cd6189431f840703d2048406380b1015e0bc410380528027001c0028027002600740574013800e179c02f40118026))) (q (ReplayFast.packedGroup 2 0x178c0a481428027000c002803500be002c006802d04860062002c01d0026000c00b80050286023400d401d80020052009c00b001a004c2f3802a8027004408c8003002e003415f8013000e06743874013803a0b5c16a8c77002500760058198803701946334019804a05d2009c00b0315003e02381948017) (q (ReplayFast.packedGroup 1 0x400b8005006a002c00685c3007a0a442f880190c6a003c09585470399000600980170012000c006808d0002005400d4009800a04ec0088009018e) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22302 : (runProg 6 (evenMask 217) (s22302,get4 s22302 0) p22302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h38 h39 h64 h72 h76 h79 h80 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u39 (R u38 (R u8 Z2034 8) 38) 39)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s22302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4707 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1293 93),Z6248,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2336 45),(R (R Z7660 u40 40) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3326⟩,⟨⟨(R u65 Z227 65),Z5430,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1431 20),(R Z6608 u40 40),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u113 Z2604 113),Z3642⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5602 u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1712,Z6846,Z1712,Z1712⟩,(R (R u120 Z2892 120) u128 128),Z3868⟩,⟨⟨(R u93 Z1082 93),Z5840,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,(R Z7207 u40 40),Z2136,Z2136⟩,(R u64 Z3053 64),Z4468⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5101 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1342,Z6416,Z1342,Z1342⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7797 u40 40) u108 108),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3452⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5472,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1483 29),Z6684,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2678 u84 84),Z3710⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,(R Z6893 u40 40),Z1815,Z1815⟩,Z2972,(R Z4164 u78 78)⟩,⟨⟨Z1137,(R Z5868 u112 112),Z1137,Z1137⟩,⟨Z2187,Z7501,Z2187,Z2187⟩,Z3072,(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5127 u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1370,Z6480,Z1370,Z1370⟩,(R u113 Z2515 113),Z3533⟩,⟨⟨Z459,Z5520,Z459,Z459⟩,⟨(R u29 Z1505 29),Z6797,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 Z2771 120),Z3759⟩,⟨⟨(R Z983 u84 84),(R Z5710 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1850,Z6953,Z1850,Z1850⟩,Z2994,Z4347⟩,⟨⟨Z1172,Z6024,Z1172,Z1172⟩,⟨(R Z2240 u108 108),(R Z7541 u40 40),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u109 (R u93 Z3151 93) 109),Z4564⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5178 u78 78) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,(R Z6544 u108 108),Z1407,Z1407⟩,(R u113 Z2555 113),Z3591⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5546 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1590 93),Z6820,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2831,Z3821⟩,⟨⟨(R u20 Z1001 20),(R (R Z5746 u96 96) u112 112),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R u38 (R Z1947 u37 37) 38) u40 40),Z6987,(R (R u38 (R Z1947 u37 37) 38) u40 40),(R (R u38 (R Z1947 u37 37) 38) u40 40)⟩,Z3032,Z4414⟩,⟨⟨(R u8 Z1204 8),Z6132,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2315 109),(R Z7590 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1310,(R Z6268 u108 108),Z1310,Z1310⟩,⟨(R u109 Z2361 109),Z7725,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3339⟩,⟨⟨(R u8 Z249 8),Z5441,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u76 Z1455 76),(R Z6624 u40 40),(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2614 113),Z3651⟩,⟨⟨(R Z694 u16 16),(R Z5607 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1752,Z6851,Z1752,Z1752⟩,(R u113 Z2928 113),Z3878⟩,⟨⟨Z1095,(R Z5845 u112 112),Z1095,Z1095⟩,⟨Z2150,Z7308,Z2150,Z2150⟩,(R u64 Z3058 64),Z4487⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5109 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,Z6428,Z1349,Z1349⟩,⟨(R u49 Z2493 49),Z7844,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3458⟩,⟨⟨(R u8 Z354 8),Z5496,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1488 93),Z6714,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2713 113),Z3719⟩,⟨⟨Z908,(R Z5661 u96 96),Z908,Z908⟩,⟨Z1821,Z6906,Z1821,Z1821⟩,Z2978,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1145,Z5968,Z1145,Z1145⟩,⟨Z2197,Z7506,Z2197,Z2197⟩,Z3093,(R (R Z4535 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5138 u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1388,Z6500,Z1388,Z1388⟩,Z2522,Z3539⟩,⟨⟨(R Z483 u12 12),(R Z5527 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),Z6803,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2785 u102 102),Z3765⟩,⟨⟨Z988,(R Z5716 u96 96),Z988,Z988⟩,⟨Z1857,(R Z6963 u40 40),Z1857,Z1857⟩,Z3006,Z4366⟩,⟨⟨Z1180,Z6060,Z1180,Z1180⟩,⟨Z2245,Z7559,Z2245,Z2245⟩,(R Z3205 u128 128),Z4584⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5184 u78 78) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,Z6560,Z1411,Z1411⟩,Z2575,Z3614⟩,⟨⟨(R u76 Z547 76),Z5574,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1594 93),Z6826,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 Z2870 120),Z3843⟩,⟨⟨(R u20 Z1005 20),(R Z5769 u112 112),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u40 40),(R (R Z7009 u40 40) u108 108),(R (R u39 (R Z1998 u37 37) 39) u40 40),(R (R u39 (R Z1998 u37 37) 39) u40 40)⟩,Z3037,(R Z4426 u96 96)⟩,⟨⟨(R u20 Z1212 20),Z6172,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2320 109),Z7633,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3270 64),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4731,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,Z6284,Z1327,Z1327⟩,⟨(R u45 Z2385 45),(R (R Z7741 u40 40) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3397⟩,⟨⟨(R u38 Z267 38),(R Z5454 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u29 Z1470 29),(R Z6644 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2628,Z3677⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5637,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1762,(R (R Z6856 u40 40) u108 108),Z1762,Z1762⟩,Z2946,Z3884⟩,⟨⟨Z1119,(R Z5854 u112 112),Z1119,Z1119⟩,⟨Z2157,(R Z7335 u40 40),Z2157,Z2157⟩,Z3062,Z4506⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5114 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1355,Z6444,Z1355,Z1355⟩,(R u113 Z2506 113),Z3505⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5502 u112 112),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u93 Z1493 93),Z6736,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2734,Z3732⟩,⟨⟨(R Z931 u84 84),Z5695,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,Z6920,Z1828,Z1828⟩,Z2985,(R Z4187 u78 78)⟩,⟨⟨Z1152,Z5992,Z1152,Z1152⟩,⟨Z2210,Z7516,Z2210,Z2210⟩,(R Z3102 u108 108),(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5145 u78 78) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1394,Z6512,Z1394,Z1394⟩,(R u49 Z2527 49),Z3566⟩,⟨⟨(R u76 Z499 76),(R Z5532 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1535 93),Z6809,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u39 Z2807 39),Z3794⟩,⟨⟨(R u20 Z993 20),(R Z5736 u96 96),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1866 u108 108),Z6973,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3022,(R Z4378 u96 96)⟩,⟨⟨Z1195,(R Z6075 u108 108),Z1195,Z1195⟩,⟨Z2254,(R Z7571 u108 108),Z2254,Z2254⟩,Z3209,Z4652⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),(R Z5191 u78 78),(R u20 (R u8 Z153 8) 20),(R u20 (R u8 Z153 8) 20)⟩,⟨(R u20 Z1415 20),(R Z6576 u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2579 49),Z3618⟩,⟨⟨(R u76 Z593 76),(R Z5579 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1627 u16 16),Z6833,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u120 Z2878 120),Z3852⟩,⟨⟨(R u20 Z1009 20),(R Z5774 u112 112),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u39 (R Z2003 u37 37) 39),(R Z7087 u40 40),(R u39 (R Z2003 u37 37) 39),(R u39 (R Z2003 u37 37) 39)⟩,Z3044,Z4443⟩,⟨⟨(R u120 Z1231 120),Z6196,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7637,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u64 Z3277 64),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5091 u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1332,Z6404,Z1332,Z1332⟩,⟨(R u109 Z2420 109),(R (R Z7769 u40 40) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3422⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z5461 u96 96),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1476 29),Z6664,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u120 Z2660 120),Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5644 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R Z6865 u108 108),Z1789,Z1789⟩,Z2965,(R (R Z4147 u78 78) u96 96)⟩,⟨⟨Z1132,Z5861,Z1132,Z1132⟩,⟨(R Z2183 u108 108),Z7490,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3066,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5122 u78 78) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,(R Z6464 u40 40),Z1359,Z1359⟩,(R u113 Z2511 113),Z3527⟩,⟨⟨Z406,Z5514,Z406,Z406⟩,⟨(R u29 Z1501 29),Z6793,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2756 u56 56),Z3738⟩,⟨⟨(R u20 Z941 20),(R Z5701 u112 112),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1838,Z6948,Z1838,Z1838⟩,Z2989,(R Z4327 u96 96)⟩,⟨⟨Z1167,Z6008,Z1167,Z1167⟩,⟨(R Z2236 u108 108),(R Z7531 u40 40),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5156 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1401,Z6528,Z1401,Z1401⟩,(R u113 Z2550 113),Z3572⟩,⟨⟨Z512,(R Z5539 u96 96),Z512,Z512⟩,⟨(R u29 Z1557 29),Z6815,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 Z2818 120),Z3813⟩,⟨⟨(R u20 Z997 20),(R Z5741 u96 96),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 Z1917 109),Z6979,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3028,(R Z4402 u112 112)⟩,⟨⟨Z1199,Z6092,Z1199,Z1199⟩,⟨(R u45 Z2302 45),Z7576,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3258 u128 128),Z4664⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5420 u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1422 20),Z6588,(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u49 Z2590 49),Z3633⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5586,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6842,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R u120 Z2887 120) u128 128),Z3856⟩,⟨⟨Z1065,(R Z5782 u112 112),Z1065,Z1065⟩,⟨(R u45 Z2095 45),(R Z7110 u40 40),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3049,(R Z4452 u112 112)⟩,⟨⟨(R u93 Z1281 93),Z6212,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2332 45),Z7643,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3318,(R Z4702 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4708 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1304,Z6252,Z1304,Z1304⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7680,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3328⟩,⟨⟨(R u65 Z232 65),(R Z5432 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1442 76),(R Z6612 u40 40),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2605 113),Z3644⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5603 u96 96) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u38 Z1723 38),(R Z6848 u40 40),(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2893,Z3875⟩,⟨⟨(R u93 Z1083 93),Z5841,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2138,Z7215,Z2138,Z2138⟩,Z3054,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5102 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1344,(R Z6420 u40 40),Z1344,Z1344⟩,⟨(R u49 Z2490 49),(R Z7810 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩,⟨⟨(R u79 Z340 79),(R Z5489 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1484 93),Z6692,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2682 49),Z3715⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),(R Z6894 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2973,(R Z4167 u78 78)⟩,⟨⟨Z1140,Z5872,Z1140,Z1140⟩,⟨(R Z2188 u108 108),Z7503,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3080,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5133 u78 78) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1380,Z6484,Z1380,Z1380⟩,(R u113 Z2516 113),Z3534⟩,⟨⟨Z478,(R Z5521 u96 96),Z478,Z478⟩,⟨(R u29 Z1506 29),(R Z6798 u40 40),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u120 Z2773 120),Z3761⟩,⟨⟨(R Z984 u84 84),(R (R Z5712 u96 96) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1851,Z6956,Z1851,Z1851⟩,Z2996,(R Z4350 u112 112)⟩,⟨⟨Z1173,Z6032,Z1173,Z1173⟩,⟨Z2241,(R Z7542 u40 40),Z2241,Z2241⟩,Z3158,Z4567⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5180 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1408,Z6548,Z1408,Z1408⟩,(R u113 Z2556 113),Z3594⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5550,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6821 u40 40),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R Z2839 u103 103),Z3823⟩,⟨⟨(R u20 Z1002 20),(R Z5750 u96 96),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),Z6988,(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,Z3033,Z4415⟩,⟨⟨(R u20 Z1206 20),(R Z6140 u40 40),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2316 109),(R Z7598 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3265 64),(R Z4675 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1315,Z6272,Z1315,Z1315⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R Z7733 u40 40),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,Z3392⟩,⟨⟨(R u8 Z261 8),Z5442,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z6632 u108 108),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,(R u113 Z2615 113),Z3671⟩,⟨⟨(R Z695 u16 16),Z5610,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1759 u102 102),Z6852,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2933 113),Z3879⟩,⟨⟨Z1108,(R Z5846 u112 112),Z1108,Z1108⟩,⟨Z2151,(R Z7312 u40 40),Z2151,Z2151⟩,(R u64 Z3059 64),(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5110 u78 78) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1352,Z6432,Z1352,Z1352⟩,⟨(R u49 Z2496 49),Z7846,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3496⟩,⟨⟨(R u8 Z356 8),Z5498,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1489 93),Z6718,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2719 113),Z3725⟩,⟨⟨Z926,(R Z5662 u96 96),Z926,Z926⟩,⟨Z1822,(R Z6909 u40 40),Z1822,Z1822⟩,Z2979,(R Z4179 u78 78)⟩,⟨⟨Z1146,Z5980,Z1146,Z1146⟩,⟨Z2198,Z7509,Z2198,Z2198⟩,(R (R Z3099 u108 108) u128 128),(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5141 u78 78) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1389,(R Z6504 u40 40),Z1389,Z1389⟩,(R u49 Z2523 49),Z3540⟩,⟨⟨(R Z485 u12 12),Z5529,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1510 29),Z6806,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2787,Z3767⟩,⟨⟨(R u20 Z990 20),(R Z5732 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1860,Z6965,Z1860,Z1860⟩,Z3009,Z4367⟩,⟨⟨Z1181,Z6068,Z1181,Z1181⟩,⟨Z2247,Z7567,Z2247,Z2247⟩,(R Z3206 u128 128),Z4587⟩⟩,⟨⟨⟨Z139,(R (R Z5185 u78 78) u112 112),Z139,Z139⟩,⟨Z1412,Z6564,Z1412,Z1412⟩,(R u49 Z2576 49),Z3615⟩,⟨⟨(R u76 Z548 76),Z5575,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6829,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u120 Z2872 120),Z3847⟩,⟨⟨(R u20 Z1006 20),Z5771,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),(R Z7010 u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,Z3038,(R Z4427 u96 96)⟩,⟨⟨(R u20 (R u8 Z1213 8) 20),Z6184,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u109 Z2322 109),Z7634,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3271 64),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1328,Z6288,Z1328,Z1328⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7742 u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3399⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5457 u96 96),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1472 29),(R Z6648 u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u20 Z2648 20),Z3679⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5638 u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1763 u102 102),(R Z6857 u40 40),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2947,Z3888⟩,⟨⟨Z1121,(R Z5855 u112 112),Z1121,Z1121⟩,⟨Z2158,Z7341,Z2158,Z2158⟩,(R u64 Z3063 64),Z4507⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5116 u78 78) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1356,Z6452,Z1356,Z1356⟩,(R u113 Z2507 113),Z3506⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z5507,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u93 Z1495 93),(R Z6740 u40 40),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u38 Z2744 38),Z3733⟩,⟨⟨(R Z932 u84 84),Z5696,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1832,(R Z6924 u40 40),Z1832,Z1832⟩,Z2986,(R Z4188 u78 78)⟩,⟨⟨Z1155,Z5996,Z1155,Z1155⟩,⟨Z2212,Z7522,Z2212,Z2212⟩,(R (R Z3103 u108 108) u128 128),(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5146 u78 78) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1395,Z6516,Z1395,Z1395⟩,(R u49 Z2528 49),Z3568⟩,⟨⟨(R u76 Z500 76),(R Z5535 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1553,(R Z6810 u40 40),Z1553,Z1553⟩,(R Z2809 u56 56),Z3799⟩,⟨⟨(R u20 Z994 20),(R Z5737 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1868 u108 108),(R Z6974 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3023,(R Z4380 u96 96)⟩,⟨⟨Z1196,(R Z6076 u108 108),Z1196,Z1196⟩,⟨Z2259,Z7572,Z2259,Z2259⟩,Z3211,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R Z5192 u78 78),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1417,Z6579,Z1417,Z1417⟩,(R u49 Z2586 49),Z3619⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5580 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2879 120),Z3853⟩,⟨⟨(R u20 Z1012 20),Z5778,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z7095,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,Z3046,Z4447⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z6200,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2329,Z7638,Z2329,Z2329⟩,(R u64 Z3280 64),(R Z4698 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5096 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1333,Z6408,Z1333,Z1333⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7770 u40 40),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3427⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z5462 u96 96),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1477 29),Z6668,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 Z2665 120),Z3686⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5645 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1800,(R Z6866 u108 108),Z1800,Z1800⟩,Z2967,(R (R Z4148 u78 78) u96 96)⟩,⟨⟨Z1133,Z5862,Z1133,Z1133⟩,⟨(R Z2184 u108 108),(R Z7493 u40 40),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3068,(R Z4525 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5124 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,(R Z6468 u108 108),Z1360,Z1360⟩,(R u113 Z2512 113),Z3528⟩,⟨⟨(R u1 Z408 1),(R Z5516 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),Z6794,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u120 Z2762 120),Z3741⟩,⟨⟨Z954,Z5705,Z954,Z954⟩,⟨Z1845,Z6949,Z1845,Z1845⟩,Z2990,(R Z4328 u96 96)⟩,⟨⟨Z1169,Z6012,Z1169,Z1169⟩,⟨(R Z2237 u108 108),(R Z7532 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5173 u78 78) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1402,Z6535,Z1402,Z1402⟩,(R u113 Z2551 113),Z3575⟩,⟨⟨(R Z536 u12 12),(R Z5540 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1564 29),Z6816,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u120 Z2820 120),Z3816⟩,⟨⟨(R u20 Z998 20),(R Z5742 u96 96),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6980,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3029,(R Z4403 u112 112)⟩,⟨⟨Z1200,Z6108,Z1200,Z1200⟩,⟨(R u45 (R Z2312 u37 37) 45),Z7582,(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,(R Z3259 u128 128),Z4667⟩⟩,⟨⟨⟨Z194,Z5425,Z194,Z194⟩,⟨(R u20 Z1424 20),Z6592,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u49 Z2591 49),Z3635⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5593 u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6843,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R u120 Z2888 120) u128 128),Z3857⟩,⟨⟨(R u93 Z1070 93),Z5786,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),Z7112,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3050,Z4462⟩,⟨⟨(R u93 Z1286 93),Z6216,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2333 45),(R Z7645 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3319,(R Z4703 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1307,Z6256,Z1307,Z1307⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7689 u40 40),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3335⟩,⟨⟨(R u65 Z233 65),Z5436,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1443,(R Z6616 u40 40),Z1443,Z1443⟩,(R u113 Z2612 113),Z3647⟩,⟨⟨(R Z692 u16 16),(R Z5605 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u38 Z1729 38),(R Z6849 u108 108),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u49 Z2895 49),Z3876⟩,⟨⟨(R u93 Z1088 93),Z5842,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2140,Z7227,Z2140,Z2140⟩,Z3055,(R Z4471 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5103 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1347,(R Z6421 u108 108),Z1347,Z1347⟩,⟨(R u49 Z2491 49),(R Z7825 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩,⟨⟨(R u79 Z343 79),Z5493,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1485 93),Z6696,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2688 49),Z3716⟩,⟨⟨Z883,(R (R Z5658 u96 96) u112 112),Z883,Z883⟩,⟨Z1818,Z6903,Z1818,Z1818⟩,Z2975,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1143,Z5956,Z1143,Z1143⟩,⟨Z2189,(R Z7504 u40 40),Z2189,Z2189⟩,Z3082,(R Z4532 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5136 u78 78),Z88,Z88⟩,⟨Z1382,Z6488,Z1382,Z1382⟩,(R u113 Z2518 113),Z3536⟩,⟨⟨(R Z480 u12 12),Z5525,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1507 29),(R Z6799 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u120 Z2775 120),Z3763⟩,⟨⟨(R Z985 u84 84),(R Z5714 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1854,Z6959,Z1854,Z1854⟩,Z2997,(R Z4351 u112 112)⟩,⟨⟨Z1175,Z6036,Z1175,Z1175⟩,⟨Z2243,(R Z7543 u40 40),Z2243,Z2243⟩,(R u64 Z3169 64),Z4568⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5181 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,Z6552,Z1409,Z1409⟩,(R u113 Z2557 113),Z3595⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5571,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 Z1592 93),(R Z6822 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 Z2867 120),Z3824⟩,⟨⟨(R u20 Z1003 20),(R Z5751 u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u38 (R Z1949 u37 37) 38),(R Z6993 u40 40),(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,Z3034,Z4419⟩,⟨⟨(R u20 (R u8 Z1207 8) 20),(R Z6144 u108 108),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u109 Z2318 109),(R Z7606 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3267 64),(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4728,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1321,Z6276,Z1321,Z1321⟩,⟨(R u45 Z2383 45),(R Z7734 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3393⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R Z5443 u96 96),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u29 Z1468 29),(R Z6636 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2616 113),Z3672⟩,⟨⟨Z696,(R Z5612 u112 112),Z696,Z696⟩,⟨(R Z1760 u102 102),Z6853,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2934 113),Z3880⟩,⟨⟨Z1116,Z5851,Z1116,Z1116⟩,⟨Z2152,Z7320,Z2152,Z2152⟩,Z3060,(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5112 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,Z6436,Z1353,Z1353⟩,(R u49 Z2499 49),Z3498⟩,⟨⟨(R u8 Z359 8),(R Z5500 u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1490 93),Z6719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2720 113),Z3726⟩,⟨⟨Z927,(R Z5667 u112 112),Z927,Z927⟩,⟨Z1826,(R Z6910 u108 108),Z1826,Z1826⟩,Z2983,(R Z4183 u78 78)⟩,⟨⟨Z1147,Z5984,Z1147,Z1147⟩,⟨Z2199,Z7510,Z2199,Z2199⟩,(R Z3100 u128 128),(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5142 u78 78) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1391,(R Z6505 u108 108),Z1391,Z1391⟩,(R u49 Z2524 49),Z3543⟩,⟨⟨(R u76 Z488 76),Z5530,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1531 93),Z6807,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u39 Z2803 39),Z3773⟩,⟨⟨(R u20 Z991 20),(R (R Z5733 u96 96) u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1863,Z6971,Z1863,Z1863⟩,Z3018,Z4368⟩,⟨⟨Z1184,(R Z6072 u40 40),Z1184,Z1184⟩,⟨Z2248,Z7568,Z2248,Z2248⟩,(R Z3207 u128 128),Z4588⟩⟩,⟨⟨⟨Z141,(R (R Z5186 u78 78) u112 112),Z141,Z141⟩,⟨Z1413,(R Z6571 u40 40),Z1413,Z1413⟩,(R u49 Z2577 49),Z3616⟩,⟨⟨(R u79 Z557 79),Z5576,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u64 Z1615 64),Z6830,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u120 Z2873 120),Z3848⟩,⟨⟨(R u20 Z1007 20),Z5772,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),Z7029,(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,Z3042,(R Z4428 u96 96)⟩,⟨⟨(R u8 Z1215 8),Z6188,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2323 109),(R Z7635 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3274 64),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5088 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1329,Z6367,Z1329,Z1329⟩,⟨(R u45 Z2394 45),(R Z7748 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3413⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z5458 u96 96),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1473 29),Z6656,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2649 u56 56),Z3680⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5640,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1765,(R Z6863 u108 108),Z1765,Z1765⟩,Z2959,(R Z4130 u78 78)⟩,⟨⟨Z1122,(R Z5856 u112 112),Z1122,Z1122⟩,⟨Z2159,Z7390,Z2159,Z2159⟩,(R u64 Z3064 64),Z4511⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5120 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1357,Z6456,Z1357,Z1357⟩,(R u113 Z2508 113),Z3510⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z5508,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u93 Z1497 93),Z6752,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u38 Z2753 38),Z3735⟩,⟨⟨(R Z933 u84 84),(R Z5699 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1833,Z6946,Z1833,Z1833⟩,Z2987,Z4319⟩,⟨⟨Z1158,(R Z6000 u40 40),Z1158,Z1158⟩,⟨Z2215,(R Z7523 u40 40),Z2215,Z2215⟩,(R (R Z3104 u108 108) u128 128),(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5147 u78 78) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1396,Z6520,Z1396,Z1396⟩,(R u49 Z2530 49),Z3569⟩,⟨⟨(R u76 Z501 76),(R Z5536 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1554 29),(R Z6811 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u120 Z2815 120),Z3810⟩,⟨⟨(R u20 Z995 20),(R (R Z5738 u96 96) u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1869 u108 108),(R Z6975 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3024,Z4395⟩,⟨⟨Z1197,Z6079,Z1197,Z1197⟩,⟨(R Z2266 u12 12),Z7573,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u64 Z3216 64),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5418,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u20 Z1418 20),Z6580,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2588 49),Z3620⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5584,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6840 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2882 120),Z3854⟩,⟨⟨Z1042,(R Z5780 u112 112),Z1042,Z1042⟩,⟨Z2083,Z7096,Z2083,Z2083⟩,Z3047,(R Z4450 u112 112)⟩,⟨⟨Z1254,(R Z6204 u40 40),Z1254,Z1254⟩,⟨(R u45 Z2330 45),Z7640,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3283 64),(R Z4699 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5097 u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1335,Z6412,Z1335,Z1335⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7776 u108 108),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3430⟩,⟨⟨Z300,(R Z5463 u96 96),Z300,Z300⟩,⟨(R u29 Z1479 29),Z6676,(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u120 Z2666 120),Z3688⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),(R Z6867 u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2969,(R Z4152 u78 78)⟩,⟨⟨Z1134,(R Z5866 u112 112),Z1134,Z1134⟩,⟨(R Z2185 u108 108),Z7495,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 Z3069 64),(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5125 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1368,Z6472,Z1368,Z1368⟩,(R u113 Z2513 113),Z3530⟩,⟨⟨(R u65 Z446 65),Z5518,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),Z6795,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u120 Z2764 120),Z3756⟩,⟨⟨Z962,Z5706,Z962,Z962⟩,⟨Z1847,(R Z6951 u40 40),Z1847,Z1847⟩,Z2991,Z4332⟩,⟨⟨Z1170,Z6016,Z1170,Z1170⟩,⟨(R Z2238 u108 108),(R (R Z7539 u40 40) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5175 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1404,Z6536,Z1404,Z1404⟩,(R u113 Z2552 113),Z3577⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z5541 u96 96),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1566 29),Z6818,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u120 Z2822 120),Z3817⟩,⟨⟨(R u20 Z999 20),(R (R Z5744 u96 96) u112 112),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u38 Z1943 38),(R Z6984 u40 40),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3030,(R Z4404 u112 112)⟩,⟨⟨Z1201,Z6120,Z1201,Z1201⟩,⟨(R u109 Z2313 109),Z7585,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3260 u128 128),Z4668⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5426 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1426,Z6596,Z1426,Z1426⟩,(R u113 Z2602 113),Z3637⟩,⟨⟨(R u76 Z605 76),Z5596,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6844,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2889 120),Z3861⟩,⟨⟨(R u93 Z1076 93),Z5787,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),Z7165,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3051,Z4463⟩,⟨⟨(R u93 Z1287 93),Z6224,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7652 u40 40),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3323,(R Z4704 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4723,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1309,(R Z6264 u40 40),Z1309,Z1309⟩,⟨(R u45 Z2339 45),(R Z7707 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3337⟩,⟨⟨Z247,(R Z5438 u112 112),Z247,Z247⟩,⟨(R u76 Z1449 76),(R Z6620 u40 40),(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u113 Z2613 113),Z3649⟩,⟨⟨(R Z693 u16 16),(R Z5606 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1736,Z6850,Z1736,Z1736⟩,(R u113 Z2921 113),Z3877⟩,⟨⟨Z1091,(R Z5844 u112 112),Z1091,Z1091⟩,⟨Z2145,Z7285,Z2145,Z2145⟩,(R u64 Z3057 64),(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5104 u78 78) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1348,(R Z6424 u108 108),Z1348,Z1348⟩,⟨(R u49 Z2492 49),Z7835,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3456⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5494 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),Z6704,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2708 113),Z3718⟩,⟨⟨(R u20 Z894 20),(R Z5660 u96 96),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1820,Z6905,Z1820,Z1820⟩,Z2976,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z1144,Z5964,Z1144,Z1144⟩,⟨Z2191,(R Z7505 u108 108),Z2191,Z2191⟩,Z3087,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5137 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1383,Z6496,Z1383,Z1383⟩,(R u113 Z2521 113),Z3538⟩,⟨⟨(R Z482 u12 12),Z5526,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1508 29),Z6800,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2778,Z3764⟩,⟨⟨(R Z986 u84 84),(R Z5715 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1856,Z6960,Z1856,Z1856⟩,Z2999,(R Z4352 u112 112)⟩,⟨⟨Z1179,Z6052,Z1179,Z1179⟩,⟨Z2244,(R Z7544 u40 40),Z2244,Z2244⟩,Z3183,(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5182 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,Z6556,Z1410,Z1410⟩,(R u113 Z2558 113),Z3613⟩,⟨⟨(R u76 Z546 76),(R Z5572 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6823,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u120 Z2869 120),Z3830⟩,⟨⟨(R u20 Z1004 20),(R Z5752 u96 96),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u39 Z1996 39),(R Z6994 u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3035,Z4422⟩,⟨⟨(R u8 Z1209 8),Z6160,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2319 109),Z7625,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3268 64),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4730,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1323,Z6280,Z1323,Z1323⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7735,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3395⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R Z5449 u112 112),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u29 Z1469 29),(R Z6640 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2617 113),Z3675⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5633 u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1761 u102 102),Z6854,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2942,Z3881⟩,⟨⟨Z1118,Z5852,Z1118,Z1118⟩,⟨Z2156,Z7332,Z2156,Z2156⟩,Z3061,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5113 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1354,Z6440,Z1354,Z1354⟩,(R u49 Z2505 49),Z3500⟩,⟨⟨(R u8 Z365 8),(R Z5501 u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1492 93),(R Z6723 u40 40),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2731,Z3729⟩,⟨⟨(R Z930 u84 84),(R Z5693 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1827,Z6911,Z1827,Z1827⟩,Z2984,(R Z4186 u78 78)⟩,⟨⟨Z1148,Z5988,Z1148,Z1148⟩,⟨Z2209,(R Z7514 u40 40),Z2209,Z2209⟩,(R (R Z3101 u108 108) u128 128),(R Z4543 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1392,(R Z6508 u108 108),Z1392,Z1392⟩,(R u49 Z2525 49),Z3564⟩,⟨⟨(R u76 Z489 76),Z5531,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1533 93),Z6808,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u39 Z2804 39),Z3793⟩,⟨⟨(R u20 Z992 20),(R Z5735 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1865 u108 108),Z6972,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3021,Z4375⟩,⟨⟨Z1193,(R Z6073 u108 108),Z1193,Z1193⟩,⟨Z2253,Z7569,Z2253,Z2253⟩,(R Z3208 u128 128),Z4651⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),(R Z5190 u78 78),(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨Z1414,(R Z6572 u40 40),Z1414,Z1414⟩,(R u49 Z2578 49),Z3617⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5578 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u64 Z1624 64),(R Z6832 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u120 Z2876 120),Z3850⟩,⟨⟨(R u20 Z1008 20),Z5773,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R u39 Z2002 39) u40 40),Z7055,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z3043,Z4432⟩,⟨⟨(R u20 (R u8 Z1218 8) 20),Z6192,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u109 Z2325 109),(R Z7636 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3276 64),Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5090 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1330,(R Z6372 u40 40),Z1330,Z1330⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7761,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3417⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5459 u96 96) u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 Z1474 29),Z6660,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u120 Z2659 120),Z3682⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5641,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1770 39),(R Z6864 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2962,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z1124,Z5860,Z1124,Z1124⟩,⟨Z2161,Z7489,Z2161,Z2161⟩,(R u64 Z3065 64),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5121 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1358,Z6460,Z1358,Z1358⟩,(R u113 Z2509 113),Z3517⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z5510 u96 96),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6757 u108 108),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u38 Z2754 38),Z3737⟩,⟨⟨Z936,(R Z5700 u112 112),Z936,Z936⟩,⟨Z1834,Z6947,Z1834,Z1834⟩,Z2988,(R Z4326 u96 96)⟩,⟨⟨Z1161,(R Z6004 u108 108),Z1161,Z1161⟩,⟨Z2235,(R Z7524 u108 108),Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45),(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5152 u78 78) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1400,Z6524,Z1400,Z1400⟩,(R u113 Z2549 113),Z3570⟩,⟨⟨(R Z510 u78 78),(R (R Z5537 u96 96) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1555 29),Z6812,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2817 120),Z3811⟩,⟨⟨(R u20 Z996 20),(R Z5740 u96 96),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1870 u108 108),Z6976,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3026,Z4396⟩,⟨⟨Z1198,Z6080,Z1198,Z1198⟩,⟨(R u45 Z2300 45),Z7575,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237,Z4663⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5419,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1420,Z6584,Z1420,Z1420⟩,(R u49 Z2589 49),Z3632⟩,⟨⟨(R u76 Z599 76),Z5585,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6841 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2885 120),Z3855⟩,⟨⟨(R u29 Z1044 29),(R Z5781 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z7107,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3048,(R Z4451 u112 112)⟩,⟨⟨(R u29 Z1255 29),(R Z6208 u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7641,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u64 (R Z3286 u56 56) 64),(R Z4700 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5099 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1337,Z6415,Z1337,Z1337⟩,⟨(R u64 Z2441 64),Z7789,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3451⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z5468 u112 112),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R u29 Z1481 29),Z6680,(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u120 Z2671 120),Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5650,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),Z6876,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2970,(R Z4163 u78 78)⟩,⟨⟨Z1135,(R Z5867 u112 112),Z1135,Z1135⟩,⟨(R Z2186 u108 108),Z7498,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3071 64),(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5126 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1369,Z6476,Z1369,Z1369⟩,(R u113 Z2514 113),Z3531⟩,⟨⟨(R Z455 u77 77),Z5519,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1504 29),Z6796,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2769,Z3758⟩,⟨⟨Z980,Z5707,Z980,Z980⟩,⟨Z1848,(R Z6952 u108 108),Z1848,Z1848⟩,Z2993,Z4343⟩,⟨⟨Z1171,Z6020,Z1171,Z1171⟩,⟨(R Z2239 u108 108),(R Z7540 u40 40),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u109 (R u93 Z3150 93) 109),Z4563⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5177 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1406,(R Z6540 u40 40),Z1406,Z1406⟩,(R u113 Z2553 113),Z3589⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5544,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1568 29),Z6819,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2828,Z3820⟩,⟨⟨(R u20 Z1000 20),(R (R Z5745 u96 96) u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),Z6986,(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,Z3031,Z4411⟩,⟨⟨Z1203,Z6128,Z1203,Z1203⟩,⟨(R u109 Z2314 109),Z7588,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3261 u128 128),Z4671⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5428,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1428 20),(R (R Z6604 u40 40) u108 108),(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u113 Z2603 113),Z3639⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5601 u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6845,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R u120 Z2890 120) u128 128),Z3866⟩,⟨⟨(R u93 Z1077 93),Z5788,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),Z7203,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3052,Z4467⟩,⟨⟨(R u93 Z1292 93),Z6244,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2335 45),(R Z7653 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3324,(R Z4706 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22302 ok22302)
