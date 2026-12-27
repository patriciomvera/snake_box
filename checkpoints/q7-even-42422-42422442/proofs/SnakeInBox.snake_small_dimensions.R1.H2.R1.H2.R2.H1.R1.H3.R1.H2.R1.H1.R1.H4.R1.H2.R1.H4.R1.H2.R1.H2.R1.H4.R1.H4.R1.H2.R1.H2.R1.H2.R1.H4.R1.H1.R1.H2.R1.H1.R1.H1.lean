import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s27657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 57349) (lf 57349)) (node (lf 1286299) (lf 7896107270340352737310) (lf 1286299) (lf 1286299)) (node (lf 855787295240175770) (lf 936857584546742342) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826911) (lf 8560262118987189125158) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897713) (lf 8855355988668131672116) (lf 7046897713) (lf 7046897713)) (node (lf 1468229558448218118) (lf 7231952413996934955016) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7986864231)) (node (node (lf 10671480971) (lf 98965710602256) (lf 10671480971) (lf 10671480971)) (node (lf 3288719405) (lf 738675560167014408) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 114359142055956) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058031)) (node (node (lf 810733705035423890) (lf 112160387203096) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002839869819446395028) (lf 1071941933532561430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 11812208688) (lf 65426915254343) (lf 65426915254343)) (lf 13798700558169410289718))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 8855247897879028072492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548461) (lf 5460866824533992112136) (lf 1548461) (lf 1548461)) (node (lf 12987084341976450695248) (lf 8560262128882793775160) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 11476787339) (lf 3244399) (lf 11476787339) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 112162400469046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 8560262102494514708488) (lf 40136939708425) (lf 40136939708425)) (lf 1908841)) (node (node (lf 44533509398541) (lf 1179664) (lf 44533509398541) (lf 44533509398541)) (node (lf 7583834161) (lf 738675560435449868) (lf 7583834161) (lf 7583834161)) (node (lf 14027415695) (lf 90170020102166) (lf 14027415695) (lf 14027415695)) (lf 62129722695761)) (node (node (lf 100615985504407) (lf 7527046286976412385308) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 16375832692) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 13288603718) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 15638143161))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 131952938975276) (lf 125355869642884) (lf 125355869642884)) (node (lf 1581121) (lf 7305586267904576503816) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 972891877311971408) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 6346364587667236257808) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 8855401031261475225664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 101164465455116) (lf 57730333745161) (lf 57730333745161)) (lf 16040943787)) (node (node (lf 936828446616682632) (lf 7084324427007554584600) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8855301943827497320592) (lf 738675560569667598) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418185) (lf 8560117995003019984918) (lf 62127843418185) (lf 62127843418185)) (lf 132506789224625)) (node (node (lf 7896026205551422750854) (lf 105563585773596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 891803996086911014) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 6789149506826970382372) (lf 119311441666201) (lf 119311441666201)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 3825524773) (lf 112161863598126) (lf 3825524773) (lf 3825524773)) (node (lf 1459208065542299652) (lf 9127854088) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 6778560549)) (node (node (lf 7527046286980976582788) (lf 86871082516496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403519221927) (lf 131955086458956) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013001) (lf 129751902421006) (lf 119311039013001) (lf 119311039013001)) (lf 132507057823917)) (node (node (lf 29139004465171) (lf 7084369463003828371480) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 891797948303196180) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 127554355527716) (lf 14027432081) (lf 14027432081)) (lf 204517015437412)) (node (node (lf 84122774184073) (lf 7379472335485979164702) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 96767426166832) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 7969885242734605287460) (lf 1827019) (lf 1827019)) (lf 3178765)))) (node (node (node (node (lf 155659) (lf 3440925) (lf 155659) (lf 155659)) (node (lf 1286173) (lf 131951999451166) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 972891879123910736) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 8560118009296671146032) (lf 15101321431) (lf 15101321431))) (node (node (lf 684626317392527492) (lf 3539297) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 8560117987306438590472) (lf 15503794375) (lf 15503794375)) (lf 6912794663)) (node (node (lf 11745222791) (lf 8855301925681393827856) (lf 11745222791) (lf 11745222791)) (node (lf 4362477615) (lf 882790748243132424) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 135249863294996) (lf 114912724082885) (lf 114912724082885)) (lf 1080995317913796782)) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 11007123492) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 127555697705016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943))) (node (node (node (lf 4630618117) (lf 3440941) (lf 4630618117) (lf 4630618117)) (node (lf 999886538786652302) (lf 100067101294636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 8559919828922833928200) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961617) (lf 7674737355146901635140) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 24740957888523) (lf 3277173) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307602444) (lf 131953610063926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745223) (lf 6493893502061884063756) (lf 57730333745223) (lf 57730333745223)) (lf 132506789404873)) (node (node (lf 10035389090457605734408) (lf 6641530511643681980440) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524526737) (lf 882790748511567884) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730767) (lf 118757322850326) (lf 16040730767) (lf 16040730767)) (lf 62129454063665)) (node (node (lf 118209782161559) (lf 94568469331996) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 792723704772952100) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 135253889826896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1108019664322756792))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (node (lf 3691372583) (lf 131952938975276) (lf 3691372583) (lf 3691372583)) (node (lf 11806492703664705601584) (lf 91268592222216) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990887) (lf 8707908156658962727000) (lf 1990887) (lf 1990887))) (node (node (lf 95118293082253) (lf 7895891089861657165840) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 135249326424076) (lf 128107132035271) (lf 128107132035271)) (lf 62129722466349)) (node (node (lf 936845489248239752) (lf 8855211858086892765208) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282405043) (lf 882790748645785614) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 8560226081394077073430) (lf 62127843418129) (lf 62127843418129)) (lf 1085498367919390896)) (node (node (lf 48929945346069) (lf 109961632350236) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 1071947981182058534) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 8707610890496253411364) (lf 14564270233) (lf 14564270233)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 3288653833) (lf 117659421818926) (lf 3288653833) (lf 3288653833)) (node (lf 125907840344261) (lf 8560027915313891016712) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445)) (node (node (lf 9961448974183116652550) (lf 6715389541134645952528) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971431) (lf 131955086458956) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 6789140487533087719438) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906676941)) (node (node (lf 10182836931263069331474) (lf 7896026202248525037592) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101716973740197) (lf 1098963531162615828) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206673) (lf 135250937036836) (lf 15101206673) (lf 15101206673)) (lf 2007283)) (node (node (lf 119307280507017) (lf 7084333437505344225310) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 972878684984377400) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 8707908128071660404772) (lf 1663131) (lf 1663131)) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 7084333445201925619756) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 1044953871208480856) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 1062946277673500720) (lf 14967038111) (lf 14967038111))) (node (node (lf 900803498022609030) (lf 3211625) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772000427) (lf 131953475846196) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 8560172030501967134728) (lf 15503909063) (lf 15503909063)) (lf 15638257831)) (node (node (lf 9346855575561) (lf 7896107262643771342864) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 1044920334828765192) (lf 62125695688721) (lf 62125695688721)) (node (lf 130306155323533) (lf 7674674278363839266836) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946257)) (node (node (lf 30238650327059) (lf 6346391615862070296604) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 12349300792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 114362363281476) (lf 122610110881991) (lf 122610110881991)) (lf 16577896665))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 81372987424776) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 8707800059272789360708) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740957888517) (lf 3277175) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125901) (lf 8855337980866691924032) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 7231790286609372577804) (lf 57729796874309) (lf 57729796874309)) (lf 16175145161)) (node (node (lf 97316511015049) (lf 85772107743256) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849681) (lf 1044920335097200652) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071978771065159878) (lf 7231862349700968775702) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 132507192107241)) (node (node (lf 118208171532423) (lf 95667980976156) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 972867689868099620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 14496563288) (lf 53332287234073) (lf 53332287234073)) (lf 16376496348))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 127005338427527) (lf 7379562416274619760686) (lf 127005338427527) (lf 127005338427527)) (node (lf 869299194305118384) (lf 108860778528776) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315726437)) (node (node (lf 112710479093893) (lf 6420169578360718196752) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060967) (lf 123158724870216) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 7231862344203410636812) (lf 128106595147913) (lf 128106595147913)) (lf 13429734148748914294828)) (node (node (lf 12013707411) (lf 7895990173451506008088) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 1098963530759962638) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 9076843001849941131286) (lf 62128917192721) (lf 62128917192721)) (lf 16577896691)) (node (node (lf 31337759285257) (lf 112160655638556) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 882802294390292528) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 8560118002699601379364) (lf 1007709) (lf 1007709)) (lf 3482023))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 7046750217) (lf 7379562419573154644020) (lf 7046750217) (lf 7046750217)) (node (lf 112163609419908) (lf 7674593206973476683784) (lf 112163609419908) (lf 112163609419908)) (lf 16443547845)) (node (node (lf 9731956875) (lf 7895981161854204739600) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 1966192) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 6789194530728616263694) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1957999)) (node (node (lf 99516071190675) (lf 7896071238244798824472) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 747682760361295894) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 114360350015526) (lf 132505178579089) (lf 132505178579089)) (lf 2007221)) (node (node (lf 119309428007049) (lf 98966650126366) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 101165472677944) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 6789194543922755797030) (lf 6510321693) (lf 6510321693)) (lf 3440913)))) (node (node (node (node (lf 80273610948740) (lf 3522847) (lf 80273610948740) (lf 80273610948740)) (node (lf 990895282651873428) (lf 8855220876281263800364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 1108013062084804712) (lf 12685058221) (lf 12685058221)) (node (lf 70925010280529) (lf 882806690624864312) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 5033287691) (lf 3195245) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 7896071254737473241142) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 8707754990291166740488) (lf 1646665) (lf 1646665)) (lf 16577781959)) (node (node (lf 44531361898505) (lf 7896125277042280857616) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 85221279006728) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 8560226080294565445652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 70926084202577)) (node (node (lf 87421443301523) (lf 86871887822876) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 14496784472) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 13154385988) (lf 118211661586583) (lf 118211661586583)) (lf 16577667257))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 7896125292435443646508) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 8559955857719852957704) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 8707800060372300988486) (lf 876647) (lf 876647))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577741) (lf 117660629778496) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 82472767504396) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235)) (node (node (lf 114908697043081) (lf 7895918115857467949080) (lf 114908697043081) (lf 114908697043081)) (node (lf 132504104607889) (lf 85221547442188) (lf 132504104607889) (lf 132504104607889)) (node (lf 1071978771065127054) (lf 7674593214670058078230) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 132507192074417)) (node (node (lf 7895918115861830975622) (lf 98966515908636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 90170356400164) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346862616) (lf 135255768875116) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 134156258083004))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 126455515504774) (lf 8855301942174068244526) (lf 126455515504774) (lf 126455515504774)) (node (lf 106115624272048) (lf 129751499767816) (lf 106115624272048) (lf 106115624272048)) (lf 7852630117)) (node (node (lf 7526974222789667537028) (lf 85771570872336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524510375) (lf 8855401035659521736776) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906181) (lf 7674638245168773726220) (lf 128107668906181) (lf 128107668906181)) (lf 15906726093)) (node (node (lf 14161436819) (lf 7527082313574408159256) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 747682760227078164) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078722576) (lf 107763145932836) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16577880243)) (node (node (lf 10330573011789929414664) (lf 1277980) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288703129) (lf 1044931880975925296) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 7969876235535350530084) (lf 1810643) (lf 1810643)) (lf 3211529))) (node (node (node (lf 4899151881) (lf 3359067) (lf 4899151881) (lf 4899151881)) (node (lf 3825508361) (lf 109963242962996) (lf 3825508361) (lf 3825508361)) (node (lf 1630279) (lf 6789194527430081380360) (lf 1630279) (lf 1630279)) (lf 7449944167)) (node (node (lf 96217938927759) (lf 8855220860888101011472) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 698136016694919176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 90169885884436) (lf 1925323) (lf 1925323)) (lf 1648378493627318318)) (node (node (lf 99516071190661) (lf 7896107267041817853976) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 891797948437413910) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 11141120038) (lf 14430134419) (lf 14430134419)) (lf 1684411689229664342)) (node (node (lf 972878684850667656) (lf 105563719991326) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564827) (lf 1044942876092203076) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 7674674288259443916838) (lf 15101304989) (lf 15101304989)) (lf 3178773))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 90117) (lf 90117)) (node (lf 1302683) (lf 109961766567966) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 972886381565771846) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 8707908129171172032550) (lf 6510338135) (lf 6510338135))) (node (node (lf 110510650499205) (lf 3473761) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046832137) (lf 112162266251316) (lf 7046832137) (lf 7046832137)) (node (lf 12027736550504451858438) (lf 7305739390291907379208) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7449927751)) (node (node (lf 11745222795) (lf 7084369458605781860368) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622125) (lf 747682759421771784) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 118757188632596) (lf 59928820162573) (lf 59928820162573)) (lf 16175194287)) (node (node (lf 810731505810817156) (lf 117657945423896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 1098963531296833558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 107764488110136) (lf 48934106488855) (lf 48934106488855)) (lf 16577880279))) (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 98967589650476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548445) (lf 76974940848136) (lf 1548445) (lf 1548445)) (node (lf 12987084341976450662480) (lf 1044936277210497080) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 131953610063926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852103) (lf 8707836055084459556872) (lf 48933703852103) (lf 48933703852103)) (lf 7584161865)) (node (node (lf 44533509398537) (lf 117657408552976) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703057) (lf 747682759690207244) (lf 7583703057) (lf 7583703057)) (node (lf 14966988999) (lf 101165136543766) (lf 14966988999) (lf 14966988999)) (lf 62129722695729)) (node (node (lf 118208171548823) (lf 94568469331996) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418983) (lf 16510050422) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 118761215164496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135256306680024))) (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 125356406513796) (lf 1409068) (lf 125356406513796) (lf 125356406513796)) (node (lf 70922862534705) (lf 7674521149379438624776) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 8707908152260916215888) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720901) (lf 7084234350616960499728) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125765) (lf 114358605185036) (lf 119310502125765) (lf 119310502125765)) (lf 1071986469458493610)) (node (node (lf 7674638247921714299016) (lf 7527046284777389129752) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1080969475564880016) (lf 747682759824424974) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 44535388905489) (lf 7674728322658879438870) (lf 44535388905489) (lf 44535388905489)) (lf 1085498367919587536)) (node (node (lf 1253401) (lf 105563585773596) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 936839992360697894) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 7231871364596804927524) (lf 14564384921) (lf 14564384921)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 2617548809) (lf 117659421818926) (lf 2617548809) (lf 2617548809)) (node (lf 11953940561512800755716) (lf 6125057697579801018376) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906709733)) (node (node (lf 1171471) (lf 86871082516496) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 1671244) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 135249460641806) (lf 128107132035209) (lf 128107132035209)) (lf 16175177933)) (node (node (lf 29139004497941) (lf 7379517368183718068248) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 972862741596012564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 129753378816036) (lf 16174948553) (lf 16174948553)) (lf 204517015437364)) (node (node (lf 101715094462613) (lf 7527046288075924013086) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 882806692436803640) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 8560181053094384680996) (lf 1826971) (lf 1826971)) (lf 3195149)))) (node (node (node (node (lf 1161938600137375748) (lf 3473693) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10478020865789331144716) (lf 1294366) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 1044949473161969744) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 828759097049808944) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3195235) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 1474612) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 8707691939896383438856) (lf 13490512007) (lf 13490512007)) (lf 16040927463)) (node (node (lf 11745353871) (lf 105562780467216) (lf 11745353871) (lf 11745353871)) (node (lf 3288719377) (lf 891797947497889800) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 9933160468) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 11006861348) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 135252279214136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577650871))) (node (node (node (lf 2483200005) (lf 3457325) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459926) (lf 7379562415175108132908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 8707493781512778776584) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 8560181070686570725444) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 7527172407557188288576) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964745) (lf 7674485122781442850828) (lf 48933166964745) (lf 48933166964745)) (lf 15638257865)) (node (node (lf 79724190736521) (lf 7379400274593406222360) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030849709) (lf 891797947766325260) (lf 132503030849709) (lf 132503030849709)) (node (lf 13624729743) (lf 129752439291926) (lf 13624729743) (lf 13624729743)) (lf 70926083956785)) (node (node (lf 100615985488019) (lf 7527055294175667142684) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 828752501791981604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 13959692368) (lf 1777753) (lf 1777753)) (lf 135255501242552))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912193109417990) (lf 98967723868206) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11806492703664705568816) (lf 96766150443016) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1990891)) (node (node (lf 112710479126669) (lf 83572547584016) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 8855355999663247949896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614601) (lf 9396289548) (lf 114912455614601) (lf 114912455614601)) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 972862741193359374) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 8707800033984021921814) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367650955440)) (node (node (lf 31337759301641) (lf 112160655638556) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 1107976778201088038) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905540248) (lf 747687706687225892) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 7046832167) (lf 131953073193006) (lf 7046832167) (lf 7046832167)) (node (lf 112713432342661) (lf 8707601867903835865096) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413)) (node (node (lf 9961448981879765196806) (lf 7084324422609508073488) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403384971407) (lf 123159664394326) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 7231862345302922264590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676909)) (node (node (lf 10182836929063844724740) (lf 100065759117336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 1107970730417373204) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948497) (lf 11006902308) (lf 16174948497) (lf 16174948497)) (lf 16443662517)) (node (node (lf 119309428007063) (lf 95668115193886) (lf 119309428007063) (lf 119309428007063)) (node (lf 94905178124558540946620442) (lf 1044936279022436408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999920077649821850) (lf 8781695104366632828964) (lf 999920077649821850) (lf 999920077649821850)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 103914386137229) (lf 7527055302971760164908) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 1071975468972752984) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 7674728341350577111096) (lf 1826975) (lf 1826975))) (node (node (lf 900803498022609028) (lf 3228009) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452171) (lf 7379562420672666271798) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 8707745983091911983112) (lf 14430036103) (lf 14430036103)) (lf 16577847527)) (node (node (lf 26939175854093) (lf 8855337954478412857360) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 1071941932593037320) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 7674728321559367811092) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946225)) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 13154607172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 127556503011396) (lf 135804250415303) (lf 135804250415303)) (lf 16577896633))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 3557138469) (lf 7527172396562072010796) (lf 3557138469) (lf 3557138469)) (node (lf 12953575607) (lf 7231790284410349322248) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 8707836088069808390212) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3309943) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 109964048269376) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 7305577262904345001996) (lf 44535120437257) (lf 44535120437257)) (lf 1080992019110461640)) (node (node (lf 114908697059465) (lf 7379409281792660979736) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 1071941932861472780) (lf 106114751766673) (lf 106114751766673)) (node (lf 999913480043151502) (lf 8560027923010472411158) (lf 999913480043151502) (lf 999913480043151502)) (lf 132507192107217)) (node (node (lf 118209782210711) (lf 7527082315773431414812) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1044925283906158628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977352) (lf 129757942218856) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 16376496316))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 127005875298439) (lf 7527136368864564609070) (lf 127005875298439) (lf 127005875298439)) (node (lf 869299194305118384) (lf 114358336749576) (lf 869299194305118384) (lf 869299194305118384)) (lf 7852597349)) (node (node (lf 112711552835717) (lf 7084252365015470014480) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060943) (lf 131954818023496) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311039013061) (lf 7969732107153134878732) (lf 119311039013061) (lf 119311039013061)) (lf 16175177963)) (node (node (lf 14161191059) (lf 8855220865286147522584) (lf 14161191059) (lf 14161191059)) (node (lf 1089971177462849682) (lf 698140415546802196) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12396716473473078755400) (lf 91270471270436) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16443662547)) (node (node (lf 48929945329673) (lf 117658213859356) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 891809493645049904) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 8707691955289546227748) (lf 778315) (lf 778315)) (lf 3514795))) (node (node (node (lf 1677860873) (lf 3211609) (lf 1677860873) (lf 1677860873)) (node (lf 3825606693) (lf 105565196386356) (lf 3825606693) (lf 3825606693)) (node (lf 1026932878649892996) (lf 7969741112153366380552) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443547813)) (node (node (lf 87420906365063) (lf 8855211853688846254096) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 8855446079352376918102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 7674638246268285353998) (lf 1663051) (lf 1663051)) (lf 13503521126143666995246)) (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 792718756635082774) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178546321) (lf 118758396592166) (lf 132505178546321) (lf 132505178546321)) (lf 16443547829)) (node (node (lf 972861642219094152) (lf 7379517371482252951582) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 891820488761327684) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 7674638259462424887334) (lf 6241755165) (lf 6241755165)) (lf 3457297)))) (node (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 95669054717996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 1108016360619688046) (lf 12685058205) (lf 12685058205)) (node (lf 106390194929471084095537232) (lf 8560226100085774745656) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 8560226073697495678984) (lf 44535120453701) (lf 44535120453701)) (lf 16577781927)) (node (node (lf 44533509398543) (lf 8855355968876922372112) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446957) (lf 698139315498287116) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 936830094944108564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 70926084202545)) (node (node (lf 100615582834835) (lf 6420241642551826022428) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 15570526312) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 127556637229126) (lf 135804116164759) (lf 135804116164759)) (lf 16443580633))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 8707529810309797806088) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 936857582734803014) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 123158187999296) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333810761) (lf 6051207673089068548108) (lf 57730333810761) (lf 57730333810761)) (lf 15906726091)) (node (node (lf 114910844559501) (lf 86871619387416) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446912544912) (lf 698139315632504846) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978770662473870) (lf 8560036930209727168534) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132507057856721)) (node (node (lf 7896026205551489900690) (lf 7084369465202851627036) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 792724804284579878) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 135255903092846) (lf 15101272279) (lf 15101272279)) (lf 70926084087873))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (node (lf 126456052375686) (lf 105564793733166) (lf 126456052375686) (lf 126456052375686)) (node (lf 106115490054320) (lf 130851011411976) (lf 106115490054320) (lf 106115490054320)) (lf 7315693637)) (node (node (lf 7527046280383705464964) (lf 6420178585559972954128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 131954818023496) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502109321) (lf 828739305840508940) (lf 119310502109321) (lf 119310502109321)) (lf 15906726061)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 792718756500865044) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 108862657576996) (lf 14027432137) (lf 14027432137)) (lf 16309182643)) (node (node (lf 10330573028832560988180) (lf 117658213859356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526453) (lf 1071953478740197424) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 8560172045895129923620) (lf 1810635) (lf 1810635)) (lf 3227913))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046897701) (lf 7896107282434980642868) (lf 7046897701) (lf 7046897701)) (node (lf 56630687899719) (lf 7674638242969750470664) (lf 56630687899719) (lf 56630687899719)) (lf 7986815079)) (node (node (lf 10671497359) (lf 95667175669776) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715618958) (lf 698139315229851656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 101165002326036) (lf 1663115) (lf 1663115)) (lf 16175194347)) (node (node (lf 99516339626117) (lf 109961363914776) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 936833944711200790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055269986450) (lf 114361021104176) (lf 133055269986450) (lf 133055269986450)) (lf 1684411689229533238)) (node (node (lf 972878684850651272) (lf 7896071241543333707806) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 1071964473856475204) (lf 1466539) (lf 1466539)) (node (lf 1810637) (lf 8560118003799113007142) (lf 1810637) (lf 1810637)) (lf 3195157))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 155653) (lf 155653)) (node (lf 1269907) (lf 112160789856286) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 1044943975603830854) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1044926381605847078) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046897673) (lf 117659824472116) (lf 7046897673) (lf 7046897673)) (node (lf 1468229559387742214) (lf 7674674271766769500168) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7986798663)) (node (node (lf 96217938911367) (lf 8855256889685120040976) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365777) (lf 792718755695558664) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 127553281785876) (lf 59928551661581) (lf 59928551661581)) (lf 16040943791)) (node (node (lf 810733704834072708) (lf 123155503644696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 1107970730551590934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 108863999754296) (lf 65426915254295) (lf 65426915254295)) (lf 16577880247))) (node (node (node (lf 1409392645) (lf 3375405) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 7084369473998944649260) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 12987084341976316444752) (lf 1062950675720011832) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421184014633310388236) (lf 1490998) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874311) (lf 8707908112678497615880) (lf 57729796874311) (lf 57729796874311)) (lf 13282160193960349040712)) (node (node (lf 10035389090457605750796) (lf 123154966773776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62126769446929) (lf 792718755963994124) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040730823) (lf 107762206408726) (lf 16040730823) (lf 16040730823)) (lf 70926084186193)) (node (node (lf 100615582834823) (lf 7895981168451274506268) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015642742935) (lf 1269888) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 127557308317776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135256306679992))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049348) (lf 8855401020266358947884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806208975238779568176) (lf 8559964864919107715080) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1062963869859545168) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 7379382255796850196496) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 8855446067257749012544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 129751768203276) (lf 128106595147973) (lf 128106595147973)) (lf 1941613)) (node (node (lf 936845489248256140) (lf 94568200896536) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1080969475564863632) (lf 792718756098211854) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62128917192781) (lf 8560172038198548529174) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504)) (node (node (lf 13745439023113) (lf 7527172387765978988572) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 972868789379727398) (lf 4362543157) (lf 4362543157)) (node (lf 15101272265) (lf 7969741127546529169444) (lf 15101272265) (lf 15101272265)) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 7046750245) (lf 131953073193006) (lf 7046750245) (lf 7046750245)) (node (lf 1459221259681832964) (lf 6789140484234552836104) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16443580645)) (node (node (lf 25840603766799) (lf 6420241635954756255760) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221903) (lf 117661435084876) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906121) (lf 6125057700878335901710) (lf 128107668906121) (lf 128107668906121)) (lf 16175177901)) (node (node (lf 29139004465157) (lf 7527091320773662916632) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337364) (lf 1044920335634071572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 130852890460196) (lf 14027399313) (lf 14027399313)) (lf 1675403390463279156)) (node (node (lf 119307280507029) (lf 8855211861385427648542) (lf 119307280507029) (lf 119307280507029)) (node (lf 499763) (lf 891813891691561016) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 8560262117887677497380) (lf 1728715) (lf 1728715)) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 117658348077086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 1107999867945271376) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 8560226095687728234544) (lf 15101321375) (lf 15101321375))) (node (node (lf 900799099506311300) (lf 3260771) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 7305793433487435923464) (lf 127008023060679) (lf 127008023060679)) (lf 16577798375)) (node (node (lf 6420178585566483398790) (lf 7527172381168909221904) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622097) (lf 936833943771676680) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323589) (lf 738671711339446292) (lf 130306155323589) (lf 130306155323589)) (lf 62129856946281)) (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 11141341222) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 12349079608) (lf 119311441748167) (lf 119311441748167)) (lf 1112522164304265398))) (node (node (node (lf 4630683653) (lf 3506477) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 105564659515436) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 6493893499862860808200) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 8707755023276515573828) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42333143965709) (lf 3211639) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 109964048269376) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 81373255860236) (lf 57729259986953) (lf 57729259986953)) (lf 16175145189)) (node (node (lf 97316511015053) (lf 85772107743256) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783057) (lf 936833944040112140) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966907023) (lf 135249997512726) (lf 14966907023) (lf 14966907023)) (lf 111225898279995991998988336)) (node (node (lf 118208171532435) (lf 95667980976156) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 882795697320525860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 127557845188696) (lf 53332287348809) (lf 53332287348809)) (lf 134155989614776))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 98967723868206) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664571351088) (lf 101164197019656) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 133056612319460)) (node (node (lf 112711552868493) (lf 5829873768000938803216) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 6493992581253686394892) (lf 128107668906183) (lf 128107668906183)) (lf 13429734148749316948012)) (node (node (lf 1543675923) (lf 6715398552731947221016) (lf 1543675923) (lf 1543675923)) (node (lf 16308936883) (lf 1044920335231418382) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 936831194455736342) (lf 53331750363153) (lf 53331750363153)) (lf 1085497268139327664)) (node (node (lf 48929945346057) (lf 7896125283639350624284) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 91269868027942) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 7969786163542802956324) (lf 778333) (lf 778333)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 3825524745) (lf 7084369478396991160372) (lf 3825524745) (lf 3825524745)) (node (lf 125907571875973) (lf 6494001586253917896712) (lf 125907571875973) (lf 125907571875973)) (lf 15906676933)) (node (node (lf 87420906365067) (lf 7527046280379342618640) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105872015) (lf 1753174) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 7305649321597894688782) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906480301)) (node (node (lf 10182836931263069331460) (lf 7527136356769936703512) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702322573477) (lf 10403102742) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 96768163708966) (lf 114912724066449) (lf 114912724066449)) (lf 16443662517)) (node (node (lf 101715094446217) (lf 6715425577628246376478) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 1071957876786708536) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 9076843009546522525732) (lf 1810525) (lf 1810525)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 95669054717996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 1098997066737025112) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 8560172056890246201400) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3260777) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 7527136373262611120182) (lf 15772016811) (lf 15772016811)) (node (lf 15503777927) (lf 7674737322161552801800) (lf 15503777927) (lf 15503777927)) (lf 16040911047)) (node (node (lf 44531361898509) (lf 109960827043856) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 1098963530357309448) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 7674737328758622568468) (lf 121509793800333) (lf 121509793800333)) (lf 62129856913489)) (node (node (lf 84023517546404981246148614) (lf 7526983236581629083676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 13288824902) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 129755526299716) (lf 119311441649815) (lf 119311441649815)) (lf 16577798361))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599370608644) (lf 109962706092076) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953575599) (lf 7305577260705321746440) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 8707908145663846449220) (lf 876645) (lf 876645))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745221) (lf 7674512144379207122956) (lf 57730333745221) (lf 57730333745221)) (lf 1925227)) (node (node (lf 114910844559503) (lf 7526983234382605828120) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607917) (lf 1098963530625744908) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071971074081079438) (lf 8781388851895389683734) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507192107185)) (node (node (lf 118209782145159) (lf 98966515908636) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 1071946881670430756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854838808) (lf 135255500439656) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 16376365244))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 100067236438150) (lf 105564793733166) (lf 100067236438150) (lf 100067236438150)) (node (lf 106115624304824) (lf 118756383326216) (lf 106115624304824) (lf 106115624304824)) (lf 7047258181)) (node (node (lf 112711552966797) (lf 85771570872336) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 1638472) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 8560027917512914272268) (lf 128107132035269) (lf 128107132035269)) (lf 132507057873101)) (node (node (lf 12013723795) (lf 95667712540696) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 10403086356) (lf 1482805) (lf 1482805)) (node (lf 12396644407632368042000) (lf 96768029491236) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16443662515)) (node (node (lf 48932092846101) (lf 123155772080156) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526455) (lf 936845489918836784) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 828752499980042276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288637449) (lf 105565196386356) (lf 3288637449) (lf 3288637449)) (node (lf 125357748953220) (lf 8560036922513145774088) (lf 125357748953220) (lf 125357748953220)) (lf 15369543845)) (node (node (lf 96216999387271) (lf 94567664025616) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 131955757547606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679563) (lf 82473304375316) (lf 1679563) (lf 1679563)) (lf 1648379043718709294)) (node (node (lf 86321931657349) (lf 7527172385566955733016) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 828747553654112278) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609772716176) (lf 127554489745446) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16443547829)) (node (node (lf 972878684850667668) (lf 100066161770526) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 936856485035114564) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 7969786164642314584102) (lf 15101305037) (lf 15101305037)) (lf 3490065)))) (node (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 7527082324569524437036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 135250333139062) (lf 1548469) (lf 1548469)) (node (lf 12986944728738600517712) (lf 8707800052675719594040) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 7896107283534492270646) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 8707800026287440527368) (lf 48933166964805) (lf 48933166964805)) (lf 15503777959)) (node (node (lf 26939175837705) (lf 112159850332176) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672337) (lf 698140415009931276) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898132620) (lf 8707908119275567382548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856716849)) (node (node (lf 118207768879251) (lf 6641602571436743295004) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 15838961772) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 129755660517446) (lf 135804116066455) (lf 135804116066455)) (lf 16443580601))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 98967590576260) (lf 117659287601196) (lf 98967590576260) (lf 98967590576260)) (node (lf 12819226783) (lf 82472499068936) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 8707908146763358076998) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 131954281152576) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852041) (lf 90169349013516) (lf 48933703852041) (lf 48933703852041)) (lf 15906726059)) (node (node (lf 114910844559497) (lf 6641602569237720039448) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564880044) (lf 698140415144149006) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 7305739397988488773654) (lf 1712209) (lf 1712209)) (lf 132507057856689)) (node (node (lf 7896026202252887867526) (lf 100066027552796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 828753601303609382) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 135256305746036) (lf 123709622509721) (lf 123709622509721)) (lf 211114890494016))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652230) (lf 109962840309806) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613893) (lf 134149546344456) (lf 1613893) (lf 1613893)) (lf 7852564549)) (node (node (lf 7527046286980976582794) (lf 7084261372214724771856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015240155303) (lf 117661435084876) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 1062926486464200716) (lf 128106595131529) (lf 128106595131529)) (lf 16175177957)) (node (node (lf 1220629) (lf 8855247886883911794712) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 828747553519894548) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 114360215797796) (lf 15101206733) (lf 15101206733)) (lf 1108019665060905138)) (node (node (lf 10330573028832560988168) (lf 131951865233436) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416622745) (lf 1098975076504469552) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 8781532974780047196196) (lf 1810587) (lf 1810587)) (lf 3260681))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046733833) (lf 109963242962996) (lf 7046733833) (lf 7046733833)) (node (lf 1468229559387750471) (lf 7969786148149640167432) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 7047274567)) (node (node (lf 11745239183) (lf 7379508356586416799760) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 698140414741495816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 107762072190996) (lf 1679437) (lf 1679437)) (lf 132507192090799)) (node (node (lf 6641530511650192507012) (lf 7896125281440327368728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 972862741730230294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 127555160834096) (lf 1761367) (lf 1761367)) (lf 13798700558169410289718)) (node (node (lf 237595) (lf 8855301933377975222302) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 1107993270875504708) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 828753599491670054) (lf 14832738461) (lf 14832738461)) (lf 3277077))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 90119) (lf 90119)) (node (lf 1269899) (lf 117658348077086) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1071965573368102982) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 7969822198936891752496) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940896786848186376) (lf 123157382692916) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14430052551) (lf 7969822176946659196936) (lf 14430052551) (lf 14430052551)) (lf 7986798631)) (node (node (lf 10671480967) (lf 100065222246416) (lf 10671480967) (lf 10671480967)) (node (lf 62125695688749) (lf 828747552714588168) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947084) (lf 129752305074196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040911023)) (node (node (lf 810733705035423876) (lf 131951596797976) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1499191) (lf 11006148635) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 114361557975096) (lf 65426780905495) (lf 65426780905495)) (lf 16577781975))) (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 100067101294636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 7674476113383164837896) (lf 4362592311) (lf 4362592311)) (node (lf 123710025179345) (lf 1098979472739041336) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 117659958689846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 9003074032256896827400) (lf 44535120453641) (lf 44535120453641)) (lf 16175145191)) (node (node (lf 10035389090457605750792) (lf 131951059927056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751783085) (lf 828747552983023628) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027382927) (lf 108861718052886) (lf 14027382927) (lf 14027382927)) (lf 70926084153425)) (node (node (lf 118207768879239) (lf 8855211860285916020764) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505322663) (lf 747687708499165220) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 129756331606096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135256306548920))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601592) (lf 90169080578056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 1098992666878574672) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 83572547584016) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 131954281152576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 130851279847436) (lf 110514274869385) (lf 110514274869385)) (lf 62129722712141)) (node (node (lf 936845489248256136) (lf 7895981166252251250712) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691421747) (lf 828747553117241358) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 8707745990788493377558) (lf 53331750395921) (lf 53331750395921)) (lf 8892402629997261095088)) (node (node (lf 31337759301653) (lf 109961632350236) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 1044926383417786406) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 8560036937906308562980) (lf 15101272217) (lf 15101272217)) (lf 3260675))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 3825606695) (lf 1425454) (lf 3825606695) (lf 3825606695)) (node (lf 1459221259950268420) (lf 7969732104954111623176) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 15638241477)) (node (node (lf 9961376916589078724614) (lf 6641602564839673528336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 96218744414351) (lf 8855446073854818779212) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 6493992582353198022670) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507057627309)) (node (node (lf 10182728842672787832836) (lf 100065759117336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93091568025198314593222676) (lf 1071941933398343700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16175079633) (lf 134151425392676) (lf 16175079633) (lf 16175079633)) (lf 204517015322676)) (node (node (lf 101715094462601) (lf 94568603549726) (lf 101715094462601) (lf 101715094462601)) (node (lf 499755) (lf 936849887965347896) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 8707836070477622345764) (lf 1728667) (lf 1728667)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 131951999451166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 114359612211280) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 8560262124484747264048) (lf 1827031) (lf 1827031))) (node (node (lf 900803497552822404) (lf 3178857) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234443) (lf 123157382692916) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 7674728314962298044424) (lf 118210990497927) (lf 118210990497927)) (lf 15638257863)) (node (node (lf 1187857) (lf 109960827043856) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 972862740790706184) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 792714906867990548) (lf 114912724033677) (lf 114912724033677)) (lf 70926084202605)) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 11812429872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 108864805060676) (lf 119311441748119) (lf 119311441748119)) (lf 16577896681))) (node (node (node (lf 4630814725) (lf 3359023) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 8855301941074556616748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 7674485120582419595272) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 8560226106682844512324) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 8265042170506912530496) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852101) (lf 6051198665889813790732) (lf 48933703852101) (lf 48933703852101)) (lf 15638241481)) (node (node (lf 114908697059469) (lf 7895909108658213191704) (lf 114908697059469) (lf 114908697059469)) (node (lf 132504104607919) (lf 972862741059141644) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040648847) (lf 10067378198) (lf 16040648847) (lf 16040648847)) (lf 111225898279994892218925104)) (node (node (lf 100615985488007) (lf 8855220867485170778140) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 891802896575283236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 135254426697816) (lf 53332287348761) (lf 53332287348761)) (lf 16443613373))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691389105) (lf 107761266884616) (lf 106115691389105) (lf 106115691389105)) (lf 1876069)) (node (node (lf 95118293049477) (lf 6346382602065745772560) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189316623) (lf 117661166649416) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502125705) (lf 6789140486433576091660) (lf 119310502125705) (lf 119310502125705)) (lf 13429720636300764741676)) (node (node (lf 10134659219) (lf 95667712540696) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1071941932995690510) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 8707908120375079010326) (lf 62127843385361) (lf 62127843385361)) (lf 7986913395)) (node (node (lf 48932092846103) (lf 8855355975473992138780) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 828759098861748272) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 792723702961012772) (lf 761939) (lf 761939)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897703) (lf 100067638165556) (lf 7046897703) (lf 7046897703)) (node (lf 125358017413317) (lf 6789149491433807593480) (lf 125358017413317) (lf 125358017413317)) (lf 15906676901)) (node (node (lf 96216999387275) (lf 94567664025616) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746023) (lf 1835104) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769480) (lf 8560027918612425900046) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8855504637150434525356)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 738675561106538518) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353741) (lf 101166210285606) (lf 132506252353741) (lf 132506252353741)) (lf 2007269)) (node (node (lf 119307280490633) (lf 98966650126366) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 1107986673805738040) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1044925282094219300) (lf 6510321741) (lf 6510321741)) (lf 3408145)))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 7895990184446622285868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581245) (lf 1071984265065775208) (lf 1581245) (lf 1581245)) (node (lf 53332690018385) (lf 8707746009480191049784) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 1053937981860438154) (lf 105565330604086) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1035945575462789254) (lf 8560181037701221892104) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040911015)) (node (node (lf 26939175854089) (lf 112159850332176) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703085) (lf 1107970729612066824) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 8560181044298291658772) (lf 130305886822541) (lf 130305886822541)) (lf 62129856913457)) (node (node (lf 84023517546408279781031942) (lf 86871887822876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 13959913552) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 135253084520516) (lf 135804250415255) (lf 135804250415255)) (lf 16577798329))) (node (node (node (lf 13221568645) (lf 3391803) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7674512142180183867400) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 8560226107782356140102) (lf 942181) (lf 942181))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 112163071557696) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166948361) (lf 8559955859918876213260) (lf 48933166948361) (lf 48933166948361)) (lf 7449976939)) (node (node (lf 97316510998665) (lf 86871619387416) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030833297) (lf 1107970729880502284) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071978771065159822) (lf 6789149499130388987926) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132507192074449)) (node (node (lf 6715326495144419672198) (lf 8855247889082935050268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 1107975678689460260) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 15570305128) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 15839494332))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 126456052433063) (lf 8265006131814288850990) (lf 126456052433063) (lf 126456052433063)) (node (lf 106115624304816) (lf 127552476479496) (lf 106115624304816) (lf 106115624304816)) (lf 7047258149)) (node (node (lf 6346382602072256233604) (lf 8855139796094808195088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 8265105225299742343240) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 9076536751577721241612) (lf 114912455598217) (lf 114912455598217)) (lf 132507057873069)) (node (node (lf 14161207443) (lf 7084360455804573614104) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 738675560972320788) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226405969936) (lf 101166076067876) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16577880275)) (node (node (lf 48932092846089) (lf 131951865233436) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639129) (lf 972874286937866288) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 7305793448880598712356) (lf 1827037) (lf 1827037)) (lf 3178761))) (node (node (node (lf 4899086345) (lf 3293529) (lf 4899086345) (lf 4899086345)) (node (lf 7046832165) (lf 7527172400960118521908) (lf 7046832165) (lf 7046832165)) (node (lf 125358017388676) (lf 8707610875103090622472) (lf 125358017388676) (lf 125358017388676)) (lf 1892455)) (node (node (lf 9731956871) (lf 7084333429808762830864) (lf 9731956871) (lf 9731956871)) (node (lf 8781442908838841073806) (lf 698134917183275016) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 7674521155976508391444) (lf 15772262603) (lf 15772262603)) (lf 1648379043718676526)) (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 882790749182656534) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 135251071254566) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 7969822186296669536392) (lf 7527136360068471586846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 972885282054144068) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 8560081975002093977638) (lf 1843421) (lf 1843421)) (lf 3522833)))) (node (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 98967589650476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 5239505895649074839560) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450695256) (lf 936849886153408568) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 13624254603) (lf 3162479) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 936823497874341896) (lf 57729259987013) (lf 57729259987013)) (lf 9076870068535266164902)) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 10403020812) (lf 4362477585) (lf 4362477585)) (node (lf 14027415751) (lf 1044916486001197076) (lf 14027415751) (lf 14027415751)) (lf 70926084186217)) (node (node (lf 87421443301511) (lf 6715389547731715719196) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 15973179502) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 135253218738246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443449529))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 125356406571173) (lf 123156845821996) (lf 125356406571173) (lf 125356406571173)) (node (lf 864796144030826654) (lf 7231799291609604079624) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1594336947366314084) (lf 8707836094666878156880) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 95118293049483) (lf 3178881) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 1572928) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 96766418878476) (lf 57729796874249) (lf 57729796874249)) (lf 16040943819)) (node (node (lf 792713258540826760) (lf 6715389545532692463640) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080961229026328720) (lf 10403037198) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750395977) (lf 7674674279463350894614) (lf 53331750395977) (lf 53331750395977)) (lf 132507057660081)) (node (node (lf 7896026205551489900678) (lf 7527136358968959959068) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 882796796832153638) (lf 4362543159) (lf 4362543159)) (node (lf 14564384969) (lf 16509829238) (lf 14564384969) (lf 14564384969)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 3288653861) (lf 112161863598126) (lf 3288653861) (lf 3288653861)) (node (lf 1459221259950293061) (lf 135249057988616) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 7852564517)) (node (node (lf 7527046286980775231620) (lf 7526983229984559317008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 123158993305676) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 90169483231246) (lf 128107668971721) (lf 128107668971721)) (lf 132507057823949)) (node (node (lf 15944596496403) (lf 98966247473176) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 882790749048438804) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 118758262374436) (lf 16174948557) (lf 16174948557)) (lf 2007157)) (node (node (lf 10330573028832560971784) (lf 6715389548831227346974) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 1107982275759226928) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 9076680879959936892964) (lf 1827027) (lf 1827027)) (lf 3326217))) (node (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825606665) (lf 112162266251316) (lf 3825606665) (lf 3825606665)) (node (lf 1468220762355195910) (lf 8560081958509419560968) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7047274535)) (node (node (lf 96217938911371) (lf 98965710602256) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 10402988040) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 108861583835156) (lf 59928820162629) (lf 59928820162629)) (lf 16175194343)) (node (node (lf 702645114753925252) (lf 8855355973274968883224) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002857885867424759956) (lf 1044920335768289302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 135251742343216) (lf 48934106587159) (lf 48934106587159)) (lf 1684411688424226870)) (node (node (lf 253979) (lf 105563719991326) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 107762542444612) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 8560226090190170095654) (lf 1810589) (lf 1810589)) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p27657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e7e76885eb1f3b055c2bd42db8d7a0b6a7cdc67d09013e662c184829f2f0e6c7424f558d363d527c4c1ed1f113cc60358f308a5b14b42f5459d80d6167424b4f95801203a27c9c3510eb93e4639c86b2913322e444c45399e9214d629a85e10a713e3e32e87648fd322dc3f448a1915e22827c6c29d0cb614147b1459783d6165a7c5c1ef1f1300cc0474f4f8cce3d3a7c3c0fd01213e160a681c9005a05aa7c1c1d30b693e067b58f5e9ef73dec03d4f7f8cc61ae439886ee9efb18cc2404f7b8fbe20ec430847e9ef307544264f7783de00cc04548b38b8607d243bc78b076121ce0f0808e909b00b42da887310ee22e443d884d1166119431b877c9eeb1e143264f738f961d927b8c78b0b493dbe7a18f3c9edb12047b5c0e90fda216a7b4c5e50bc2167a7acc84d117201647ac4f67805a0534232819510961ffe45b87fe8b2f165c1cf81ba9ecb13d429b4f638d6e1b2a115c22b1e193cc634784cd1e613d8616f8eb68a2b145428585ea9d731a342668eb89ebf1a0c24042db85b60ab47aec0a1052d0e162fb83849dab013424043a7809a3d2a1d1c3a3074e1002429c4c50d651ebe37787af1da91e063428f390b0e217c3c0887b11651f2e3e588529eb71dfc326477b8ef601ea7acc8591dfd3d367a6807a9eaf1ae43774f55873a096a778c7f510211dfe27c86c28ef73bc4426463b8efe18ec3bd4f5380463cf27a7c0411e9d3d463488ebc9e9f136423a4f4d8fbe20ec4308efe9e971a142c084829e930b8475b4f4783e202427a2c00d1cb93d0e74388589e83192c3844f3f8572145c06d4f3d8cba11922d3c4c71dd916962d285df0b4d3cee3388eee9e731a142c384829e6f07a479ac05d011d0ece34c8061092d0ec61d883f507651fb645787ec9e671924798c595092d3cbe008800d036d3cb600681b89003228c4004f2b89ca02421c2c5691da50e061c283ef07013ca630784870b3d3a160368e84915b159c445c60b0c611de631f8779111622e445641bf8062022400980da837706fc00a81ba9e4f3c9c7948d6104f23622794c27d050a355a793cc57189a09ec6234f25807608f2791c42b0c0a3b1a4b0c3c907760f144b04f2189ea14ca78fc14f02f93c7600b80c11cbd3c6e31784e10c6120ae453882a814714e429880a302193c6635c87088203040400c4f1788720eaa78ac14f03713c4e32086430e113c460a781829e1f184c2f54f0d81360432785c09b01b5399e1018e670bd53c262eb85db0a6108ae309822a906b22d441a4f078ce211da116c43d0459086e100821a9e0b026c06c4f03851e0062780c43508a13bfe34484809dfb016424148a9914622a277dc34908013be60f48ec29def01040bf4ef58d2e19322c7c1570b1e15ea779c69700be0962778c8b90fb1215e42b88b70fad3bbe26d8eed806e11d273ece7d04693bae20484469dd322dc42b4ee79dce3ba46ba825f1ac13ba613b826b1aa53b9e6aa8d7d04ca35b2772c5dd0bd2146a771c05d01153b8602d8edf80c214ca76ec06d0a653b6e32a84b108c53b6627a851a9daf0a342004ed5855a1002769c60b0c593b463a985ea9d9f0a34050810c81c3053c0bf40dd81ba003c0704ecd8a8e0492763cec70c3d3b2e0ff842f03160882764c6211d8f1124762c885110e21123e7c203045516262c487cf1025116e2fd87b6830f1ed43db87510cd619320c0c1810022061a22cc0350ce60dd4121409388b60fb422c4091812600340484ec380ba02423e1c04108e11f0600587c30f8139de1938e76900722d44014ec18cce11ba75fc6690d653af61cd825a9d773a843ee4eb98b26125a75bc69104b13ad605082e702193ace1a884009d631324757c68f092d21d602081828f931f2443a85b49d5b010c00c45138cda144c23747fb91721fea44fc8b7113d1f2e3e588aa969f2d3c2f54eab8cea010c2394ea990f6214a753c74106853a962be85b4814b081c0524ea385ba0b642004ea1914621d274bc5f509ea157428d48198a4e149417c47d5903218843ea8888901f3a5c4074e9f8d36096a74ec155036d3a6e0a781b69d2b13d474a4e9982160be274bc8bd10f92f565ea852717a53a562ad8536845b184c101810b04593a061008e809d271a7412e4e91882a115a747c84f0fcb22bc3f24e8d882e115a73fc2011cfd3a2e0b58e8990a21ff645187fc913722bc44d4e8791722132742c69d04b521b645e886c9d071fd443f487190fe209e45d882690df221c43847cf8f9e21ba452c20111493a062fe8e7f882a086a73ec85310f6206a73dc84d117221ca728c5fd1ca122962ff88a49cf3213445c8890914b108c10d47d18fa2229273bc41308a139d61ec8e529ce70fec17e4e7181a2086a737c28d058d39b621086ed0f7139ae1328d689cd31f443f98124900f20fc3fac8bb100d1f4e3e987f49ccf055c1154e658692398e14684190801398620d81770431397e10d82170836060a72ec67108e9211e3ea8846905f22f44174e5b829e006272cc2030459395e41e8e55917a203a40bc887102d394e20884509ca3080406a841f04352036214840903fa0c0c22480ab108a08443e9880c9c9f07f40558211089b049440388bb0fdd08661008218889711341f1844a8c4b07f42f88409041d188e0ff8605085608822e6c6250b9a188a726c3c1084e112a725c4f90a61) (q (ReplayFast.packedGroup 6 0x23c0878031006634840278d53197a35947f7809705aa1fac0744539917a357429c881f19ca017c45a8dd919d5207e29c8d33117a357440f87a10a72357445e881f1fc633ac3338ce904ce3f6c673481f99de3f4c0308dd88a7322f440f805f116a244402f808f0062024429c81449223207c02f8f671ab91f163e280e8903f244469987a1103d377e01b8ddb8cce11ca40fcd571222207c6a98ff31aba3f746ed4ddd823635526e1c5e10c61334633f86891bc524466ae8ed3103f22f44588d5d00c20ecc7578fd5092e19dc488804f011e024401b8031021e370c66880971bba0b546ef80e9071a1fb440f4ddf9bda12c46ef4ddd9bd612c46ee49119222376601b808e9a67357473880611d5e3f2a45ecdd903e207bc7e88d33117a22c47e38d5b0f360e046908cf91ace3f5c1ae8d569faf29ec2c387951ad13f1e0f880311fae23f409b8fc69fef105410c4ff5886e089a6ecc8b11a663f446ec4ff384ce35527e3cd571f8e35827f8c85d1d4216da7f6c43b044d3f5e0f88fe69fa3018445a8eaf117a3f4409b8d611aa609ac6aa4fd180c23df6018808c9a6735747e88d331bb6357247ec05f011922f665e8d5d11fa22f40f88f7d1fae35642808fb11db22b227f4c63308c53f5e0308eaf116a3f9a7becd331bb7356c24d8d589a6701847578d59096235823e2c7ed0f89244669984b11a6122f666f8d5d12223f8c47e88bd116237666ad8fe9159d24466ec81ed1aba3e8c6ed88fd117a22c429a8ff11221376647e88b11bb13bce1708ef29e7720dc4274ddb91fa22c403088b51bb207b47f34dd99a42357c0278d6119f2356465e8849029a009404b8fd6917b22f40308eaf1bb637642588de491fb337c7e88f7d0cce3f8c7f681ef03e23cec6ae8fa30a6a21e40a288fc9fdb3df43338fd11aba3e8c7f188b10a6a21e40a289109efb3f447be8fed03de07c479d85351aba3e8c47e8ff180fa05146f08fe691fb0e0447e8d5719f20d746b34cd39976160c6694fed9efa3fb40f68d5d1f463f44458891100fa051429a8ff11bc2354a7f8cd5b1dfe21647f7c05119f232f4690814d004a025c3e04fed9aba3e8c7be8fd11fce017c7f68e4f9c9e05127f6c8b1122324447f5cd5b1fd3357c2c18d209fcf354c7f2cd5704de35827bec03700c23df27f1c0611d5d3f4601b8fd11fc3199c23a4fdf8d1614d27eec6671fb721e429a4fd19aba3f440308ed29fa335747e88ed29fb32ebc2f54fd1806e3df624b864108e933b6309822899ab140423148b99efa118a458c8b919aa22c40188fd11ab9335602e8cd51d5e22c401b80111aba22f40f481b9037a10ec72c860d0b9533ae676849b19d53f5e3df884a91730174458801111713f46040890f1f47337c08a8cbc99ab22c4008805d117201740f38fa31aad207e40f824a99a333542588cd09bb712ec2578dda916322c402e8fd09fab1a5424b4cef99de12946764fd399de12c46754dc39b8e12c46e14fd1811e079c6ab4fcb9ac212ec6af4fbf8e521c746f54aaf8a023b6a3a8c7ad0ea21eaa458c3b700ba35740478f3703c2357c7d18eaf0a6a39c44588fbf10f235546b580930c32110c5574fbf99f20edc33283811ace0d7453c4fa39ac23efc29a8fa31bc23f1e1408d549f8b009428084609f7f22d46b08fa384de354a7c8c14f11713e362ef85e50a653d9e45a8ed39ac212946ad4e719abe128c6ad4e658172006272fc60d1cb1393e29a8de185c2375e34b8258917b22f46f0849b1bb122f625784a31bad22ee3058f2080171ff400548b9837206f421d88b78c26396245ac69d092d22c6769860b1cc91ebe33587ae915f07247b348a780d23f2a451c2011cbd22362078e4e8f03015c3c0488780ca3f1a442c0311f8921ee02d8fbe90f31a2c7c8420f8e263e320fec1fd041d088e0ff822290d717f4738421183fa0842105c1fd041508360fe820c844307fc110421f83fe087a424c4b51f451fde42487f69077221c44247cd90761f323efc83b0fbd217e43d885e8fcf21ec3f34865914e21923f9c8a70fe520c645a8830904722d441147c791761f1a431c8bb10c5175645e85d4906722f44194839914622c241bc8af10d51f8e45c87e28f7f22dc3df463f911a18fa2eac8790ba90fae41c83ea8f8f20dc1f5400b8f8e002a3e2c7c500151efe3df800a8f9b1f340054f5f80a63d7a799c06b1e653cae0f88f2a874f12ac1d34eff80b23bfa73bc4351ced3afe3488ebe9d6b019475a415b840a056a10ac2010429085e1008216843b080410e4229840608a2117c203045d089e1018226875301a41d4459d8d3216727a8c0691ea13d860328f609d2701b47494e6d8bf639b27e7c50f08e53f361fd83f707593f2e0dd80f904a93b0e0988ec29f93066400c4fc7826202327e2c137011103b607680188597017c16f8258858b0b141f882ca9f87176c29b4fc19e7a39ec2dc4fbf826202227dec70d0d493eee0988f469f4700b47d14fb9802e035a7dbc0fd02893ed6267859307653ec62eb8e658bb614ca177c4391cc90ba602f8ef30d2e0ba41778fb09f67017c7aa4821907620827d8c25b072b0e542004faf89ea147274fc03709b63cda1d4c3a91d3d3eb63e088589f5717942d44fa9859a03a21cec39d1f4f1a6c12b4fa584b609641ca8ea29e3b17f478e4fa38caa11927d0c8070889) (ReplayFast.packedGroup 6 0x3f412c4893829e03b478a42f185e2375a43ac0571f31207e3b4864c85631d3c79e877d10722142001c00319bd02d620082b10d7a02d23e0c0290a021efe2ab886910ce3a1c77488b88c77014c7af82d31ed5059e0a7887481d70d241bd4051852a1932004c5df0bca14da001c00300a63574028805f001203ac0b38fb30932357c6b484e509b607c43428d611ab2120432a88591dd23a1c44780e70d4a32f439488851aa90e8e2f185e90a650b667a18f5e82cf03ac00180531aba0144004805f0932355c6af84e509b635846ac867d0caa12041408ee91aaa223c6f087c10d4903ae001847900a2017c00484990b560b6422e84e70d22096c1c380eb1f6618ec6b440eb8012014400184791aba017c2d582d908ba139c348825b04b2014c24c816701d60e8c6b440eb9aae16ac45e81c3039e03ac7c88d208c77014c7a585810aa7217441c863a874714d438286af1ee90b6616c80091ab213746b042d98b56000c0298d5d08f2014402f800909321a8433e84e7090200dc42d885d106e3a841d18fb305b2043c0448d69038616042da42d99aba002424c855300a2017c6ae872905b211e429a43a38cfa014c2408ee9111e15fc01b83a31f46358c28b87be87470e8c1408d56874719f4029848110b620dc1d187150aa7059c2ac43a380be359416ccde11aa9000e00183a31ab502d604e82968007000c4888d5a8007356c6ae80b500a2002416c84c70d3a017c74282590e52046c5c48d5900061c0c1408d571f2e3ecc17483d51a4235a42c28421148a0c4c56040038caa0b3424c8d650cf21a94448888f1d0e1fa44248cf91f22348402780e90006119216cc051016a3a1414083d71aad02d600480b505b2356a1d1c00905b3133c6af40b580a2017c00484991aba02d40878ddd1f462e246ad8de1110a1344263869d1d0a35940e18d611ab2096433c87150caa0b3416c86a51122223c44988951d0e227c41b8ea110921bcc67c86b703c2358c69082b9103e154c2db84fd0b0a03746b482130745207e2a3865511223a1c22f40b59aaa002440f897900a2017c4428d5d0012014402f8de10932356c2638d651ab232f438a80e70a0202d240fc05100be378440f85351223244400449799ab624462688d60903f0024028805f1bc2207c488804f0932356c2638d651ab2348433c865503c233e442489339cf21a92488cd5d0012014402f8de1103e0214043805f0932356c263869d1aca356412c86790caa0b343528891111e224c74387e9106e039c42480e90aae32f467c809509fa00640b780d8903f35743e0c7151ac916e621b845680a3337c6a98d5d00a237742dc800909321f0426e8d551ab2014c77f82cf10b61fb4074800310b23a1c79e82671aae1e746b347c18f8209ac6b047c180a235522eac65b012e00a414e80b71d1e118a2dcc0090baa014477345b384d637922aac4ff1db5052e76d80b59e76155a028c05119bd02662dc8e7b08c101466a98099122200242728d5f1aba002402884991dfe2174750893313e621643f18e8709a213942d98555010604dc65e8979012e00a428080b50f8208240a5817e8b673e8c442805d1fd6059c2d945559aba002424c8eff10b620dc49989f3103e155427e850109fe32f46b18a01857206fa4f9c49909ca357c77f885d1d42070c0b385b892f333e47e28cbc926713746ac4911801202642eac4d11ab502662ea8099001235744888d53093233446ad8eff1dd2223c6b08d590caa3394352491189b6357a45ecf4b0b023fc22eacd53001202642d584e719a23f942ea8d60916317dc3d845d58baa002424c8d5d116200dc0878fa30112356c0098eff1e7e3ba46b1888f0afd22c66ae8009093200dc40f8d5b1dfe216c41b85590aaa1c8427e87bf1ac5207e0b38d5c90031fd431247bf8cda11da2eac00903ce175230bc6530d4917560e185ab093235746ad8feb1dfe217475081670b6d15fe32887210d4902666a98cdf0012133c7f28d5f0012018424c8d5d0baa02644428fa31ac232f40738501109e20dc2aa81678c3235aa04cc00903ce07b46b08051038612646ae857f014e34845c58b8719f200b4424814d109621443df87fd1d4202640b3457f893235746908cbd0afe33e22eac009098e35622bfc02d012e140440041679f0a059c2dc85b5081a17c410886170afe17544024801829a1fae3df884b08c114e67748efe81d733e46ab81d51abd0026004805f117a02440478031116a393a073c029155d002666f8d53001222f4458853901ce348477f886110421a2402987eb19da065c1c380ea8fd725e440f819301d7092c1678d54801300247f18d5a81cf354c45888bd0a7200247f18d5b00a635740488137021e1a2477f885910b6218474387ed1042039c075853519da1a2c43c87390c86065c1c3824b059a1c220cbc1971402062c54e4197831e06344f940eb92f2161c2c18d690f2a357a073ccbb012e03a416a8d3510f2193c3338d3100523352004ccdf1dce354c45888bd0a721fac048810f122204dc6ad8933009e3bfc42d885d0fda20047f38ad901ce03ac00480970492065c66985870f32335a56cc5391aba3bfc42d88371ac2063465e853519ca155c56c85030e6a358a672c7271ad524ce4bc85870b063f9c6b487991abd24464588d20903f33b449947eb917a22c40308fd50122))) (q (q (ReplayFast.packedGroup 6 0x814100803f02fd43be35c8ef4a1db0814100817ea1d708141018595037143a6026804b00922f4c5dd8f9716e5439e142827d179e1bd45d450e58cda134c239c50d08e5438e2ad86b2a1c31a2c29850df8bd2178c345868f0a6143761f985dd0f361ed20f5c20507f20ff410181b9038207ac1d648ed8242140447650db812e044c05b50d984ea2eca600d0d9180212f460150d9894e12ac60445d58a0a175286bc89d1d52118a86ac3ff07f22bdc585812110322c32869d0d3008600dc58050d3961200d45d650d187363cba867cb2909422ca459584b30a4e2cb2866c2050406070c0e881c517562dbc1cd81b6a19718141f350bd80822d5a5e4c207040642f22c9c593075d2d0e1f985dd0f6d0b3e5a182d3059e2f225a1c5e90bc617742f38b4305a22d3a864c2070406158408650c784c62c12862c205040e0062861c42b088d4306860825f04ea2c0a860cba704d22c0285fd0bf04ee09ac5d350bf9766097c5e350bd8266043285dc277166142e60c6821ea16f16043e48f4aa16b1a747e2c06d1f8942ce1ba823e8dbf02cc10846d58daa1b7c3264de9884617fc6f487b70ed242ba420c427071e111c41a88408d7f1afc2f550b18be240121bcc8a50072420a0d8c1ad03620062122c379048942be36e86d30c9942b63b687750c9942ae18a8073025142a621d861103661f3a853c6031585429621d81a1044d428e30881a30451428630881a30f9d427e21d81af044d42762f8908ea13717c48478e830c3d42662f8908f212f3a0c31047f78fee222284ac6711e7e11d4068821ca12717942f085a287cf088c154c80f0c3d0a9615483e705494246071853a9f57183c7d5853aa11f103c05582109c6f18144ff4e2f9c5e326c2508e369eaf1ccc7ab462d81ee124c29a46098c1216ec31650838bfe420a846c1770701422e2eb85db2089421e2038303210d42262ff8de988461ed26e4cc6b1bd209c46e4504d8ac23b62339c5ff20990916339824485f717fc73042f785f60fdc17b50638836418a843c28b054d421606588a4a107108c10c50818bee22b283fc0cb042d41f61809048a0f71b1483550798af2056a83bc09320eb10d419f507387be1152838c4931e4141be20b83d2a0db17dc835c4170f6d41a60328254a0cf3a1429a506589f60292228c435065a1142831c1770429418633782409ceb10d473a505f8b2214ea7a0c6491e8141763ab857aa03717e480d505b87b6115282cc3e5071d41262058347077608cc1b090490551415e337823ea0ab105480450538ac20512828c0cb1d0140563cf90149ceb0cb473a504f85160c1c153504d88461eda825c4f50a3141264188828a08f029c45250458ad61c0c07e8536a08703dc37f84950a6941063b887b4a06713ec8194f17849a3c5a81fc6e10dae193281ec333203940ee12380fd05e540e62099023203940de2099022a06b031405d8018a06703c405250318cda11d2817c421205b17dc3da502b906a204a814c69704ad409e03282f8a04b19bc1215023914a17fc15c87b69fff104c1938ffea0430324452501f892219321c8c249072140761ef8092a03715a4445501980ca006280bc5f90b8e4056305862ea027182c2b490118bee18c2807c6e50f6d40361ed8092a01310cc804500b8866105c804c3d508a9401e20b9000a00b058c0fe50038c1216ec3175001865a3ffe21a84569ffb17e47fb4ffb81f20be2432c50710ca202a7fcc673047d3fce064821a9ca710cc1e68e529fe300fc11e4fef8cd208fa7f5c5f91cfd3f9e2fc821a87a710cc1e984549d9b02bc072830504463b347f2c7f310293c560f08f149fc719a47eec03504813f5e7e984d10352023a7e9c4d11fc5214e33388529cb7018c72d4fd182a20d4a39bc7370d650bc603282f09f9f00e473281849f97007c25b84649eeb19d47ba46f7807e1bda7e3c6111cb11d563aa83529f8b19d40218ce49e3f0964177825a9d7b01a475e4377807e0ddc11e841f1e3d3ece01f867306f2090a7d6c03d08e13e8e33a804308ed1b0636082969f3317ac0a9857a9d1f0b7c74744c38b2a130c45a4f75808611d22c8c5910b1a17aa79dc66709aa3cea7b3c04319cd3cfe0208e5c9e7700f47e7452d8a5614b279bc8370fb51bde33486f586e6090a31cc6f50c721bda771c66108c533563308cd49db71d0426a86b289ef13dc3614ed38d1e1aca753c349075d3a3e09a833e9cf7053c3e745398a721f5a738c06d1f49393e09d8741068937b60348ce69bd70acc7d28641048609041b482ab1d4610041cc825485670acc1b8823c9bc71a7412c4ddd85561002171c2e3089e3a9a6ecc01d0222359a6ebc683009a007408f8d650901359e0238f5f1acb215c03d42bb86e20aea6b1c05f011d07a60f48ee29ab7106c10a4d5989ca00d479b4d558ce6090a69ac34908720eba699c4191cdd34c60ce815a9a4301740f3808e99df00d402f8ce699d719a412042bb857608f2674c5830946120a673c6910cd2339612d825904860bbc1204cdf8e821aca66bc6750481334e779853499a30ad41204cbb83922e2e43a85830f931f2442e4ad9829a025c0128ad8970f01740f3808895b33eb443a4aaf806a08f254ec02d029a002c7c24a458f9a218424249f380be02224bcc3b1039e0e244b4491180c2134404648bd806e137404648958d3a) (ReplayFast.packedGroup 6 0x2d0c87d81490e360a6c0af87d71dd226fc4338918938b1c742ab49198bd2178c2ee85e71fb22eac02689191ea23d545b78f39176d26fe13f8b8e92333bfc5d34867853217a410285e30bba081c756851b0cef3dfc298415f971e0b3c87d81490e36057c026804b00922f045bc8f5104fe2f920afcb8f0536007416790f921f6052438d807b04d209fc0af8bc1175e2f947a886f716f207145b0415f971e0c5c189830104fe0a6c16790f921f6052438d8b43040a081c2ab88671dd2120433b868302be3ab45da8ac11755057e5c7829b053243ec16781490e362d0c2f485dd0a363dfc5fd815f176a2fb437b8b6682bf00741ff83f304020fe40e2815f135626fc4e7873108a60bd43f5cf511701057e054815f0fd51c6e102820704062cc45888c0b180a007487c84a7009a2ce448c829b17663ab45fc8019007e2d9423087d900f609a413f81c3038a2f1c38d8bea92332cc45888c0b180a43e459c804d094e00742f4820504021774103827517663ab428d84eb17f227145198019007e08dc5b28a7702c6246259cc205040e14045fc8ead21b12b1602481c5123301ec3ec84619d0e11820a4d0fb02922e6a22ec7690f6905260a48b4308ba225633186b91dea0ff42f38e850f0a1da43ae445d840e08140a48019003611e41678b8f0bd20ffc2f183f90bba179c22e851b158a3e5c6f18e850f423d5417c85a31d5e225459c90f9123230245bd8c0d0b0a07341eb88c89233178c2f385a312322fdc5fe8bf516ed24662f185e70b4624645978c130a022fc248cc49912322cdc60d8b850a021c7402481cd0aae3cdc03d49199232140458e8bf58b0a248a48cc9190b0a2e045f8c71d0d62246a59cc5e30bce168c2f485dd0a362bdc5868b0915fa43545878b170a02161448c4ac58292117456282cf0bc617a429b8b390bba146c5c783f307f2114c5f88b0d16122c1c58c850108862ada5f8c5e30bd214dc34e90f917e23ae412e80fd17fe12cc5f38bf5181d2ffe5f18bff17eb110c4854bf197e22fdc2598c0897e312dc25e8bf49673433c57b4ac59eae1ac45c782cf21923d5c26685e90bba117428d83f30bc60fe4229862b158a09fc5f38bed17c62fc45f485010e3a18645734ac58bba178c3158b2d16662c9c5978b390e3a110c30c8ac4a1933d5c2f482cf0bba117428d8149171e2bdc5868b131612048438e85010d62246c44a81429eaf17a416785dd08ba146c5c783f307f23d5c57b8b0d16122c1c2808b1908a6110c5554f57971e09fc5c84ed58f160eba22ec207040a05241678b8f0bd20ffc1f985e31d5a131416088b50a6e117487c8ed51eae44542f185e71f2e1e5c2d14f57898a1e8434e8eb904ba03f448a4ed5971e0b3c0a483f307fe081c1028ead0582117410382051d5a3b5413a8d5c9dab12f476a4eb987f20ff475c8f31075d3b5610382051d5a09d488a87a1176111762f185e90a6e081c102801908ba2bdc58690d302420a6c6f180fd11e905260a48b03059e2c3457b8a630d1e2d0c5c785e907fe08141fc85dd040e099c8608b071d5a146c584850115820bd458982d114bd2b0633183fd0bce1ae4326879d0f2e1d720a4c2cf171e17a410285dd040e43e413490c116462f0c756851b177e14040a4891694c743ec5c78b1104d22f1a50ac27f17d51c6e8688b7e859f43ec5cd8f57171e2d0c1ff83f30cc61cec16782c1142a2bdc5318ed516162c4c3418207040a3ab4584802907fe0fcc1fc86b30932137c31d8b0f15f2444c17a825b070e432458b83a90f2e1e2c57e8b1908a62c1c2c1871b08862b02864c6b3093216041588b150f3a3ecc5838f7915f5298e58983ff07f21a44347868d16060bd41688a630f424442531cb171616178c2f38b0f0b3e16045314a15942a3d5c2f485e321921a3c29d50c9942a3d5c5a1873b0cc6445c76ac4c90d652856103820507e60ffc16782c11d5a149c8868a1494cb00740118b28942b081c10283f307fe0b3c1608ead1eae2e3c5c98a1510b23a1c13f8b910f3a3d4c5d04a15973e149c5ca86831da90b3e5c78a1521ee3d5c5a18a650ab61cec33183ff07f20b3c17a88e58d221aca167cf571686299439d8b8f220e432416788e5062e23e288bc5e90bc614ea883ca65219204fa47bc8f7220a23ac1838908a20b0c0c18788f291ef239447b88f8859f3adc1674a6587e6177453287b491ef0c6c47b4a65942a3d5c5c783ff07f22994882911305ea441c3ce911584ea09fc5d55113840e080c2b2810ca20b299426485e31eae17a429d4a6596861cec33186ef0c8e1aca50acf5716862e3c589873b07fe0fe4882910716060bd41688a15062e2992888cb0707e60fe458c84530e36110c52c510f87e60ff47f790c5007e0dfa883c3f307fa1a447f790c504b61dc401f83d106fd441658083f30bba09cc58390e38f3a1ed27abcb430e664414883866321c63d5a886d0dd2217442c25584a117ed442e5f984b718054426010801d1641438e34590e2a20f43ec5cd4245807e0912882d0fb220a2e6a7b6c0971ed944163458b430d720fcc1ff82c10cde440e2ee881f0f6944063c787b4a1ff126488084a121fe3012880c49917f243fe34586b2a1fb02cc47250fb971e0a0c57f50f98246047459650f7823a2c7a87ac5e90bc614c231dc097022618ea879c0531ed9120e0268482a1e3)) (q (ReplayFast.packedGroup 6 0x179c04880890932138427184cb008a016c02f85a121da299454f866f14ee090415f8ac516ca30144c18c10958b19fc1358b45164a2f5c5e98ad916b52a7e2f385e30312168454f8ac513062ec41328c10958b30141328bae953f2d941328b5694ef0adc8304a658bce178c0c485a1178a2f045ac89838b0607244c14a638cd2337a06cc3ff07e6080410380d901ba00ec1614a578bd2178c7b08f490a75294e09c8f7c94670814103806d003126fe6f0853685cb17a42f1820704060434172853090d30b7c0328de10bd2178c52946338bd2178c4348633137e1cfc51982df14a723b42984a338c6626fc39e89cf17362e3457f805b090609945c449cf973609c45c649bf8c6621a44df49c59cae111a4dfc14900ce17a42f185310292019402d8aff0e761f8a48ccbd9095a2f4a319c8690c661cfc39d8563123215ac0a4800d138a2bfc4df8b9a938b052c030809103e2057a4dfc4b909820a0c5e890e517ad24661ff83f905f22e3c59f8b1f173e2e6c135863b171a23b45ca48f1897213045fb48ed80da378a45cc82b108518ce319886990d21cc43998735029217a42f188b915fe3b743f148b98bd2178c76f4895971e2e6c1358b8c90d31cd4398814900ca016c531486787f20ff41f0879907691f8e3f18bbb05062f1a3f1c26904e22f623dfca5d15660c245dd8249153d18ce2f485e30a6d182613f8bbc8aaf1a2c560452f8d721a5c1fc83fd0cc62b0477a8785075d11ce33186b2859f05245c78b1f0226047459f805b15fd057e167815f093e12d460142cf97e62fe42548bf682bf057c602414b8cda00dc26b8472829305248628035029618245c7415f893a30420a5cb9b029605245a185e907fe178c1fc86630e76138c359868b0d221a3c17a8bc90a75052e5a182cf0296155c0af852f1815057e0a482cf0aae052c34b8b8f1686096c0af866f006a090c14083d117cd057e2ab815f171d155e5c78557029208141038019006a182613b8b888aaf2d0c16785e90bba052433b851b029614bc5c78b1f07fe08141f9820717f2140400c803505822ecc14d8a368a5f0bc42f485e3112a14ca0a5c52f02922e3c10282070296302c00c803502bf09dc6ae414b82920814103815f171e0524167852f029617a42ee86770a360ffc1f983f9058243d46f182f90c12155c07e88ec8aaf2fe413b8bac8297120c0a58556890700d4862414b8cee120c0a584b116620a6c5d9414b8cee120c10282070032006c3048121053614045d98fbf0295182685d8b208a5f17a40a482cf07fe178c1fc869104b2096c17c852f0a61155e596829b1ab9120e2418b288a5f0fe41fe8fd309a23e1c1eb81a91da9001e280800685a32e241398b90859f05245c783ff07e60fe42ee8b97059e0b04168852f05ea43d485f8fd309a2182422b85570626286a2abc5e90bba294452b86770a7e146c529452f8c66155c29742d18c662e3c2ab852f171a0b445cf452f8a5e2e5238dc6b90e621a2c3844633829218cc33bc205040e00dc00c4633971e0ffc1f982cf05822d0c2f485e30bba146c85f8f7f0a6d155e23c82cf171e43d485f8b4307e60ffc16782c10292198c86f8f7f0e623b9426e86b289070a6c5d642cf840e08140a4815f806a00620a4c2cf02be2c340a48b8f0bd2178c298853304d20bc45e1415f96862e3c87d82cf02921c6c33185e907fe08141f985e3040e057c27e848321f2165c29885330e623dfc1608ead21fe0bc42ab850104d22efa2abcb2b16461a242ab4597840a081c8848ead14c9155e026848104d209d413f886116462c8459387df0dee3d4403d8b1b038a2c72241c15f09fa2e3c87d82cf02921c6c5a185e907fe08141f985e3040e2bdc2808b091d5a0b0433b415f96862e3c87d82cf02921c6c2f482050bba081c0af8af7161604842418b011d5a146c58490f51efe0a64003872b1631001e24d80290aae1f0443480070fc602da241cb8f02be2bdc0908149161643ec167871b07fe0fcc2f185e704620a6c160827321822c1c34882591ea23d5457e85a9162e161c47880fd0285057e5c790fb059e052438d815f21ba30020afcb8f059e43e487d81490e360814103815f16560134134827504fe2c8c5908b271d5a22e45328b290e161efa0afcb8f04ea057c00e8b8f059e43e487d81490e3617a41ff820507e6178c2ee85e7040e120c1608fd9009a09fc860911512323d447aa886116de16a45db87df0b0e01ec51c90cd003242f47724483971e0b3c87c90fb02921c6c2418207040a3ab45f9801d04d209fc5e08be51ea21bdc5bc8ac516c1120e1678b8f21f20524241885b106e09a42ab872b0bd2178c298853305e22f32241c2cf02be2e3c87c90fb02921c6c5a1827f009a081c1028ead003a18cc24185971dfe12047f48bbe8b2f1bdc0268207040a3ab47a888b90e161cc43e08bfb16be2ddc0e28dd689071bdc0268207040a3ab442a87df00f609a42418f511eaa219c5bb8f3917f9120e0e1820504062d640e281d316e22f142cb81b9179615f4342848290cf01347aa886691733afc3d084e890cf1efc240872b0d0a3072319c04d040e0814756801d17c609a45de88670fb221a403d8633109e1f9486d8b4705e227145f646338386081c1028ead17c6080c2318633090643c42be8b5d037207145ba48679d0e22e20afcb8f059e) (ReplayFast.packedGroup 6 0x6445b583a7166d064602382030b2e2d945b48b5f163623c433d8f530562025c42a8a0703221f322cbc3a716622cd459488f11ea61d3c3e543a7839a011c0888097153a2fe44788f831d7601ea005c01b21a62c3c57d8af715fa2be47c2814d012e013c0054195832a2b12168c86900ca18ca0cac0030e32165c0ca800d00ca2c7c168810f0222057c59842d1899a120c00187190cee2b9c2cb8c11032a01b4602858309562ecc01081cd00923dea0cac4cd0906000c38c867715ce165c5d980211822073402485e30bce3d5460c85a305a206543eb807b093212ac45a8c04832b16140e680491dd21fa43ff83a7180a23b474282cd05be0e1c58f8f9503290b4600187190b2e080408782d1163e044408c8b3118160ae428880dc8cef08142f185e7040601a41d4839b1f2e167c0e04633826a0b422cbc27d1711120e00185970c66120c4334633960e18cc5884597800619dc2668a77056e00fc01d800d0036010c6f085970e7e3a3c57f80030cee261454f8047109a30445f58b3117f212dc0eb8097022201ec6b387d7180a1fa47d488ec909b011c478828516ba2c9c5f18be903a62124088877a8b2f19dc0068de11099133600183f307fa165c44a84cd0cde29dc15b803f047e0dfc3cd867710d226fa33bc67716222c0c1378b06937f17a42cb84cd14ee00342f189be953f2fb41428c16930b2d341428b46899b22542cb80030bd2178c4c18869130a2c1c31984cd162126162cb8003112a260c43485e90bc626142668866930b165c0018895130621a42f485e30906133617284cd0a65260e4c18b011606098458348958b2e000c44a87a1130922561f985dd0cde22524c2c5e90bc61c6443489bf0bc617a476e871882bf0804103815e912b0adc85987b4909b178c2f488690a6d1e6602090ec8e33213438c8b108b2f1e642b28a9f158a1e6409d88950cde0adc2cb87a10f36443a2cbc23f06aa081c1028ead0b2e2e4c5cd8271050a12e45c68b911eaa42cc5d18ba10e9e3cf43e5c7cb1f1d22565628895130a2b1254fcac5001a29dc54f49858f42261258fcb4d04fa2d02573cb7f04fa2dba562c00315fd1e660018aff0e7e2a7c3378a77056e00fc11f834507b60fcc1fe837f0f362e441428b9a8cef19dc3cc4a9f912a1e8426f898585ca260e4c1827904da2e9a4c1cbbd04c62eaa44acb8904fa2e6a433cbeb04fa2eaa241c285090521364268bc704c62eca426c27104fa2e9a3cccbeb04e22ef238ccb0304ca2c0233bc28504da2f1a319c27b050a2c02241cb1104f22eca172c73d0d2211ca168c20704060b7c086418583c202220afc2b901ad011633782bf0481000e16882e50006017410282030e7a057c1d486911de619dc5d1825b08e62e7c5c98681070e126427284d1008a2e645ca81b91e2a16040e1884d16a9000e17282d10906000c0c2815f82be2e320c2c383006608141f9820107f20ff402f869104b60ebc3c7837d0309120e00183f907fa0b945b6815f171a017c348825b075e0b4439e84730f2a13440fa879885a3057c5c6805f00062e3c24182d082bf000c5c8826704c2057a172c00317222e6c13d828102bf2e241c18b8e8007178c2f38003038607c40f382e50c663d5433b85a30e32219c45a815f16da2e545cc8ba300ae42da433c205040e021400c47198d220f5c12d4633876618ca172c05b00be01841728633912a2b141c18b8885cb178c2f48632800717a42f1800305ca219c02d805f00c201745b88b7304d61c62433c2e5029200c4862471996fe18ce2ab853a87670fcc2ee90e285cb0e0c001820504062db402e81b9036e0e7c1cd8b8905ca2b121c1c03514ed0b962f185e7008a020c3d0859e808b178c2f384d109ca167a001c045001a00c40a480030d7200cc01b83830c6617a42ee851b163e2e4c5cb82e50a022e7c1f985dd0f6a2e9438c8ae70c321e7c5cc4003808a00c400186330bd200dc2ee8031006600340a483830a362c821c1c13d01221384265879885cb178c2ee863081071cf43318ed2800701140068031029200cc01a85e30bba020c048800305ca0cd47ff8f1b04b202445c483b309ca2b12172c091093200340188149006600d43198343059a2c7c1c183b3099e13942708b9517360b945cb80570cfa2cfc08a8f6c87672d543cc8b99099607245cb88c7130e15444c2438396aa2e241f983fd164619ac1c18ba106be17144ad81c91731000e0418045006600c401a800d000618cc1d940038122081c1018fff021a219c26584d11bc6123400148678406081c08681490122219c27083a290cf02442f185e910ce299454f84e321c1219e10185e3040e04342f48ef30a750ece0488045001a00c40a483b306851e662f185e7031216845ca898317310ece0228033006a00340c483f907fa1aac1d9879907c2093c1da479987e60ff43b8838287671a647aa87991655020e022800d0062052409e808302620ccc194833707662cb40c483f907fa1e4c3b8886707c12cb61f985dd0f69219e1da869d07450ece0228033006a00340c483f307f20ff412c8473164619ac1c183e110ce0ed43c583b316572a7c5324b2387e6440a001cac500052c861f985dd0dde19ac3da4ac5971a09945cd4045808a43142f485e31dc101160228139027a052402f83f30bba438c44a498393062d52022c1890bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x19447de42cf8cce169a15cc02f0cc21192158c69111fa15c435941eb80ba053c0f081bc83c70814103801a832301ac2ce8190838301ac0c8c59503d5057e2ad8f20803b074c4bb401b80760062005c65508c5000e5ce800b00062b143f1801d008a05240368003158a007402281490fc6019400d401d803a2f6413e8ba8803b0a0c86c401b958a17a42f1853b0d72000c1fe85e70fc61a5c00d8ebd02be0a0c13a8c05169a2dfc5d9804d022e19bc02281491662003400e80971dea090c1b9837516ca1d740a6839d059a1f120afc003003624645b98bd317b243a413e867d17521204337804510c205241678b250fbe003400e807b21ce07145ad401b80360a141418bce803728545ec400387e617748808191003601140a4800d0cc6090c0018aff02be2f7c13f826917de2f2c2ab869107a2078a0c8c0030036011457f814900d206442ab814900d617a42f180630a75057e001801b008a2bfc0a481c116e62c7413f826916ea2dc42ab869100da01945c0815f16f22cf45be84ab0c7507060e083fd07f21a441da801b0cc601140a4800d0486000c57f869103221a2c1ff83f905ea1a3c3d086ab07b640c488587be8383006c0228149001a33ac331824300062bfc2f183fd0bce057c2d181c10dee155c1ba875d0c9a1b5c23983d107ba078c158806714ca09a41c68bd30b0e2a9a158c149091601ba0f1c3ff07f2019417c82568383198c00d804502920034121800315fe0ffc1fc83fd0bce0ebc0c8806504ae0be435c864d0ed61d720c8c1910c122eea0c8c26904da2f3a0bec48b09d1057e00d804502920034675866304861e8433183f307fa179c3cd875d06fe193436b84730b9243c2022c03b0089006e001801b0d2205f45828b0104e62c1c7a8800304e62c1c58c8afd0bc617742f387a10f3a1e5c2d18b0f162a2c5c2c281910e76057c586419180062c3c2c28b190bc61774239819103822c320c8c499099213545858b0900ae3ce40178f6e82fb000c00d86910bd2178c2ee85e702fa2ea488a8f5116de01243d087970b462ec45db81cd0b0a0644239849903c6132485b8fd883c72ec45dc85e30bba35740e0c62b0e561864579419197622ee42f185dd0e761ac46ae862b097a186456b417d84f209d45e781c102fa0ffc1fc839d204e3d520bec1c117b63d445b986910cc60ff42f38bdf02fa1e743408bd317ba1d742c3874f0cbe06420e0c691158106463bc86b50c9905f65f083f90bc62f7c7a88b730d220ffc2ee85e708f223b43d08ac105f22f5c2d1881917aa16140afc6190c562baa00dd0c11776431c5d4400b973a000c005801b02be0ecc4c1415f87e617743da8663056e1dc411f401b8bd2178c16882e50572006c0e0815e80370ae40c8801b0eee1e5c3c7817d14ee0adc006910e82bf064415c8c0700061334172815f182617a416885dd0bc6179c5a784990036078c8848bb5056209e40e687eb17d90ae63488de105c201a429782568563011c5998c1b022235947a541e38cc61a44172849905a217a42f185dd0bce29dc15b800d047e3d2412d83d1169e304c6038c1b17da011c0eb90b68323178c37882e505a217a40c881c1899214da0c8c2d10321057e10082070572057c09d84e9007a145c06f41918bd2178c378853a82bf080415c815f01ba00f428884e882fb2ed460d82790f2e2fb200dc66300060ff42f3801b05a20b943488af9093205f43cb8f510f3a2c5c57e875d009e06441c38e8504ae2c2c2ab82cd0d0a3ce43268b1310b61ad445086f88323000c0be8797162e006c3ce8b150e9e178c7a88afd099a179c2d182e509320b440c8806d0f022c2a0bec01b05ca000c16884cd0bce05f457e806907523ca40c8cf4914ae17a42f18eb10a6d05f600d869105a217a42f1817d1d0a095c170853a82fb06241f983f90bba0ff488083ae8037000c2668b0f07f20ff4581801b15fa05f457d81c903222c1c1d581f70712259a0c8cafd15f62c3c0e48b030bc60fe41fe85e70f2e168c1da8b17071a16140f9896882fb000c00d8afd1606133458785e307f20ff42f3817d13061e5c2d183b5162e0e342c28aa68037000c58181910036260c0bec03f14ed006e00184cd040a080c3cb86f703c62c5c580868703820e1c0be8b0921da006c017800d037215f43ce82b1162905f6102820100820f440be41c18bc6179c1018e9b037601ac2cf419180060fcc2ee8191032a438c4c14195808629da0c8c00315f613345878b09003606443ce898314ee00343c78b07160608141fc83fd04060eb458b81c107161a1c2be8f788323006c0018afb005a2c5432e8f3d10a222a40c88797162e1d3c3b0419180060fcc1fe898306fe020e15b8fee8037000c2668b0f093212740418b0a80172e742668003040a080c2418195046219bc53b82b7007e42cc006801b047e0d5400589cf21a62c445878afb162a195425a846510a21ff475088a91f0a3e3c57e874f162e0e7c0db81c103863a92005cb9d032a19bc15b823f06aa120c85984cd14ee010c01f801b001a00ec11880030bc6179c33b82d11eaa168c005859703222d345a58b3b16a22d2447883a71ea5165e5bf8b7716a62df45c28b830caa3f2c3a78f728323011c0c88c1117ee2cbc5b18c1511e204440e2877b1ea506460c8858518322ff45b586551f960e9e7448f848323) (ReplayFast.packedGroup 6 0x1b8c5cb4bd58dd21dbc3d8481f8bf6116c3da86d90dd2207a36fd04f16561b7a1abc35705410bae5ea880881430bac0504c13869e1002608c66904851fc641187f0981f1e2c0d4887711da2e4a5cbc703172d3036213844682b305641a94aeb885e2baa605c7f503f90d86404883106c130261978f00980f20c44094c05802200540444c03858e0b0c01d8d5497572eac6c44c018bf62d325ffc435065e3a323b3c41d20b51d8e3b386370ec52ff621a89be97f7101c1514bf98a76121c2ba4bf7880e0a9a5fac00d02fd2fce1bf803f06f92fc6009800d01b52fbe58d87b297db00c447e46a98ac61aa424484ea97d717242784be981c62ebe5d782fc97cf109c2224be5890e2d6e3078b5a97c7419c17b4be1852641925efd02b071d2f7638287070c992ea60d781ab00312e0e5c1806905e52e0e5d482f88d83315c6248265188d0ece2fd86e30765028605086c096ff2dfc5c18111023233625edc5790bd51b4630986d097b3101c2244b7d8c1e2df25ebc81317ab200c0ed4bd38a6e14d427c901e96c310ec5b04bd180d606f257bc34915ed2f3e0ed8bcd82ba420a58dc37d0cde2c6a34cc5db0bae1a642984bcb8bf61b8c3dc4bc996560a9a5e3c063036d2f1614582a09787172435887ac978302b465a4bbf89fe21aa5dec4371cb12eee248853097732cac1504b458ac62d125dbcc6f18c609ec63a4bb5901620ac1524b6f96de31346b782711b112ece43187f30a0e049427990909763201c22345898c0e16225d7ce850a752eb60cf8cec975709946b74ba98e0e096c17941a5834a3c5a1b6c3fb06da0b0a5d3c7711cd92e3620c836917192d8e20c823716c52e8621b8454973f10643ba86eb0f650836056820c9737178405f80a4973309fc14182691bf52e5e2af87488ed715dc3c1876b0eb92e5681f8f5a9727170c2d24b8f893e32525c6c2af08012e263e780631cb105ee20c817b019e0852115c2030456089a5c2c03101112e0e6168ca9023e33ca5c0c5d70bb614ea5bfcc2d184a045463d4b7d89ea14ea5bdc48716f3183c2984b7780b60224007810c96eb063c69b4b739e5e01740444b7196e209e41368d5296e331241308c4696df2dbc137826d18ad2dbe6ba828518912dae2e18b5896d309ec6a94b6780d237825b2c05f04b52d2e195828d16952b1621e8e628dc31b845624b4b887a2d2a5b1c0cf05812d863c581b3075d2d7e0348faa96bb17f47d74b5b9f1a16825accfa71d26095403485a496af109c1e0844696a735e45818c6096a30d2c1be4b4f8ee242225a6c41d20812d2e3818e98969310745a146d182023962366c6e50b2d18d636886350d992d1e30787cc968b1ac4277477f852a1dfa45cc7191172421a5a1c6e308b52d0620483ac82db121c29a4169834e123c2d2400582da00140b44b3f8fea0c6459ec83f08911dce14884008473106411c877306f92cee0cf8fc89673016c0464b1381aa2c4a40ace6910292cde3e9882c820f0cec3a44101820e040259ac43104452cce102834b1cc503fe08280fe966308dc0bc8380965f33c48348df095f703942188afa965b421c595c82b10152ca6786800d1e152c9e0348258964b05cc0bd80189647201c22441a183420e9a590ce5708912c7e72b8222953b16fc54e40ff81fe006258ec17100311d761a6875c96370df41bf803f04812c661a58018962717f410e42f585ea2c4c17c4b179b4a35741328d7080a301442004b15807633aa589c06504b52c4610d821900723c2a587c80708952c361a68400961727147654b0988320da46ee4b07807a11da288c5fd1b56144410d4b058bfa086c2888d7a9607017c12a4b018682360257ec36908012bee303822295f3107c06a82c695ef10ec2004af380763342575c1930c0e0882573c3cb08951e2616282c9051a0d0a3c2c7850f12193237dc6fb0dfe193256bc60f0a6d2b1620c832b04722b0614682c2953f02bc8554a9d890e169237ec6fd0e021932532c4311d991f0624d87c0875300ac1d442b189c60ac200ec4b70039295e34e8e70942b014c7c04a07801e3c7237cc6710df1182621b860885a319e416849cf861a44124dfc41720e5261630390b88bab044c2ea49838842408a4b4c40d200924663338eda91e3015c6744027804e335245ac02d08c9225620786de8e57182c3954597883a165a297c5f50a5d0e7e030839e90d700bc771486980d643aa429c68f10a5219e25b8f52909b00b479e481980ba3c523ffc41f1fe50aee01d82ba898701ac2614713886e397a169c7130d060b4c35b86f28daf080443543a78c261b5a1b7c36f074d0e36338838c8fd7010c66b47e389ba377a3e6c06d11691f2e21b90a08f7f17bc2a286208dbf17cc36f47818be63e8436f477b8be6111c40386de8ef3086c1bc80da8e5713d42ae85368e33101c18c84448df311bc2fe9094875b17cc1d646d7887a042c11746b58c0617c430f468783663fb22c4c58904411a061df844a8cf7088c7f281268cef181c0c682208c6703ec0a0462b8b5e1732304c33308ad17a630985e381f639622cbc7710f65155e20b843720e5152617a82f901364062297c4f50aba1472266c5490249122e0209030890717f410d43b58dda116a1d9c55f1f5d0eb6056821087530d7c0b543a782a21d521cfc4cb14a50af633782bd04810e36020847685a3)) (q (ReplayFast.packedGroup 6 0x1ed258ac05f18fd2b7e31485908efb105410a44818b021a143be4001893613fc32d84810002118a388c7110d6e0a7c365490991e60c4c4844ad18d8209f41388d52950f104c19a8456947f10ac3028ec8943f10742fb90408cbf183421b87ce846b1984723402b8056197c11a487380ba00cc43949b5856a1faa44dc1cd0b0616d23cbc2b516291d862718cde8d9f1a2477e46ad8a0a00a486b820e8c9f355c6b78263189918f631e9027203e198c33487970f1e19cc2cb8ddf17aa1ec42fb864f0d5a0c8436789b514fe2a1c05985410d921eec66e8e451c9e3842367c3c50466374c6ea86c90f762b7a356ca3f143e1eec1e28d8c8c9f28b418b8a73156a27041198bb48c7b407c3578aad0f1e1e5c32786af0cd21ab43318667204e40ac31e87b10bee2b4231ec3c5064218543dd8e271c3238946ea8e0b005e08cc232884f10a2226c45487610c7a1b3c27e85450a0a387c66d813b0ae940ae2cb8a7896472c8c31250278d5a2bc280fc6630f1e407a565c26118e1246e56589130a7e246a565c54d0a8e2b2a73ec6191ab9391e73e8466921b152c2a8890c9c3f3574723835b1c3d2fd600a8bf4a0473a0c30e501f882e1eca80cc18b085e0aa2802c9691de219da7fcc31b17b13d5e3b88f569fe71cb43e888829fdf17c446c4fed882e2d0a7f4c2331ab93f6636c84f68be7019475b420d8be60832503c201140d377e2108dde97db04dc5f64ba1882a2e82304c4130c1137fe20690b097c3040c5f0477f8e0a1dfa1ffc3ff00061b141f982c695b3014c56c489380c6224a3c0c40f0f0131be13b825f1bfd319e6338c6e9f9316547b94fc38852109c5274fbf86fa3cfc1bd4fbd881e08427d4c1a91ee1146627a85189f2b17242e18496944b2254512434b82e20d2a7c1cc7b04c637ca7c0c6050c06283276ac0e51da93df630288e29ef310ac33b4eeb88563baa7bbc7cd0a692cd60728b34984f2dfc08b81130236309a2d0c60f0b41307e0918121183d3afe2ef8ebe9ee701ac24b40d78026003406b4e0798d21882583c605100a1fd472a887f0446046c31045178a2e2c1a643cc871c1e31f41428e06972b19341488b949edf10247644f6d8c82125a7adc40f03f93d5e20e87b89eab0c145184f53861a0c6450d4f4b87ea0fb41be4f398b9a3b1422540db802e004406d4f3782a605fa78ec25f04ea31c278dc5ff0f713c062e484ee9afb104478042f587f60d2417a4d6d989635f41388d6c9e2f122434f4af784062bda3bdc40f0ef531b615f908c9777183c5dd4b99973231b278ac40904213bd62f78ab49da717bc52f4915923a14fc48a4e2188362c9458c8ed2869715e41a54ca19d5611bc3e186710701321e643827f05023282643cc8705063882772c5ff16213b8e4e18ab7015a242a770c96f0b5e2ae276fc8f511f60c0c4854edd8be217bc4e54e098862293a1b6c41906d931d620783130f0131be6e68df504c631f25cccb9918ea09ac1408c6e98eb2e6463a8267191114662fd851898e71b74371847698cf3824639825f18cd382613a82691b8937ee05689909bef18143ea821e9be3031c00c4d318cde3f721a5c34b1a612eae5d58d56821b003c006810c963b00e458e4de58fea22526e8c66d08dd2c1e3368b069b8f03640a44dc180c231fe01a808c98d3203c11042a98c0a0aa41104995815e02ac4ca4afd86e22bf2632ca251206426c4dd4bb798d231fc632826504fa2eda63fcc69050a09bc5db4c6598ca09c46e04c6998d231fc1308279176d31fe6fd8263191131a66e88dc704da31a263ccc7918fe099413e8c7298ff319c1388dc498f3379465082631c0131b663c8df11bee0a146364c799c1231fc1378c789c1309c41368e0893d3125c324857a91bb068c2e085a091b7236c18f89e891b7236c18488dc93d30c2c4f444838196120a76dc6050856188440782229dab10c48654391885a0e42769c21d00323b362ec815a87cf181421583e69d7f179429d4ebd81f6428a75dc0fb2149201e44a880717b12ed605986c9176a225275cc43b0bd11b7e05986c90dbd0b5e18082d69d6319ac3774ea5858e00fc81242d785160b5a74cc5dd20f6000a6e7c233062e373a747c4910b51178e30984370bc53a267928ff104292f1e6f18bc69ce3033c0ba82149cd31c7c64e4e5f9aaa090c33787b29bc7005c00a810c9bbf1bac3b787b29bbb1d641a94d37a10605bc69b90a49acb17f40ba8d649627107c589428784660c8c03983c9050d27564c18cd8905b039433d4823882640223f8c16313a91f4e1198d6a8e4f41d422a47259ff2415c3d942878e4a0a94414882d10461f4c143872721551c9638f8725050e1fc48554dd7882e305e2198c169acb034410b4d3786f203fa679c49300dd33c63c185770b3d2eb60808bad003133a62a181288f8f0a2c20587c699b310542dc4af98dce2be266bc4e11eed2fe63078bf915ad0d961de836499ab420c1bc818299a316fc2ba4ca98c2617f436b84f51cce1b421dac421076932561e38b0f12d11176210845c98c7108420045298a523eba616cef112d10d86206816306c225a23adc75b0af20d4a612c6e518061eca1b1c34706c530762eb8fc290830d1c1dc8840899b0c442664c1b8e9a14a43a24bb1878e2ec44b44c198b861e2c3d54c1787aa114a60ac6e30f612f562fd8bd4972f) (ReplayFast.packedGroup 6 0x3c6a0dec011001a06f289ac205206a0ffa609c329182544ce6ff8e830d6944c65d483a6982710e414682f3049a10848989035040a304a898c42108720a341ff81e39d66078a897c4091d8d44b61ee9040a257102441e883f1caa1fd431181c903f903462fe80d08b9f10142e74ac584062b12233c02d08cd1b2e32886ca971f12c45c74a658c0a299243bc3d710ed06160198184a1ff13947c54dd3894a374a015c35f0055306633490fe88c300b42304bd38c1e2f4a5cac6fb17290bd61fa82f4908310144204b1387ae30623c4c4f50ac22b5a06ac4231cda1bb406a8b131f661e22288c4230a2219ca875c42b21d52be61468af89d8b3b1430f50d7883e435a894c53d16f5449e7358d76963f102421586051236112408a8b1ea24b02ac65ec23319792b062108ac0a0b73fb420b85ff20b61de240ac0ad10292c8e2048b22a24717bc2028e649643101c5905121881a0eb2883c487220d447e17e83408e671ccc39f82f6902b2b440728814a12b079c0f885a2981f0f5c6074dc58c0a3b2a655c303088930be1818780984f17fc10b4ad18c0a2cd22d9c5b31b891c4e2fa87128d832b443608d7504c635825ebc607031a2f5a43bc1a910ed2ec62068bb095830cac5604c1fa12a35c2361c5db0d852dfe5bf8c27183e30bc08e8caaa23b02bc05689a8a1df018c0358fb099ef43bc6218d3f03a233da877d0ef186e072c68850ef838e071464242f985f243bc179511b81fe0be288cc60f090e057a4e2c9c504413f662148303100d2c86215830d16422cd214ac2951fb1445e2b08faea22b17bc2a38a3ea22706342d782a8a22303ec6764fe7887a03e411347138c161574318465f882a17e47f3865f04311ad62d786b48cbf197c04d8712a21f02ac5e4909c967f10240558b3f1f7932a621b8ca8a1cb121c2d041e3851a439419482f31cde078c1604103851a02fc0819064a21b39543114eb18bfe19cc844845d1d612f5e2158bd70441442e1cd8b028eb31a343ac864ca213021403f8018a20f3e347944b938f1606a45c94e5b8cfa195424f86a488cb00a4232429d853a02da04dc09b0072396a882ce5907da086a5f7c41d0ee22fba587c319161e423a22ec42108ba377c3db86938db619320c3c6930f6e1ae40c351038d721a54326451b9b52338c08c8c5e81a311ac068851a98d31814634861c99bb198c66e42e18d2e0b841ca8256a20300f428b84770ce21ee259cc33105ed04ce0998b389d3700fc673422580d208941d28e9aa1ff00d4121416783ca059a87dc03708e143e638a80e6a1ef0ee46064f8b80be3e2a733c1371e8d2cf60a98e6707da0862583c42b081217c410887f5160e2cf22e7c3c70b9d122e28e848b1db1399619285511d9137c62488faa942b025c50a42a584660a9205ec0bd1be1348e0618e6499f7348c62681c519f52aee7708aba83c719bc877414983c60522796c0111e5935b639d87b2989335b46248c5704d235d2624c28304d6312287ac3c50626112a878c3cf1a6943b618f844aa11b1dc484650eb86322f627fdc28d1ff543a607c90a49e7315441928f38a1cf15442e64801900221fa872c28d06520be2870c405078e111a7fdc43d1ff5437e3088e46a1bb04c429a50d98646049e0398126879b10cc1e642d59aee36ec16a8ce2a1af03241604f838ae63e0a86ac18b1c0d434e3fb861ca1a30cb46eb43cd879a3a9a867c26304fa3812866c6b10f551c9e3938092a19303f417b5077937e0f7c83b4f838d621d2a356c65b0d59323625284bf19193c766ae8f1d1f05431e07c8686a1832d3c66a4b7196e237fa666c31504663332723c0f91c8d42fe28084ff198942f62158ff89fe73fcc2e650bb9042218236fc40f0dbd424640a82229caf17c484845cf9ef2395c86145898b9e162248dc5f1081228fa486c91b0a8a2432647c4ad191d42e62d7880f1ef13b167628446a16f379443f50b39caa2baa446c5f1111942c63a08bb6a12b098c6ae50918c3a3a0c6ff480f901e1872802c43120090d861e18233068e0d820edc16303b520b6218882ca0ff1b94339507b8dc619ca833c5ff084619cc5a19066a0eb108437287b2a01f10848075073816632b2833c6e50ef1418641f8718a0b71b948354ac18dca2b0282bc4370ecd413e2fe907ea0831dc4815c41d06fd409e2508c5691bb184446e501f8d621d325b8ce830b99193e5b8864e9c0309dc12f8e009f8f10dc7e34f5987b235f277ec33920393a2e2fc862e9c9f175c10c4235805e08d2703c605085e381a723c43d1cb134ce30585ea971f12e45c74b85865634ca1ccc41108ad039e07384b112650e561cc8394827304e45c24e458d721af417c4e278c82191c3774cdb80be3e222c2c84d06ba3a2a2c1c65b19b516062c08d270b0a367a2c0c5830b0234b2712ceab019a1faa5dfc49b1eb22efa70fc4dd0cce21e25dac5f7176938660218a33216938460f8808e88bf117c74388910afd061602e81849c17132c09e8dc08f83014c08a87c0914f0e6c4534dd380a63e6a66dc02919b50006448888f1d0e3ba40004d6f839e2e2a6a9cf591099301660281828deb00fc37a4cdf827a024239bc68b0e6d337639d86b28d971adc38686ca9043208412545939d0a164c3e6412d825a3c2a66dc50508c531fe3c3859e8cb307542da445f8cb213fc22f4bb5882e))) (q (q (ReplayFast.packedGroup 6 0x7c46b1429d823236d47358675001204646da82711dde317a004c1191b6a2e8c0048c5f053a367c26c8d69216a09c46bb44d9823236d400484d584fa317a262c67f0cf235dc6dd806d1bc10a760048c5f023236d414e82d1850a362a14ec1191b6a19f46848daf0012317c260811b1afe2e8c13e8d69008632ec1388d2d1aee01a46f540099b5e0a746b480091b3e04646da867d098a195c08d8d7f04f6362c26a885f112e1a941328d771de636ec38a82d11b52052c6dc44d5823236d433e8037023635fc43a8d2d1a422e1c26b813105a736a46e98ce280130a746b481191b6a046c6bf8037098e0b4c004827b1b150026030808d0262023c1328d771de62d1c3e680092129131601b811b1afe04646da8499095212ec6cf8da905a7018409e808c853b36bc08d8d7f023236d414e84a90976367c7058da8853b36bc14e84d51b3d0a7608d8d7f070636e433a8af319920a7401b8241053204646da82d31b521c8433e86510d4a224444c863485a704646da867d0cea046c6bf8af3199200dc68484d7027a04cc0468ce300ba2b64696429d89fa140c75584d71b51046e08c8db5098a35a408d84d91b3e19f414e857d05a636bc25485a709ae36a4394865308f90b4e1698ce30236016c2628d69008604643eb8db4853b04646da84c51ad2010c08d82d319c6016c14e87d789b61a5e1408b088ca7217c44b86171b7a116434b429d823236d408d85a709ae36a439484d91b3e36bc254867d05a6338c2628d6900861f5c22c8dbd0ca61a944478ee911e234b45c381e7114e0a723ebcdb50d2f0a046c545a7898a15667ba8d6889b3046c2628d6909ab19d42d3411b8236317a262c11904ee36d2169c1191b6a0b4c171c2771ad10b4e33a804301c60bfc08c8db51746046c62f82e300be38646728d9f0d2e014c6dd84c509323e6c31d885b1992228402282d31b7113167558b151c4a414a171c1191b6a0a761358d76823704641418db4823304646bf811b1b3e0b3c62f84c509b1046e08c8d7f05c6338c684811b1b523cec26a8cc9004a0a743f18eab18be136613a8d68853b3cec66480970226135433384fd0a1a36e414e87e1113e1cdc1698dba82370b8c6718053023235fc3338d09023613647768d09023235fc1718ce300a6046c26c8c5f094e09a46bb85590f421a0e13f8d8a8ab30b8c08c853d028e317c6bf8ce3023634245d18daf03a609d44628d6903e6010c6f644d988f22e8c24c84dd09b2317c6d7801f04d2074c6bb807b0fae3ba423f858100d23d447b38d8b04e635a208cc2e30cce156426c86830232317c1678fda8233342417185590d0636a4671801f023220dc6cf84a71fbe136433387a10d66362c39c914510a7359c6dd483797461a3c3d08d8b04da09e46bb8fc51ad11a0e3d08d8b0d06317c48c86910fb709b46bb46838cce3bba2acc2e319c6199c6848daf0ab2317c167803709ba21e46cf8dbb00a61a0c3a08f3b027a33240468025012e01746968581029a29123a0c2cf0cce13747ed45599b5e0b8c684801f03a63d34255cce30cce15643a08f3b09aa1cdc4298cc91b76367c2558dd88ab3338c02380711b52146c25e807b0fb620dc7a48d9f10a61c2c2ac91398c3236fa7a4c04700f61f5c7748eff1ace35dc7a48dba9e9b34246d781d3003e0b8c671804700e244e4696806b00d2367c6bb84ab2286146c7a651438cce3cec26a8737199237646dd51399a1236bc0e9801f05c601c40c481f31b5e01bc6b4853910af098c6bb453999c6011c038869100da24646cf85810a3612ac7bd406f80e236bc671879719920444262806f0b4a160434888c912320502171cd090a720034031805b00ce01946968c5f1b3e35dc0e2801f228635a41348d7f19d630448a58daf227212ac17188570d9d14e68a38d690a7236bc8a5c4d91ee92c267088d8a8a732e8c8a38d69098a367c7b38d77008634248a58c5f003e074c255914f1afe33ac608853905c71e5c664804b174609b403d8d8b021e047c58482e31b5113162628f74a29f451c6b4914b18be2e8c7b3914d84d235da8a5cba31ece35dc02184dd117a023c60c8d7f07ba45261338d8aa28f450c6bb91491ec235fc8a3827518be00dc04651479ec235fc26e9146a29303f42f9514784ea317a89ed13d1b15450e12f8d7f117a450a8a2c1d703a236bc7a78d08917b016c09888bca287098c62f51418f42362a89fc4b7227b1e846d749f38f3636f24dac28518bd1b2e7798dbb0cf2362c13d8d69070636e438686cb09b6133c2708d971b3e36a4000c0011cb51b2e13d8d69070636e424c8ef31b761adc26b89b50fd60b446d48cc90532224428188990d951ade6d786a10932365c35b8d9f09ce19f409e86f31aee3bcc6dd89f31b1609ec6b483831b720b44448888f1d0e3ba442488751a12061469649f39de636ec33e89f300663424424884b1dd221d47af8d2d19c60b7c88549f393e62e1c0e18b8b971634b2379c67d04ca09bc6b48d8b006a0e0c5c38db91a5a21d45c5885903923a1c684858306e6332415a8aae8d6f12642658da90d6e35dc33f826504de35a46c5838308b236e422f8dbc8d6f018432a8ef311da36ec16687150cf2039c3528cc91122223c4428e87113e21243798d090d6e07b46dc8d8b008a44ee13d8d68a273018c0338580a26f0cac7374f1b8846) (ReplayFast.packedGroup 6 0x35a4010802d1ec21e5c6718cc9008e140403d84610fb101266d48c5f0246146c7b08d7e8057001c62f8f511a5a01240048d970966008400f8d09005a01ec3ec8e87109a0252010c00718be007c68481d1038a362c7a88d2c800f00246cb801f1a1200b43488ba319de017c5b28d691d6e0b340108cc9000e338c04b802b1b52140408a80531afe3bcc6dd8089016e0a7c6dc82e50932134450a8d9e8113140433087e70fca22744278711004e36e424c82e480a7338c6648da90012365c28082ff0536436c0a287e504e6213c6c580271e5612bc6d7402b8012365c01684e319ba36e4282829f00a635fc86d802b0fce367c44e8525041e36ea029c4e30012365c66f83d71b160d6411a402b853e00246cb8505005a175486d849d0fce36bc40d879b005636f2003c021199200246cb8ba319de35a4330805f1d6e1a4400f8d091ec20bc46bf8dbb000e36a42718cdd1b721414107889d1d52119a003c29b0012365c090871d000e367c2688f8701fa014c6d781f104e6362a029c4af121d00860048d97174633bc6b4866100be3adc3488b6508720e1c00f8d09006200bc0108f6105e20b9c0958549122223f40448d9f093213940cd8daf1a5a015c029402f89c6294a010cce30062017c3488b65003e36a4010802f1b3e3f4c268808f07ae22ca017cd2d009e00246cb8ba319de35a4330869116ca0e1c02f801f1a1211e424d80531b5e1394708802f011d014e2c088ae805f2e8c6778d69003e34246c581f5005e27ca010c0310012365c5d18cef1ad219843488b6500be007c6848f511b163f5c6cf849b004222d2017c0091b2e126c4268021909609cc7748d7f1ebe3bcc6dd401f8d222e8c00f857d0042317c87f805f16ca00cc7e98daf1d6e10e42c0814f03c2061440c83a10032224c72c82930bc21004052821301c100860178da90012365c5d18071004612cc0298d2d009200846b486f71d363ecc6c580651b7a072c28d865d00f61f64743846309fe14046dc8045199100860178da904f200846c540538d22014a017c01f0d2200bc62f811909be13240778dae823300bc62f8691023236bc0ca8d690dee298c13a8d8a832b09e48a04119805e317c00f857d0f9a1a44077c58100a73d440298b26805f007c2be90ff09c63f4c6d788730b01007e00f802f01de317c2718cda81df00246cb8f511a5a01bc4288ea10f4236bc25b81cd0b6901be0048d970f421e746d788671b7900be0048d97003e1bdc6b4802f1ea234b40378c5f19b612642688d9f00ae11fc42c8e871e7a02563ce8dbc80df007c37b8d691b5200860048d97096600bc7a88d2d0f4236fc3ce8daf0c3236f40e68fc0803f1a446c5801f18be0254671806f1b52146c01080091b2e12cc023802311da2c9c6cf8d2d03963dea037c06f003e317c6c5869104f209fc6b48a631afd025600f8c5f1b1600842f9406f803e317c6c5806f1b3e0084476406f893200246cb801f18be008c6c5869108f2013403785f31d6e2c9c12b8ce31a5a427c0e580950a363dea04ac4df03f216944a8893901ca1594464406f803e317c029cd8b00432e8c13c827f1ad235fc01f8ceb18220b741b58e62803f017c0198eb7059a007c439814f030a12642688019021e03bc6cf809519c6014c7b5847e803f017c75b82cd0d222d9421c8ba319de35a487f8daf0066362c6968d35075e073c1a78019012a007c24c84e309a236a46cf80570042338c7b082731afd00860048d9708fe216442d885d1d0e1fb4750886b01d2151c2db401f8066017c3488b65069e00641fd88fd1f9e40ca004cba3001201040108c5f00de367c00f8db50cce3d3c26e87e31b5e3cfc6de81191aee1a4467782b119b6017c12c8b651ad236a46c5808f10e643c45c9835b0946160453d41198012007c6da8f4f1b5e008462f84dd00de367c12380590d1221cc6968581023235fc45e8e1f0e820b5466f81ed090a362c430838910410466004801f1b6a097c6b486f72291007e0108c5f0232135c0378195003e35a413b8d7f03ae334c6bb41d7803e39aa0cac01f1ad2008462f811904ee35fc004804100b609940988d77011207b4365401f8012007c7d98dbc803f046424c806f1b3e19f40108c5f09b636bc00f8d2d10ea217c44b84d71b52185c2bf87291b7206546bf401f8cea008462f8119093201bc6cf867d001201045d1814f00ba07847568095003e35dc044824104860ddc0878f0306d610041d282251606338c16690f2803f0024137801f1b1501be0108c5f059e131c08c8db48043002414e8db5004235a437b8d8b174601040378d2d1bda1f6a037c009053a36d47a78daf004235a437b8d8b03ae01c45d1818903f209b46bb8e9b00ca01bc13ac27f1afd008642b8009053a36d47a78daf04f2362c0108f511a5a073413a8d7f1ec214e4255429d853a09f47d18d68853b0464004846904fa35a437a82d082370a0c6f08d7e8233002408d8d8b003e35a413e826518be336c6bb401f8cea1bd2004c1191b6a007c6c58009023709ec2ac4009803e362c00481191b6a136c4da40438cfa13146cf401f8012046c6bf81191b6a34245d1829d1aee136462f85a7003e35a40218675056642d46f58af30482367c032806919920aac2568ce31a5a0b8408881c510a5169e14e8d770012136462f811904fa36d226cc03709b6)) (q (ReplayFast.packedGroup 6 0x1146b44029800a010c6da40078052367c0038d77000a36d40048d97008e35a413b827b1afe362c7798bed1b7633240248daf03e23eec66f802a8093001c6bb80051b6a011c6b4827b1b16336c68482771afe3bcc6dd80291b3e19f40048d971092212c77488751ebe34b467181e71d85011e0148d9f000e35dc02f80051b6a00d40238d7f05021a5c6c58daf1a4216042d28ace808f2c5401a80051b6a00246cb8ef317da221c09e8dbb199200ae6718da90e2a1f02014c0071aee017c0028db5005235fc015802d84ee1a5c01a8d68805700a46bf8daf0056001c6bb87cd0afa2d1c02f80091b2e00146da86551d0a23b41c3808f011a06a487880fd1a5a168c671804f0af222bc00c8d091f9e2f82015c0051b6a00d41714029800e35dc3e6857d0d3a2d1c02f80091b2e00146da865517da0b2c74288ed19c60e1c5f0801f1b5e00a4684802b006a35a413d8d8b1f2e34b402788ae8057017c6b1801903520d3c83c4029806621cc00c81530b45007e5f688ed17c20b741668e850d3a0b2c67187cd00be00146da8f8b0b2a3424696814d009e007c6c58593069e006401a913a803f2fb466480970012365c0148f47021e1f12003c0051b6a00246cb867f000e35a4137826b1b1635fc22c83831b7a36e400f8d9f1c16008622f8da8803f00246cb80071ad200146da826b1afe0e0c6dc801f1992160c4258ee9006a09bc6c58d211a5a19fc43a8daf1e8e3eec09e82d2803f001c6b480051b6a09bc6c5826b1afe00246cb801f1cce04dc6cf86f31b5d007e0028db51b8204dc1358d7e800f00141328db4800b00246cb80071aee001462f8021005635a412f8d7f005a342400f81ed008e3e240488cdf00c204dc6d48d9f19923bfc7a18026808f001c6bb802b1ad2097c6bf800518be00b4684801f03da00840048d9709c613446d48d9f1dfe21645df8e871b7221ac01384fd199204dc500401f8056007c6b4402d800e35dc0158d69005a09846c5402d804200ac6b480091b2e0ae442888a90f3a36f41af8762805700ac6d787a1005900be16c8dba805b001462f802b1b5e3564696802f1a1205340048d97005a00846c581c70b0a27ca017c00518be00ac6d78d591a5a13947f18021000e35dc37b81ef1b160ec4048838912c60f2c1338a93066635fa015c00518be00ac6cf8fe30042001c6bb80091b2e16ac0178d090dee3ecc0258dbd0afa169432e86cf00ba053c0c28859206a3a1c03d402f808e1a2c6dd80071aee001462f802b1b3e1a2401a8021197634b402e8049009a138c099802f011a338c16a8cc9021e2852024c00518be00ac6cf8021000e35dc0048d9708b20152023c00518be00ac6cf8021000e35dc0048d97008e1bdc22c80551a11011e02380490b56001462f802b1b3e3f8c01080071aee00246cb8d8b00de15f42d286cf10b221747438ea10cb234247d9814f030a36f481a865d00f71194664406f800a317c271804b009a342202acd531b7901366c581d51b52001c6bb804d04ce35fa026c0091b2e00b40028c5f00421e5c1c190bf22720262025cd8b000e35dc0028c5f0056367c3448fe3183210640108d6f1a5a07ac40c8fcd15ed01260028c5f0b5600ac6cf8c1906aa00840038d770012365c02e807f1a5a16042d28eff10b21fec7c28d090dee25e46c540478cd21acc0028c5f18321b347f1402b98323f8c3348fd30d1e1344359876b172900860028c5f0012365c24c80211b5e12bc24e8da91b3e1a3c0158d690cd237042b586b28057001462f80091b2e00846d7849d1b3e12bc6d4839f199212643478cdd1b7214140038d7704be0a7c6bf813d0ec2244433280331b7a34241af8234804312640028c5f004235a401a802b1b3e01843478f95011d00ae0038d770f42362c0028c5f004235a46ac8d2d071201547f18299006a19a424c80091b2e126c3448da90e6e04cc6dd82d50496207444c82671afe1e5c1c18cc91b7e36e4282865b0e1e3d8a010c7a1003f362c00382611aed00160048d970042362c89f801f000a35fa00fc007229900160038d770042362c00286f704c635a2002c0071aee00ac0048d97000a36e432d8d091f96212c774804b04c635a43cb8cc90046074c42a87df00f60444671811f003e36a2002c02b0042362c0038d77009600246cb802304c609a46b48d7f0dee011439e8083056e3424664835506ea074c6de884d10a221543fe87df000a01ec055810f128a0f641a2402ba27a008600387da803f149c77f8d9e800f001c62f802b1ad201340158d690042001c62f801f1a123d44037879d1a5a21446de814d0ffa0ea2015c02b000e317c5d180471afe047408b8cc919c600ec0328ce6808f00ac0038c5f1ec21e5c6718111199100ae0158021000e317c0048d97003e3424016869100923d84671804701121f643ee8e871d4201bc6c582791ad2298c24c84df099236bc6cf889b1ace34b45b38dba811300246cb807b093212dc5318daf032a35a2026c2791b150126010800718be00246cb801f1a1200b46bf804d19c6011c02488550fbe01ec13f84b7227901260248d7e80a701b4673404d805600840038c5f0012365c00f8d09005a149c6cf84a1009a01ec3ec8e870093001c62f806f0d0500ae0038c5f1b5201240158d8b04ea007c68480091b2e001c62f8da9096601240158d8b04f2) (ReplayFast.packedGroup 6 0x33a2174c32b15f10b9e2148a6880d713cc035853a85cb0cac146841f087a080c3708b0d16c60b8e37e8b3322350b862148bb085bf0d1c1c842dd866a0e62090c3c11615044e5838b1f0226048476d42db81ca10c4039830b0cf50b661858315142d0b5681f801a85a702fc09b42d18d8a00b2167c0110af5022621b8613011201fc72c40c1a10605bc452837903f2030459d42cb861e10a476442bd886a3a4215dd0b70f7d0ad619383db1af90ace19a8c16856310841da846f1ba219c43d942af8ce211ba134c6f104d10aae35390ae84d3038c0c4877704d1078621b81e0853f170c3b585970ee20f74857829d8f0e1e9a14dc7870f06193214bc0a70d8a445a141c61301f615847b24281814e0eca13fc78b079909d637587b884e7121c27a855b16f103462fe856d040213d4307911901a217ac07880f70af20062136c6110402156c27a91190bd603442bc810084d3424c56b4241a0f61ac42b181ed09cd08f621182410df208f461342679a46229212fc4930b41096601e8f06849705dc1a590631a46069c03e81f280ab0154851817502de03b202ac1a32142428c02a83f507da03cc10c8ecd1a4509060208f3f20623c6a11ec5171e35026e3088fc7086e2294841809b0f9d08d62ff80fb045244141bc80b9036108963dd90e684271ddc1ef85c92199083e84188a501720de409b40ed81e603b20fcc43d01fe089a0fad083114a0de4060813683e303cc84f41ef99b210dc20a82010ce6275482d82db067e10040a880fe83db108c2ff9101184e01041c684770cda3c6a0f5c79f0f6903be1e880ee809b10dc0268ff683c30ce474641d78bf2222a0cdc3331ca506563a487690df90616238846f001a3db209cc8a501b6430209bc16f175904ce20483c71f4225a2095c86f1089048e1a48b60823f13ec27384ef006e06c208ec0870281046e2088efa823338042d941178b9a04563fb90aa80370a341f7834f0586006c89b40ef869240aa073ce83224102de146832b180502962ae88ba80cf019c757409982de348a04bc50d1ba102563028a0a811b080459e85ea811310546544083861a3b2203fc4231dc901ee372874880df0f6c0c0406d87ea39ca032d021210a389c339405980b242ec77f406194f225dc0b189c680bf19ac35d864c80bb1ac423a4055842a085c1f6804d8bae1f3a025c3cb18e901262fd8c14808f37240238e0304c63292023c27d04ca31da022c73d0ce5010e1ee8bee806b08cc5dc402f878a31d2016c0b3165a2252015c0cb0bfa184c07d9104805315840658b5c804f098470240239c4637f41328dd48043163c2f5401f8c1a15bc3184013887a318a007c417103d002e2fd87b880130e941d08400800b013c04b87c4800300246cb80051b6a000424c849f096212e425a8d9f1b52317c6d7800b1afe007c7059126801700146da80091b2e000425c8c5f093e367c03084b51b5e126401640079c9e1f3a000c007000a36d400480011b72002c6dd800f18be008438b87151afe36a427086b6801f004c6bb80051b6a2e8c141828504fa35fc6c5800f1ad100860008db9002635dc00380051b6a00246cb805f004235a413b827b1afe362c35b84cf09c207c46cf8da9110a332401387c11096338c77482df1f36442c02b8d2c804300046dc80131aee017c003800b1b7600146da8ba30706011433780351a6235fc664824319ca0af415782810d3a362c6cf8b8d072a18ec58182ed19c5004e0028db504e209941358c5f1ad20e0c6bf400b800a36d40058d7f002635dc138826518be0e0c6b44013801635fc0028db51746004c0078ef309aa35a2005c0051b6a2e8c141826b04ee0a0462f8d771ad2362c01a82bd05d100060028db50012365c0058d7f050609ac13b82810e46317c6bb8d691b16000466485d50d5a338c1788dba800311646de805f000e00146da80091b2e2e8c15d82e91b7619e40008d9f09960082000c0051b6a19e400380011b52138409c8daf0386079c5c54001800a36d433c80090002365a005c0070012365c0028db50caa002c6bb827104ca09bc62f8d691b161adc01a81f1099e138443d8d9f1b52338c39084ff1ba61f0442c8cc91d0e0ad4792846706e63422005c0070012365c0028db50caa004c00580291ad209f462f86b700be3bcc0f8888509c236ec6648da90e1a039a005c007002600246cb80051b6a19545d1800b1bc236ec33c870d1bd600ec66489330b05004e0028db51b161b2c4da400b800a36d40048d971746004c006806500be01b46718c5f1b3e0a146c582b300160ad41558cc905c200bc2c1400b856608f412083690c82190c7518257052e0e52003c0091b2e00146da86551746001c62f802305060a14138827d1afe362c6bb8d69005200ac6d4800f1b72010c35288911d0e002c2c184fd199200ec15a813b17e237aa021cba3000a36d41418d7f050a362c1388d7704fa35a40078db90e3e36fa007c66f056e29dc11f800f001a0dc41b48fa51d46191c14b839504a900ae0028db504fa35a41388d77050635fc01587150e4236ec6dc811b001a29da015c0431b3e00146da82831afe00a40048d97004619540738e5b199222440158e870aaa36e2021c0051b6a0a146c582831afe00a413e8d6904e235dc0048d970caa2e8c0368a5702360aec6dd90f9199100ae0028db504fa))))) (q (q (q (ReplayFast.packedGroup 6 0x31c41358c9a8aff1afc38445558f4e1eac33285548adf176424390e51e523ec43c58bc68ab30a6c3d545558c1e1eac2cf8f2909221aca2a9c2c70cde0b022a6c75b080115262bb875b0ee6193229cc29b1bba1dca067c0cf021a2dfa294c75b0b3e168c2498e9c8a371704872405780ae002680785dd0d9a06740044365868e058c1b245178b6231a2264c4870b7e2d12240c90b08ff1eec4934057957e015c23ec7bb15e111b62a38ab6836b0f743b88597173e13243d3405780ae1b340da40e18ee203821c3cda51b0e09bc6b8437f89ce00dc27741b580ae1dac5d38b4d04e20e1c0da85d90f0e3ca2174c3490f1610e41e882e91d4e03861bf8bf301c101a603485a8870f16fc0da4271874a165a12dc42713e9079e4cc8ad11361044e2f88112836f17c44e04013851a004a0d9c30d1d8d015e02b81b3174a002630780b7201e10846ef90750bb21da437d8b950f0e1a9c2488c7f0d3e2e042d485c300d23ad46f18009036d06ce02b819d9696183c8078ddf20ea17643b48b950df61e1c35384910d3e16a403481b304a9052e0c081751a1502362a384aa8117185428b405780ae02342e1814b08fa022c26c846d21c9022e6ef842101162e942438b930b86183c6788189033a069c1a983870a7a09c40f3829b16f61c1412d447d811a052c24385c30346237426c846d8bb211720a5c615076a052a138c60f090e33c47948f69220e17642f38b7b1d9e09d45ee8270870f3fbc47086050c42381c43e910d1205015e04685c300ad0d0e1a18387093e409a1c3cd9b097231421a1cd8f1b2612b46274057876a015a176c20517b509c621f8c6280b317ec2964057811a06d42438fa9036a121c046857d00b212640e18db11b4234bc02b87c908fd01660da84870c1e33c4046819d03460d4c5d280590f0e10846ef83a505361dfc12dc43f0ee5079e0ce84870c1e33c427c84fb0536136c884838908da13b202cc08d036a022c0d18487034e06743078cf11dba3ca42948da100021a142ec8ba506a6062424c8059051a079c75f845d18c61aac1768f1683cf2f7438386af04b61eac6db8d7903ce09c4630405984aa0d0c6bc8d8111b6381c6fb80e500b109d6210876f04e906d630a814b8aea24346d5408d924202342df808d029609cc88c85392152121c307878b19e23dc479481b50bb21bb4736851b0ede2f720a5c08b0a720e1c0468487093206042be878b1ee2000479485d90296152467f414b80020e1c24c8db11b4214a43428dab08fa216442e8e871072120431b88b508421edc22e8d990d563e8c0a587ab1ad631841cd90ce8a931a142a9847c8a73108404684870c1e022c67881811b62342c2a48787074a1ecc3c985391b19152679485d908ba1aac1f087aa8a7313fc0ea89728a53151c2a88ae0811b14a41da85ab0c2a2434046452981160ed40c08615121a15d46d18d0100c216c44c4451b9e1a14a20bac8d5118e058c47f4169883e00640b48175043909b62fe826c8a2f15d44868da28117022c49044b58bfe12d2257c4ed0b4a12bc5c3450d87723b12091c3d10245141623b84ec8a0338bc5c78c8f1c5113fe26884e592d60ee44af44df8a9a151c56644db8d561abc32644d989221e1c2d244d58b622b52268c3c1078e29ba267c7830749132636d829a895f033c0198c26863f0c7c34042e9835243c206ac2e901a9123e2a38eda810710140414461880a43da1c4c1a7095d0d3e2a88a8082d302fc2304101869e318a045c08b020205a45a78388890b1e1c37f8df0871310ac3028e51210641fc66a8151090a123c2638388891f10ac302841f040221f44448e55108e2b4476590e114de293421c8ed6890b26044af9123131d0e2631081b18a8e2b8a0b4c6051ca208044b98ab70a8e17bc310887d1caa2b447658a5b15360a3421c82ef0402420c2428cd48203394430a8389157e17fc84188a5130641fc0f6816f017e0064080848f0aea35ec1928af0820300642e181688117022c505408d9b5633446d8408b8116154430885ff114a0de405f81b10452040404685211b55022e83f8af080b7022c0f4805b0451131e2f78ae2898b0f643b387710b2e407415b8f4a82d305a425ac78708b912be0ce8018891f14f448685c12212123c27444ab8c0a1f5456844a3a03a260c83b449d802a00340c1448582a2318a234c033180907be1bc85ff1fee2d3c0f78cd5029e3fd2232c6131cf61b42069c015092d02de21086e5016e41d201dce6d1582108437191370076034c6aa41378bfe0804841861302ea04dc452807f19da027c7cf908888c71da437d4357904e1014214828b06ae1f1a230c0cf003107e60fc8ac288bf17fc0bb877107ba3d5c6368c2685a7420c0ba82d3114911661a980db184d055e0ab8bd087df1d5c7ce43cd87a234d21d4c3c903b90e96375869283f31eec57a40ff8d361e32003c43d051a107c1c4800703f203fc59d8b9b1cb1001e0cc816f000d0e862068210873f151c40a43959d062d021c4c41f1ce10e0e1ef8e7686ef0f7c6044375864e3d621b9c22d13f50dc6778909c86d70dac05780ad13490dae51c80ab13990da62138aa686b71d94454863e86b310ac50642cf859e11d20dccfb903710d1629790311d2d0ace20982b285c7058c54240d3887a080c3738419051a0cac3708b85161a034c17142f180ea) (q (ReplayFast.packedGroup 6 0x14d45528771095d168601689dc8b3f30b476545798bde2b82257c78b083a0f442578d6d0f4915d644a8a3086773eac81984931c4108862ba833b0af208847698955085618143108889108e43845a78a4c8aff0c8457342218aea15e42158605067615fc310887d10fe222472a87f5108e08844aa84cf136115fe2f885ef135515e619d819d13d515d652d833b898e0cea267c4090c4a071c861433b957e06744c48a0b0c0a188411ac889108e15220b6c56502d906765338abf099e0674854833a833b1eec214861101f608d4343819d0aea15ac26384af09fe15e42bf89d90b2710247d085348aff0c0c5214579885224c44c08c2f129515d621489dd15522924574898f078230ba0cec19d15e1133e85484cf06770cec49044cf957e133c308823513b1133e4c480fb0d0e10a42f88bb10aea133c2b584af1515133e21484cf078228a47ec8aa08aeb03ec343819d0852133c1e08aa4899f10242238845107617342d585b1099e2b522b7ca25137515562038b568a930c2457345398bde262457883370dca1b3414d84d50c3a21fc3fa89d90a6b25a4545452988520c0c5ec4505854e13b6438861c891b1b24246429b8ae6407a02fc60f0bfe420c1bc867321122d340c18f110cd61da42bc82ed09f2017c14d8e8e89b7036c0c144cf8aca061e0c38787220d12be2cb876b169a1b7437d8c1c891b0c1c396444f8b620bc42f787ef0fe6218c44185070ba6187219dc33b00120e8c19d844f095e1232264c87f1766220a257ca5b156e25cc14580af095e1fbc3fa8827213a270c5a7867314ea1b1420582a6895f04a4178807109922aca246c00914610cee0048f5315c6290c057848d01ba0cea246cfc314ce2d3c33984ff0d8a22e219dc33b197d113e2278ab7001218545638a5b14621b7c4e186732112108c2ff8e270ed23ac402f86b916222fe2227c009073a3f0c22787bb131e29245748a6b155202bc1e087190f0220fc4ee88270ce61b14843444f80120e74580431d889e296418e8a10889f0c441828a2e87473d5452d439d864a273c18c8a1887372c94613425d9d26097437f8534871b2ddc5f243879e26440a1a8c7690ede2f4a034c28d00d10216001808507fd0b5646588e32032241a164ca8707ee0cd42098c248583303c5b540098012248215fc8ed073a0e6c2d240cf819e3572142c03708ed061e24383a3030d09ae3c3869e830f121c307816d003a3e342bf4149924e151448e40d9983e314a067cc6f1be609947064069849a01a40a48400810b1b1406c406986a2093c16a406195c62a2c89089d880af2bf4160401d890e3ec2004c0571ffe015c00485bf1bbe0074049833500d2239430a8057019e00242e1806911da16fc1da801d01260cd4486857501220ac46ef8501010a02440c080611a3234441428c3680d300242df83b500ae18542e18413003a024c19a890d0aea0244034879b0f660adc13140858b2e1dc436d829b0f4901a600485bf0b8600740488b6e803b00242e185bf0c2a015c0678091076a104c1ea83db03d61e7c03782c90f4217642eb90750f6615d4486801d010a23b40348254810b243430a857501223c7415f826b00e601dc4ba8061178224aa00ec2b71b4a314c13e8d5c8013015c042809300ae104c16483df1bbe0ed40428c17019e00240c3801d090e3ca454e85d921c6113a08cc1191b9a37d41328e0e85931e0c1c341ad804e1eb20c3c057082602142dc410d8f66133c3d3408b8bb2175c63f4085876a022c02b833508261854307810d0aea121c67882c9091a015c0458615066a0ed408685750592121c6ef8413035a1eac3d681870f161dc42ec8b5921ca113c1c680851cbe09ea1c6c1fb071a13b2227cb731e5e1412164c60f090e33c420983d507b6113c1c3853905910e1e3c38793095d0b261ef844f07b60f5430783b5066a104c3d18f290a5217642f387730f5e41aa086c60f076a022c02b8335019e104c26d900908aa2d641fb8555098a0e1c2a486ab090e11746788fb1074a04347828e5f05910e1e1da87ad070e121c01345558aaa1524355856f08b9155602b841320122d641da81ad0f56061c2b78387921a0e1a26dc60f076a015c19a841307be0074243856f19e241ac3da80270db6136a013c4e7004e13ba00ec3df003915262a6854884c735742aa8c8504c637e22aac279159515363c3863d0d6515263d385550cca179435984910d162de229cc6af0d563ca42f3854884f72eac13d826f16d109ee6b082611ae9009e01b8f068047008c013826f04f6372a257c3a50f651236355845d074a17643d9878f0aa9009e0138dee8117015c21b8413011611520d6cddf0f561d443c3829b074a117414886c28117015c21b86110406104c1ea83db0f9e06b40458ddf0a723ca421b8203082617642a682ad20d5022e02b80cf066a1f2c00ec0910c2a0ed403782b10aea24340458d911a0200746294353839630c20aac6450c921aca067c3b5211217fc0f68673096a1da422e86db019e16fc26d848d095e1eaa067c0570b264224067879f0125033e02b84130b26305c80e90890ed212d433983b5169e41fc04d8201019e0a3421a8c630a9a0d4c30781550b45033e048890d0c2a15d45ac80cf204a3c722c9d03700ad16167499069205209547d38b5e8b0718144078ad08b0340c476c426b98f6) (ReplayFast.packedGroup 6 0x28c55f842b0f76292402589dc814718146ef8abf0f7614e41bf860f0b7e05b42438cf117b900c6216801d073a00c40518135133217bc16b85d313ce283c30380b30d92151443240a3803a0e740a383310c0203f42b580a2828f0074216839d006215d409ac87f0fea181a018c5ef0c0a00c432b81350f7e075430f41358856181443e887f111239543fa88471d96188c8708189099e051c2cf8135217a267a2cfc78b0b3e34d232bc6050bce18b63df8ac68bcf21fc3fa84768b531c0c7c1459f876e0f44861840713390e76505859f085a007430285ef0b521efc30f86210a7a0e7456389dd08561814204812115510e762d885ab0f16179c0eac9dd039f10240ea839d218620140e7910c8bcf2ac407e91068b53181443e887f111239543fa88471d9616a421586230446133c0718c13137916a6302887d1caa3b2c2f78a9710fe1fd419489c3182625a407a8a75226a0bba2cfc0b7003915d62f7861f09f716c407041d58c4a10241ce81d52185051e21590e1028b267485e89b6814741140a2814709f6028a28bc031003911de2ba89c2811f22545214031866203f4381856b028e05140b6862d0062023a0b6c0fd02d9113e5ff801c885b401c00e42d78f7e282213fc2331a1909c61968dd701fa1c0c104c56b17c504d643e8e551d962aa208fc87d10fe39543fa8ecb0c2d038650180fd0e0605b206fc969112a288a06cc87d10fe39543fa8ecb12d229ba02bc0a700ad028e01880de813710b412482d6803b0074533405f912a14fc8114027815e0c5454f8b37054900762638ae30146009c00e808b14ca017c04d8a0a80bf017c00e808b13b21b7c57840a3803a248202fc01d004e022c051854714ca0c1405780d901c2276404d86730d8a113c02f40e19276026c49840d9811602bc182854705162254207880b0fe620ac1508657153e08cc4af40a3804e007404580d90146236206cc4170012082405980dd0cae24040ba81810e4a1962045c0091485017e08f8a02803b2b8c00e810f004e017c09a808b01c203645a790571331036606c89d9082e026c3399009210622944f889f513ce1b140ae80a704a70c1c82440e193ba026c50740d98c1240844cc408b8412022c06c90570bcd03665a685d70bb20f6c3b58771082e0ccc13883990f0e0fd43d280e10d1e16a2045c08b01b104d62a2837f08ee283a06cc417141610dc3088609026a2e247e38e8d04aa04c439280d8811742a46eb8a0f06661b7c4f3405f804e007402f8b4f01162764129827f1311094e3b585ab15e2094c36f878704e2290a045c53d06fe16fc243808a84ff10c46348189031609fc552405f804e145c02f89d88a2f262420b90090c0a2a942cf8a8a803b009c0f0801d1416262421883391bae195c334866d0316145c56a466d8672375c02f89bc8cd318145528ecb0316204428b87f51bfe29f2330c56b0cc11996119828b060202cc15046618df61d2232dc89501662f22329c56b00f50d864eb8aa315120d8452045178a7e145a1c6c0090271047e2df8653023e0e32231c4150192435c752877c85e316c486982f080f741d46ef846300f519661198cae8caf1dc43b5859707b64034857873d0f0e1e921c6c4870b7e158c5a28b73071902860508e4b1eb9047e2b1811e8ca71e2c32946559d123b9a329c3d5219919460578dfa8337286c0cd8a4c8c6b18d449d4643937a4064498426b87ea2c6a129c77107b61e9a051c09b0ce637a437f86a70c1e124413585851bae094c39f80a28bcb002406e85e48c7f181c36689f08c7713544c44637930e16c4569423ba06a0e9416382c505223c0c11d864c8c6b26645b889f08c2f26f444a8a28803b158c00e460793ce22544cc45f381c62ef22f3c9e70dbe283a2f2c5d5199517862f080ad015e266a2f0d0fd11a1175688e88d9016623d22e0ca4f203227aa09ac457026a3f1a2dcc1c7100116de26f891483df155c0f745b58f763ce21cec5f122550c7618e810f07390e1e7a08386857f0afc5ac4365881a0d92044c5e30111046e219811a80df0f7c037401f8bea007a2d9c3dd2119096e215825a816f1b3405b446780122bb2029ca3300a50ffe32e846680af39dc1468435064e0ffc20980568b4f10ac4e245939bd23ac2299c40f221d139e30390b8835b17c430e419d959a152c574402795c617bc0ce85450a7e06b429e802715b62974110805f12f629f41e3842913920c242c944778a7a16fc08f853286ff151429f8ada804f067429e85a3003b16fc24386b109ce0dfc23b866d004e2d143d8874d10f600722d1c54515e114ce0c380fb029112be214842b13d512162038ec487c310a447d4285884e2aa208fc5bf090e1ac45a2811f09ce0dfc43d82850cda306a0d6cab7033a14fc0d68ab284431dac2cb8b4d0dba42bc2ed86fb177506b60ce853d0442121c2df86b1035a090401387a30f160f8208fc611090e16fc3588533023e2f92120c7710ed6165c3d18787215d088655b819d0a8a2b1a045c597169a022c78c8f08833b299c110819d157e10a43dd8a0b15e2131c4c484850b56135435884870ac609040d684e706fe27641db8c73081244ac22282ff0e9912165058af1098e18142148c690c3a062443e8e550446038c25784851bd112be5058af1098e10a4634818b0c0a187443f87f510fa395411180e313b2))) (q (q (ReplayFast.packedGroup 6 0x27d4537818d0751015e00e89210a8e015c2ea81170a8e066c30190991485066e2a381bf148d045e4ed89a90b5e045a02bc9210a8e17bc23386030b5e187444188810fe6200c02b819b03b207744de81df831e086a0eec2b5015a01cc0948323061629aa0ecc8830fe621fc3fa806a8337015c2f7892108ce16bc2a386030c3a220c3f9887f0fea01ac1ea8349056a10cc2f784670b5e151c301861d1102200c44187f310fe1fd443e8e5500e607744ee81e721b2038c1138189033607620eec20d03370574820406b8a8e01cc4ec80ad224204a41918a9080af17bc49084670b5e151c301861d1102200c43f87f5066a015c21b82b305ba024c1db807303ba063c4de912114dd015e19a892108ce16bc30185470566403402b8634809b077c0ee815d0312013201fc5ef003a00fc0cd8271214e2b0c56385af0a8a186c43f888310c61f440f1861301f608b48888a5b204228c4364848d0de2229484180a71f2201ac28341e3803a00fc0cd8271214e2b0c2d785ef158e151430d887f104e21f472a82f713fe444c80c898507d20f8c54d80e303c628c436488a5014e0c5c15342718bc600748038f810bde41541388545050a16bc30d887f104e1704127902113ce2294364828b060e029c153840b169e27c2142ca0d21aa2a9a138caa915ea283c2d7901884730c5c152421787a21dc411c8bf30f0a2ea475340d990fe1fd44b480d913e1066e0cd85e3157d066e01f85ef003a3e0410b85af0c3e066c43e887f13fe0bdc72a87f5130a406423b80e318262a6a0cdcf81033606ec02b89f5031e34ba02bc5ef0b5e187c43f87f52226093c321811f01b20f8c2e080570421066e2f78f810b5e187c43f87f50336283c30385450666394c31a419b8bde16bc30f887f0fea21f472a824f130a038c138819b21a226c20cdc5ef057625a40cd832d1826394c511427194d6277419689691ca62a4210bcf810bde2bd456189db141a1efc15d887d10fe291c72a87f506663b2c4b48aa71ca62a32090c0f917063f9a01fc01d04e20a141988121007e03e47238fe70bae0cec0f881ab1a46228c09f8033042d00fe2d782bd0bde27fc80c803e82430af41b982bd0bde18540908a991576406215ec33105790a16138801d050a0b5c75c9111067706f418acb4f1e22420a16bc5ef05ed0a162f7801d067210548068e9119b2305c1fb84250376118c6978e891ad60a14889818f13be08cc4f642858672105466c8c170bde0a1419c900d1d220fdc2318415182e33642d881cd032e31843588b030ca909c600e82d7062a09c44e1431584e202dc56185e70d690b5e00e831505ae178c4e142d78bde270c4ed85af05d20b5a18ac5ef003a0c540f08ac30d6a21fc3fa896908ee1b3453943158bde0bdc1748aed0d6a16bc43f85c10fea093c4b4863e85ef27fc52d824f15850ba619c8dd685af190c4cc4285954e4064506424f8862444a120c4090be2181421581cf0c3e3b142dc82a8828f111c0a3844a8443154484c421b80e60f0c0ee401d803a2b8a104c98f0f7625ca0dfc89510161fcc54f406f8d920c6c037414786360a12085c31b100d009e308810b092214ea00ec01d045a009a045c3c10ef501be203880707d2196a013c027131100c6190891a804f282c0a3802700620382028ca310f762922018c03100a2022c2a380af001204e406e8cc300e60c5454f8c2300de1fbc66f84e309c21fd4120806080df312c0df8cbe804f01440188009003a10d4227900b0ece290c01386c900dd009e2a385ef06c219cc3628027151101be2a38027151501460a3803100a21204004801d027203742ea806f0ee2107417482090a7a0882104c41d0ee218142f78cc31ada09042d5811f0c3901be0ba8181195901462278031001223d400e8417086a402c03782010ce642245a78e270ede1da40288fd108b101be20b80dd08aa1d9c03788d502ea41ca0a3c14700620e320b6c4391df5051e2f28031806210b40a380e188fa2afa01fc121152d00c600e803f01c208240b6803f0062007410d8889108e096c870824f05ae3fe44f342d7955215544f2424f81fa107c06483291cde040c12789ef0ed60e6c5ee83a504a20bda127c41f051a03242a9421b82da00740eac70303a90826216803f13fd075619880fd041105b601f801d02da0386070809505ad03860ea853f01c1075627d85cc82db2224423816d0afe00fc018801d025f283c090c4230bfe0cc46f487010d4e093c17b874b025e086a01fc42d0bde0074302814703aa00fc30f86210f7e14f45548ecb031610bc4098835158e0f0409083e507261ddc1bf403f83aa051c30280310bde007443e88891caa211c7658aa90a8a0e742158623217a3b6c8708a2901c6062420f828d01920ca486b8553096a309c01f83cd0ed62f7419d43cd8c0a21f472a8ecb14dd0e760ea860510fa3954765842d153507560a386050bde00740ea861f0c421efc29e878b06ff16ac07e91070c6d07560ea842b028e1814018801d10fa222472a88470c46088c870818901c6078c3c583cd06fe15fc510437f86262f620f1c4390402107c14680c903c507560a38605085a18b40b6c01d00624084216814711061f445638a310a8a1b2418b872d0e5e1bc4351816d1565051e018801d01470cc46f487010d4e15ac3a54031806210b4505801d0a2e) (ReplayFast.packedGroup 6 0x2484301861d022a290a08fc2150bc62bb44ee86030bde249c2a3861d216e2902035c01d00c2085406c8437040617bc30484670c06047c2a2861d10fe220c3fa87f300d606fc1ed8b4d0ee2165c1cc85d7055a0adc631838102a205fc0de822f01c64364490406b80d6078a08fc60908ce180c10a8437040617bc08f82b5037e0f6c5a687710b2e0e642eb82ad056e0bfc631838102a205fc00681bd04aa08bc07182bd0a8e187444187f3024d0af647c8905078609245ba411f8c06249c4eb85471cae2a2208bc4152001036603080d9023e2afc2d1801d15da19cc844866b0dde08547c085ef0c3a21f44418e550fe6282c33b8985084a10c40718a671c8a0cb408b411f80c203642ff801d042a3e042f78aed023e151c3ff8148823f2afc30e887d1caa282c33990890cd619dc4c284250862038c3b48a67064e0a3417c40d9803a018410a8f8101b2168c2f7861d10fe1fd423b8607082e402408f40d9803a006c03082150b46036215cc16305d508562d78aec81b33e042f782b9141617bc0c6861d18d221f42178e55057a2a6c06c82b504290af64118abe85733e040fc88230c3a21f472a8aa71b8a2832159c4112011079e2a3858283370c045e2413986f20c54888411783362482030c1e700c22afc5a790550bfe37a43538139082a0af419c8ff7093a095432a406183ce045c55f841720ae1c940f080dd0bde0acc2d786030baa0ae42a3861d10fe1fd403042b9830205d447a865912010ace0f080dd082e0074491854706d601cc82b870b03021c940648cb5184232bc04884d7099612643588cb1196632dc15c8e791cb5045e0f385ef003a3e0408b89ff158611dc2d788050fea395443f86770c3a10c429f854714b62acc485829b866216a2142c41d0ee2165c1e883491635065e358874b05361b7437d4117882e00747c082850baa03745ff9009037632e408b8196850b00747c082e905662bb450585ef050a20443fa80df13b10b0e1358596832f03742f789230a8e0dac16c8cb919860bc42b1819685670ce4806428583aa08520f3c1e7157e1b3483f860908ce16bc138c5ef046a091e2a38920846b180c30e887f0fea01840f141e7803a079c10b421b87ee30920f3c0b70d9a1b9433985ef03ce27e44e18a75200a296a0f3c5af016e1b3437286731f020acc10d853d0c3a21f443f8e550fea08540f3421b866a01ea10bc6e520ea1da46ef8467066e198206cc61d18d2036421789bc842b3b2c704867683e315fc18989e483bf151418d8a3e83bb0c7447b417b861e269a0b6c42921c1041646a889511dd032617189d2817f1344064844b181a0c64514408b825e3d4c726403f852605b200dc03f0036007405f4069878e16d200dc08b007e17bc00e801b00d22bb430185af0c3e21f44448e55108e3de4082822d13ce15544fa41058c0616bc30f8889108e3f0c09783c1020904be5148529149d041630185af0c3e22044018ec5080e28a40c78bce8193101c2028a2280d317bc03480c920422bb430185af0c3e0b5444482e5108e077a064d02115da077447d40698192134403440c9884a109c7e1825b120e0a34194812080d317bc03486030b5e3b142029021120101a681089228037022c5a7801d007e022c00d85ef15da180c2d7861f10fa222472a88471ef201a448090f511e901a603480c91fce06ac66a40c980d2279c4f883c708960c6c09740699d72279c29489ea803717bc57686030b5e187c43e88891caa211c7bc801b00d2238c2a4857f11f60b944934069840201a4177810480d3032420f817b042a07c40b98068820b15244f5401b95da17bc30185af0c3e21f472a8f791112211c082902111c6006c0efc57f124d006e372801a820b2bb42f786030b5e187c4448847204224041f090e0811700fc00e808b017f151c576862b1112211c077408b807e17bc00e8105017e022c4ed89bd1352180c2d783c1084e1212045c40901161ad443f88890fea211c5ab861681170da4553808b148d02fe00e803f020a17bc57686030b5e187c4448847017e26a41898ae6817f00fc00e810515da17bc30185af0c3e21fc3fa80bf01bd04162f7810515da180c2d7861f10fa222472a8833108e3de40ee81df11b226644d889bd051a10f407c83290782109c0c782f3181a091c82c41df83be109c55241df8812187c44488470796111a0eec6030b5e077a082c5ef020a0d240ee86030b5e187c43e887f1caa1fd47bc81df017e266456289b083bf08d430f41dd93b6090450681bf869210ec1018c63051e10643b98216820b06fc2f781050c0616bc30f887f0fea07640f1832910fa39547bc81e71ff607742a281de83cf26644b489f083bb06fc2f786030b5e187c43f87f503b221f472a8f791112211c31a857f169607720f1c9011bfe23620efc70303bb2a446ff89dc83b329346ff89b0820b17bc491810514d20d6407c8c12837f17bc21481050c0616bc30f887f11121fd442390e10a6a26e2082ca8d1762276a077c3cb21d902fe312815d009900fe01f8abe80d33c0c57b401b86560a3421d841f040244dc16180bf00d210041798105003501363b880ee807f00fc026419b8a8e2a7c5214117831e06344fa405786f21194841404d803a015c5768921169e16bc2f786030c3e2204401905500e6077c08b804d079229ba08bc07303be)) (q (ReplayFast.packedGroup 6 0x30e2e180ec8173398483180c3017203ca076c0ed02f203b40d1808103e504762b08f21017a3d9408e8fd48217249c48e88f502162362097cfef04a23b1c20388ce824715442a3897e8117048c47d808b035e048c48086cd08be2e9c7f7812f08122362097c47f08ce180c49381490595048e0d784670116048c52686030d9a117c0df8fc314d604bc4d8412388ce180c214825f025e048c16989b8824710a409787bb08be2e9c0df89bd0246274212fca8b0d9a2bc20d7c08b088209ac38581dd04be23ec48083dd05f623647f78771083a10a43dd8409164611240ae883f07021fd441382311e2a23d42ea828b123a06bc5fd426b84be23ec12f808b12020bec46c89271692165c36288f5005a247212fca6701162a2c17d89d90b2e1b141868a4304770a2c299412f8f7617c42048e6482471efc4448847063d022e4c4892100c2048c0458ba71495048e11d83250f760184214808b08ce2e9c30185af04a239444dc408b84762a2c19285510f7601842fd8615083a1dc47ab86c50dd21b640458aed0b5e18ac2da8ff3110622241db83c10de21f44423872f025e1a8457b87850f52184c7ae8e950b95022e3dd80610bf63d5c36283250aa2048c0458843108a1f4441d872d044a1bc4139863a847708ec4c7895f04ab2d3c3668b490b2e25544a5893105a22602128c5f1225d08ee11d8a91048f2d342fd806084772a2c5a48060847315cc7804229868e0924575819317bd076611c8b2b042105062b0903303b20502068c5fd01a1086e1248840839b340c67a81cd1861053e0a78ef682ff086c22b415b866e194a05dc34b017601f481a40bb81760d2c1c4858502fe40d2076d0a3069603b2079cb3b0bb2175c3e7822907ea03cc0768b1d02b508be06686ed045d08d60408b3a825b15ac09640b586de02d2063c3310e06432202ec6e30bf61ec43b48bd50ae20ecc82586fb018e01743a14195866217ec371857117aa06543d8422f8bf6445a113c0fd0c1e089a10bc3db082e1d9c3b882c2835f1b1400541578bf606ba07cc43d01f2080c30983a709ea158410b8156844f13d43c485eb0aee2f720d7cf5701f6184c2b08f65070e3c820d5c0f90d0e184c1d384f50ac214dc0d781ab1e4202f47ea8be11db211ac898421997f60a5c150421589ea085210bc5eb0b323c820abc613040613d407d82270ac217ac0ab8f8c842b0bb40f6c60f0ac21e247908387092607b2105c7f51f7a082c2e8835683db02f47d740d1819613d42b080d10915078e2118e88827f065c040813e81eb17fc2118219114a37a404c870101ea094459c41db8ad617fc2118219114a37a4821809882430ca4146812083b303dc00c41b58ee22cc40cbc5e922220fdc0cc819f167640d4819413fa22203ec0cc819f206a04fa0c7c76b0842136411d83a504be17647ab410d88420432090d0e9087a0482086c5c3053a04320bfc0f719e505f62e4817c82e305c40bc8018823b159408e415180fa07da09cc5c3036904d6147903281b717e4801409d9fd62ed4836866b0bee105c3bc8e270dde027404f864b0d72036a099c237003104b688880fb21de30747ea8fb082570a941e2882720c1049e0598bb91129047e8458b4c81b7047c32f8feb0402182c80d85eb1d16036c594905f0af5047e10084352002115c22a8bf116223e9417e4101851a10e408040df877a0ae44b4408f9396058c53f4057886e015a035c55111bd018600d8ae28097165c3b8841d0d9a0f6c13587668037006c030847d00c20074025806b0bfe19cc8078de90c2604e457682470b5e180c37f86c50bde187443f8883104e218c3f98a4312420c6405781250992141c84380e30d3a13cc53387330a6d01ae02580610bde007457686030b5e047c29e8547024e08b40358b4d0ee2165c14286c50dba3f0c04789a9136223644de8407060603ec1e080df02561112047c08f100a21b406f80fb11ea00b447d40df8bb230747d886fb08f21d743bb858b031e2a92035c3cb13b2037c03587f501f620fc47a811511f501ae06f88090fea200c41f812d00d606240c78227084a10ec0998a290606293a096ca23022a2932093c11f0a7a007457685af0259047e00e806100962bb42d786030bde187443f88890fea211c093822d026a0a140478a43137a047c4d841358bde037c4dc81d902a226a2093c01d0036018457685af0c061eec29c86cd04e1012e03085ef003a012c8448de90ed207b457685af024e14f429f8547079604d450188e30912065c35486ff21b904d65e68bd6824f139c505404b803a01842f781270a7e151c09a804b02fe3de44cc89e71406238c0ed829b13d5076e214802d06061b14099859713e105fe2f788110fea05fc08281db050a023c0ea89b083b717bc06f81d9053627220bfce55107a20443fa817f050a023c4de811f135105fe72a883d10221fd406f89a9137205461e3811480970d644ed804b148d04d600d81270c3214f410b812d8d9a09c403dc33700f5049e00e8f8100c217bc0938aed0b5e139c09a861c824f00747c0801b00c21eec2f7853915da16bc3668234823f0f0408ac407085232aa035c3c703b5018655f80d90406018421b841700d633645d089d50ce6422484188a506f219ac09686ef044e1af4200839706dd01ae00e8061042a03642f7806b023e15142f18aed0baa) (ReplayFast.packedGroup 6 0x2bc2054c3dd083a05c4026404f822617c4215860506363fe4591883d107e39543fa862304463ef4027814d016202a40b580e90fd21fe2096c12d01b22ff44e1412d8c0a03641398abd1cea300448f812d15c109ce30280d9057608841398e75157d09ce600891684e32d1c822426b8c0213d4822425b84b61122133c3191e45097e328899513c509560c985a682e30d240d28171007f081c01f4105820a245a128c73f0f6502e605c8aec849710bc4b541ad9dce3f74624415982b206b211dcc0b10fd08de27784f11d0a1fac633421d8f360e020fcc1c706a507b62b88331083a1b8c5e587750eda1bf414a8b390e8e1a4485640f9835603e20d3c3db034d04d632286410f190366123898880a3005c028810d03f207b4220813509fa036209ac467045e04d20fcc21700a1036606c898a83ef0c2c1cf41dd91ea1b7c46c418f93a218140c7891c834f024c1998216833b2744302818f966a20443fa812fa13a28ea086c051021a04ba0c3cfed003905de21890cb02a317c44ec410d87b21dc4086821682731a9c39c873d09ee1932097cc01003902ee35386d480a3299c028812f157202ec5a7841d0ee21b343d986c5148e00b44ed40bb817604bc572413580c225f2097c0bb00a20a7c00e410b8862181476f812e805317f401480cb0b0102ee5a4805080a717c44cb405194ce014c05d81f9180200743b88597027242243628051158e168457440bb83f2300400e87bb0ee204e48448a31156e1b7c4e1405395da299c00b810b18022b1c507801d0b860f741a584290ee205dc0c384671662277402982ff031e069c1c490350269014e204877107ba2cc402985c3164611240ae883d225a395405d8623026a06240a88b18830f061c1818a48830f00741ee85c3141e05dc2bc8605069610a40c389dd08122c8c48d844902ba14f441e883f225a39543fa83fb0446188c10880e30312029c8328b5b03ee124c0408018830f18140c38113123d061e46b8b21134d042e5338017157e30045058177003a170c1ee87711dba08d40858187033a0c3c48d89d8833b15140ce410b885200240854177803a18540bb406b8c421efc03541778ee210740ee845f0b6617fc0bb8f1b0cde087471386ef16523c6427c8bf8830f121c2b28187010e13a407b80f11f4605c41c042358aa212aa115c06112e1085630785fb04290836307856120e108260c98c6883db40f423340318a8a00c2029c5c30ee210741ee834917261e2c43b8bf306fa014c3d441dd8b86092a0dfc6cd050906d60ee8b0082bf064c703408b93360c6c4d74017802e022c0af855714b5057e00b8a4d002e300411b41599d064272079cfed00c1006e4ae801b1501005e00b85e301e5027e04f90a30af63c3a00bc0170aae03ca07dc547069d03ce079808b14e90286788849d0455005e0798017076a03ea00bc1b5011603cc53a84370406105c00b81ed001e17ec32481bf0c2613d42ad84890bd6057c050833f0802375c0ac41bf81e606d44af8901037e022c53a8417002e07b42fd843714fa16c403a833f08a602440f58c7c83db01844ac895d127a1b7c494401783de005c66a41bf86220c1451041b5811603cc53a8fed01f506be2df855881e703cc2ab808b157d048e2d68aac81e7022c091808b01e6415c4b989c300c2242c2fd841d16922e9c7ab8ac7068207742a88b04833f12445be415780c225ca079c0f30116048e091815700c1048e2f1897281e7022c0798c0100c2048c82b88c28247107403081230ee22d3436685970d8a1b74369819f033225020cfc43707b60e6458d87350e7a1cfc1a687a50d321932091c061024608243b88597086e0f6c362839905fe08ec030801d0be226044c5894b0c0602e415b861d070221fc0ae87f504190666182823a81e7022c60080f2825b151c84c40f380c20074465898112e6262c2a384370c0642644a582dd00c2232c4c0801d1316180c2f885470c42220c3f980ad0c26263c2f984cc817316bc4c4408b811602e4526408b811603cc05c812d033e06d40d78198836b1eec54841af8be210a475e8a91150606fc546419f825a022c07980b91506067c0ed89b8833f022c21480b91d7615ac537807b14460efc63a4199a22206640cf8267137105ee2f483f7222218cc8198234825b022c07680f3817203ec07980b9011642144dc40f3817203cc07dc06112bd03ce20485f1085202e44af83b50a6a288c3fa8303107e0f2c22240c38bf6184407d84f50ac23c84176849303da02f41d940b981e6022c0d780c3046e02e44d883dd036a04b40bd8a690c06298453582bb143508de03089548187030c00e41af8116055e5a4815682f71eec535411d860605ea079c08b088204740d78ba7046e03cc0308208846f04740d79021174e03cc2148061003a26044c58931131e17bc0dfc5450c0610241878ec8835f1b3408ec441023a0bec0d781bf0f7601445a6859713ba101c181828b0bf61b1432d8ae8837f0bec4ec84090be2030c07681bf149228ec52385450c060b2a0dfcfd915c506be08e81a3853e04b63b88b4d07ba2f0c096411d888204740d182470411068e20e8b4300c2095208ec11d02ae05e60308988823b04745a48061169e24c208ecb4900c226047ec894a81e710642f4819707ea05e411b83dd06f503b675e80fb0c2644440cc819f0239)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe0128988818b00940bc408d80c224ea03dc28b0466049a012c023207a2afc011822f011a008c012853d00f62bc42a28ae2804b05c430285f1021e3b6c48d862110fa21fc72a87f50c463c54312814d004a0c24002408d9416008c09f832905fe05c404685e91d7244440628ebd084a062429e8abf0be23dbc3018a6904362a9a09fc023027e282a0bdc425095e428417340c5832e03140bd4171804640844ec40cd819a15841948fb681f30f3c0b840ed81da03e2105c01d0455049e207812683bf3d4c1d140f3838603ca013c707004d04362be810c81ef03dc1064101840a0402009c203002504de0e1824680a30d54028406183860182090c4d308e904763dd8e64811b048400b40298a8e425a011c02304e600a41ef8417201204dc514404584662a2a011c029011a10541ef81df009a078c1bc88a5137e40748048673086a082c7f680450e7e3c2c5f8825d00450236014811d082e083c1108fed06ee282c302808d213a426440285471caa2b4452f408d9dba272c04689ac8443083c08e82250c0a27641108af0844b265c50480950441083e0ef8920835f105c0078bd508b61b6435581ae841700a420a820a83f73fc455781fa84170f7c39341df80520f7c0268417201211443928d8d1ad6098413c8b528287181411d861e8283021c35882390ae617240a1402980522afa027c40b04660502014ca43009e0c6408e84070052282c88a8ae2809f248402781db041e00a42038ae30bde077c578414382860a4c63c4029957e290c107804f009a078c211802921d620f472a86230312082c57685c3046d082e8758845107641ec5458af10aa208942d6820b15a908de26c881e805300a4490420b8ab63fa20f6c3c50b6905061dd83628053013c24183f1209e05bc6b280cb0ac240cc0a09109005106d6310846d1215013e0278abe828b17bc04641438d62172464383d7046d013e0a180e3009e05140da86050856044c11188110fea082c44a81ed1239082e02781b50c0a050c071842b0446395441e8eeb0226051402683c511cd07b60da8145009e17c4302814301c610ac1118e55107a20443fa8f15014e10242248113217a0ecc48441b5841604740a2804f009a0a544714145809e10240a180e3041e181421582231caa20f422480fd0612299a027c14301c604740278145036a181421582231caa20f414788cf134217bc24741b581ba0a0446641458286038c0f686050856088c72a883d01fa051420281b4809f050c071804f03da181421582231caa20f44d4828fa1d6236209cc55f0bf61b8c5a187b10e862f545cb83f10ed204e2027c1ed00ba013a0a2c04d051e2672027c6050286038c21582231caa20f40268145080a112407e804e81cf151c0734143957e27640a1811d009a0a5408989e6852b044c2f88b0f078a27c20a1c14312410a0612f8cca841704744f34143957e083c0a1820b148509ce0268a2284172764139820b085600bc571420b881207fc0ca8a670a520c0c41f828104150a4e19888ec84ab0ee412a428f8a52299a142c321147d08463df89ca8287290c578820f13b209cc20485f10856181408790bd063620f441f891b164639543fa853d0a9605940b08623044608440538005059a2b54043833d028509ce0268a8a846328b444a8ab48433290c3fa889515c5083e08e8a0a83db04744cc41b5878a430a0cdc56f1529039e0738620826f0eec6c640c1818210f410190830bfe34dc211816f0ef20a4c20087552111047608e819b036a01fc8518136836b07d408e419b841e047608e8557157d04764ec85f103360474521880d14cd066e4ec811d0be2290c59f842703422a9208ec11d124105ae1458305015608cc150411d9d72276411685e3002e03b455f8a43154a2b8c21383b90ef5022e119819a809f0474045404d86aa013c026810b802e282a026c0d905f62764521804f14ce085c026877101b20f74207828b08622afc18185291fb22c8c41f815d104e2b8c1c085fb02d5013610b8355009e01443018a67009a17c40f689a2809b0d5406c804f042e1dc41ee805114ce01342d6810b036a2d245e18597155a271c1688ac8836b013c10b81b4821728b447781131345013610b8355009e01443018a671daa187c10c887f009a1fd4085815d11d63d6c469411b969a177460085970ee21e9c3d6863d02361cf4806411b9c4e1bbc32586bd02361e3210cc4310c063b5430f82a91112064c4238c650a5223a20f6c1b7164223520b5c231043104b61b88afa809f036417d804e80df0bec06c404f809e290a029c5d51475013e027812d00de08b40278053083a03640b585ab07ba1dc407487b30f5a1a34398873d05ea2c6a0b5c22d01b20a7c5a48f810c3e21fc6f28a0480df013c037812d845a2662037c22d009e04b46008a0f00de2812096cc01009e08b405889fd1c6e0aec4fb40b197fa0362027c41d01b2013c05883dd0ee20a7c1428b4901d21ecc76e81350da605ac302861f10fa276c85989bc8163013c20e80d901620f743b8829f050a2d2407487b3026a1b4c096816b8b561eb43ac8b1a825b044c2f886050c3e0f9c43e887f01c639543fa8895025a2bac572412d920e07b455040b181b2013c0588abe81d310743b887b50bb21ecc3d2875d055502c620e83d91811013e4ec812d059a0d5406c81c3009e) (ReplayFast.packedGroup 6 0x77c055828b081617c401a908e80ab2b4440887f5213a2762016c355059200b47f68061129e3fb402a86730da6164c353835503c602ca02ac02d1fda006c06e8417018e0d5439280550bc232f450d4055942644944d5402d882e0d54016833502fd00b620b8fed00c2031c1aa8725005a4224339875f0d8a033c02a894508160c1414580af054e20a44189055009e259a02ac0611286102c182828b04660a8c4128e5501122b4449a402d9fda0184063802d12620184038880b105601544a5830500f50156206816b128500b600d8fed01ba3b7420b83550e4a031c2ab83df201600b412f805500fa264c1dd8cce80ab0c2c20683a1100a202c3f9882b00ba151c419812900f6277c03b805504262782016d00b07be3fb4063801b15a2039440887f5005a01c40c78a65133e0c2c12483bb165d01c6890812e805b031c30283df082e0d543928fed00360bfc01682c1031e151c41680712162098a02ec08b13c500b676e808715a220443fa805d005903868478a42819f37a435380b387be02ca064c01b11b1031e00d8920816b006c48340a3885e064c2c48c68813704947f2821e813311341d04087939629944d1405d881a0eb40968a3680ab0eec16f4051880a2f9a00dc0550132024c04c805500ba021c00e809b00360ccc1968051002e105c00785fb035e1c943da80a30f3602ce80580b481470cb480580b28133015402e8087003a0f6c20b83b50bf61c943da81eb0f3a02640519007057d026604c805507b6105c02e8087003a17ec3da879d03d60ed4392832d057e1b040988214810f026402e8055003640741ef85c306660cb402882c103f6021a051c05d003a046430c80cf0ada18ea04dc055082e0174051801d0bf61ed41da8bd5200e026c049879d0f3e0afc0d6409b80aa402c803841700ba028c00e85fb0f6a0d541da8bd5047e003c04d8455035e10dc059879b016b3c9c581827a81671e1c5ac87ab0c9e1a3c2d28f2f1e69026e02a9007082e0174051801d0bf61ed41aa83b517aa08fc3ce879f057e1b0409e809b162e18646af82651b59028e02a805d203a401c20b83d30b862d641ef833306aa07ec04c8086813735c430c8d72810f170c327827b010e04f4098854d0f4e1dbc43c83508133015402e8efd030d017602a801b082e017406c8a8d1316018482885fb13b603243da8dff0ebe202441883b5148e102c11983c906cd017602a801b082e40741ef83d3034e0ccc3928a47151a08cc6ab83bb154d015655f87bb15e201540ca805d0132015400d811f1519026602a81950132017602e801c813301540ca8061016e026400d898b15ca291c07a89db005f0c4c017823307d2049a04cc055003606541058055013201760ea85c3162621dc0d48b930f161ac4849827080ab0154051805d003901560ad80b30146303c7e1801b00a2015404d8a67144626e45378303077e1e0402e8a828137299c52180b30146303c2e180551d7a3f0c1e2809b18ea0174571409b878a045441e8833105e39544cc89bd0c0a188c111834701360e442b582688167056c02e801b00a229d452a8a31156e028c607805505160c0411981271385015610080550846422433988a5210610fc05a40a380ba006c0288061131602640bd8a8d15ca076c4ed802f02b6291a04cc01b158500b61d08a3d01662b7200dc02d200e006a040c7bb157d00b604080d91516006c20b90090059020600d906f003600b40d38a8a805b006c2f18a67141600b4552401b80360382016c3bb0101006e0168efd01b2056c0168bff003600b477e81e105d23fb4030893112be24dc04c893f12ca253411983010516049a04cc3bb12aa0206218822880fb08cc4c8402d803601f404085970dba1b143668771037e2d2476e841d0c0615f455f80d907ba2f0c074802d0a7a35b412887ad0b56187443f87f50c4a05748968381069a03fc7ee8b98805b15f401685ad0afa00b406c81a3013212bc57186030a7e017c514820913cd00b651a8acd005a026453340818036276203ec07d00ba05e203ec0c70ae6045c06385710ae614f400d807d13b217c430180a30c3a0cdc6ef842120ea1b94158887f0ed21fd456a8f15014e0b1416382910c9a1a9c3a28695048602041a140c780ba056c00d89d9018e1ac40438beb1f46050430c8a43008a3572063c0c7022f16b456a40c782b6180c0518ad50a7e2b8a051c5f10c3a086443f407d8146006c0db815b02ae17ec5a186e308061ec43af89c100fa07f4404883114e625bc1e48367046628b203ec96f00fa29ca02fc5f100bd028e02e80a30ae61ac4043815b17d63e8c2b98a73145a08cc73e81408147006c0db80a302b6048c301857d0462202c3fa882b10fe187429e8099018e14fc55b40c7955628ac5388a51081e1992051c01b1385026638180c701fa3dda03ec1631381019643e887f1caa1fd4575819a8037028c2ff86730d8a045c1069051204239fc7fb8061014e057403280d9201625ac00d895512be094c4a5401b81b2006c4a4907d12a501963399089022e083482890210bfe3fdc1228e7f0846096403280a307a6026412b83df203a01f409d817d08e62eda106c0e1022f41ec03081db1311028e08b87bb01462bc208bc117157d065e10181710afa03142fd84f50c2608b488882830bd63d047ce417180ba03120a6d0850189)) (q (ReplayFast.packedGroup 6 0x154457840698026173468d855b0c7501963fa8dff13b1017e009913313b1015621b85fd082a3a047fb86d70141010e02a80290386006c00b8355030201dc021405580aa00a402ed07b00c10156015802900c2006c00b805d15da09b4578802909aa006c00b80130aa201542e6405d8b5e2afc0348af080ab222442380648057006c01585e3124100ae014801b002e004c02a802b02a2017402f8dff0fea20fc032c16d157d017e01480610036030c4ed405d80262364170890a805700a4030801b0056248202ac01b0026065c4904029805200b601689888087004c685402d80260ed40114029805a006c00b8013018a012401184670052180c76e8013018a24840d880428053006c00b802d0052012676e8013018a002449889811196017407340298026031401184670c06006c00b80490052155c00d4029802603144e18ee3156e17c401483a08093155c4854043802610a4041402d805a006c0fa8988805b004c062800915da180c263801b002e00b420280490852004c46580b9036500b602b8013009225ca00dca0b14ce015400d802d0086017c5768013018a17ec01284f501ee183c10a82ed01c603c405e801902ee4134235863a80bf17c40098025049e262202ac01b13b1010e0098170803700b4009802501b2006c0168013018a032c57680d1184d006e009801b004a2afc54580130b9e2622016ca0b008600b402f83b514ce0154521405f808600b400983b5009a008c0a5402d808641ec016404380ca017c016892114ce004c0118edd0c0a2b440a28e55139621f408986cd0592010a02fc05f00cb004c030898112aa0514465405f805a014e009907f0045012e8908998805b282c5338af112422b4472a887d0096004c11a85510be200b423380230c0a0b6c4c4402d802617342d78013131200b44ec404b9242012c533404f880a0472025c013028a2ba42638234807f10641e7803f01f20d2407581a5026501261698022808b004c0164043802606d2017c013029900b672880228013004c00e80090045006e00990510189004e021804b005a00bc0098a43003601140258b49018e03643b883dd178616dc14f8aed13b2180c08b8158808b2d3c0254013a0ea1b94009832b06d900be0178a0a805b00bc016810a805f00bc021c47d00862afa017c04f0a7a00bc2a3804501b20f745a487711786137a022c043005a006c54183b50dc601245ea80710ed21bec083402f805e1b345a481bf169e036405a829f008a2bb2027c6050086006c063804b1692036436681bf169e1dc42cb829f07ba037476e8aed01d22f0c3bb804f00a63304661873f0e7632fc3d684430b56019430e404f822e18140ac80a31379011600d804e8087012c0218c01008a415c04640458096131410b804a8087012c02283db169a165c3b88c010bb6036403983750152389c03d85c30f5a3dfc2399129008a012c2cb8c0100be036403983751c4e1dc41ed80a900f6170c3d684731efe104421a845305fe010c1fd8b4f169a176c2eb85d90c0a01fc4d489bd13a202bc217807c80ff181403f80ad0a362ebc0c480e3013501fe03f8a3a80fb2fa4848407b80860d342cb8c011c4e1dc41ed811b0f1a172423987a480e7012c02f80d9005a043453384c5169a17b46008b4f07b6046c0ce85ab03cd017e02580b10036012c0228b4f11b20364600891d0c0a00b40868a67098a03645a783db023607742d585c911e6017c489404b805a2a2a022c04b1fda0184016895b0aae011401689f0808b012c022404f95d620443fa8104808b3fb4030802d12be0b2420b8377008a078c0674045805e00b420b837714ce3fb40228a1d03ee2672022cad110221fd4532909d136500be016801b120100b60178081005900be03d802f010d00b60168af0805f031c027807b06aa01f414c81e3005e006c0228073050e311c0538469184d013e00d802f00fa01ec0308089005a282403d807d21121d7c016808b07aa2aa46e28c07009d022e14c8417005a006c3934089940e07ba03ec07d00f6021e03083b5148501f603d807706aa00bc0c08051882e014203dc02f131101de0b189d880a30d5414c82330e4a33e2017c02d0036128c5fe89d9018e155c017809514ce2b8c89088051caa2cd4505402f876a290c20b845b0d8a031c0cc8a66805b00b4028802f00ee01c40304077816e252a017c051005e41ec0bc4051805a02dc0288a4280a7006c0294051805a02dc0288355003600bc33980c10d8a031c8238abf0632282c215812a805f276403b807b00fa00bc571407d805a1c0c00d80b701ba1c2c03e407f97d2223203ec0ab059a1ef445f889f0c72331a03dc0770192014400d890b005e247203bc02d00e301245ea87690dfa04e202ec603131501465ff802c806b02ac666402d94ce00b401a83b502f100d601680c700e21b9480783b50ce617b44ec830d15c6151c89080ad073e1fd404c8a0b107e038c01a90a5154900d61dc8050805b299c5218035018e0c14145805d005a41ec33984c700c200744c086c515da02e42a380af0c0613b45fb402d80ba0a2c0638305081600d4016907b0ce63bd4030801d12da1b148538ee10a8e02bc282405d818e00d4100801b20f617fc844876900ee0174505407794ca2b8a038c02d157d01768419067114a01fc0b7809e806b290c4ec80c7005a) (ReplayFast.packedGroup 6 0x21a4014404f838a341a026d0130009012e1e583c3152901262b48004808b073402281c503a634a2022cc55039230f2021c385000900fe280803f0966126c64b403f9922129c715400ba06211c472e800a8077176c6e140358c1a4042018ca1f030500be50f901719a900b662c8cc502223382015ccfb187a074467a402996aa2bfc0e28b6c804f147c2f5402589ba3bb2001c0030fe1008e001898c803b0f2c1e18902803717dc22e40178a561642009c50f1f59003e0018a8e8013000c49240078ea615ea002caef0007005c1168013000601345d380130006013436680070be2000c06c801b0c06004c012804d002e0dd40028a0511c6283c4ff839500d5001600385f10006036400d8013004a013400b8375000a002402a890a8013000c06c8013004a044c49380311239001e00180d90036180c009804d000e005c4cc8005137a2bac72a887d0d9a2e9c10889dc800b040401f40039516001c00b8013000a10d420b8003004a0314066832d0bf63fb422987b50e4a06043ce8009001e058c6868d0f04ee347a007c01313ae373c4d14009802625146e789868007001420b8007002e004c0078023005a119c39280031fda03cc197800901ba251c01a80288007001420b8003001e008c01684672016001c0c080b9003a17ec22d87b50d8a1d7c0138dff02c62024418836500a2289a014c181118205d413f4027881a17c45788a43119602ac0ec4023801e000c0038013004e008c5ea8467047e1f4c4d140278b5e24b2011c061001224ba007c049000b000c00b8013000a009406280cd001e012c20689891bfe1fd455f883f078e11840ca81471451003e00980c50bf6005c066804b0be200ec6ff87f5107e2afc0e78c95032a06ac00981f0800b005c009800f0096103400291331bfe119c3fa8027107e00bc11689fe800b003c02585f10026001400d846712e6232c27f8028800b003c0258005004500a6587894a8047005c1168a0a800b17c400b8013000a008c05b892100ca2afa007c0130096003c8998aed2152282c013c01304822afa007c00f002e009c116893a804f005c0d08a0a801f012c0098abf02262482002c01312e6044c4654003800a003c0098027018a005c2fd80290be200ac6ff88090fea20c441f887f0c3e180402180df06ca11840c4875f008a105c72387b91f021b143748003044d01161d389fe808703b44fa402b804e00140098025002e24ec0cb90df131500a600980c50bf6001c0148016800b003c0138605002600940878017059a00ac2f8840d0286187c0b1816502c221fc12587f521960aa400283a08057005c00980c5019a18140ff8025000e24c44de89a9068e0ef480c8dc5085e062c20585d11026205c1f585a7106a0a244e1838f086a0cb481d400f8056009c00980c50bf6005c066840d0be200ec6ff81630fea050c41f887f0c3e011486389e704d603f40218a0f009e003c4fc404f878e0c6c2254045802603140d58f808077004c09f402b800e005c013802b21a2270a015c00702a2005c00980c5019a26a420585fb032a277418d8f23005303b44cc4027800e004c0a88027080a00a4022801b08ce00ec02787f5107e1184015896a8077001c00b822d00750116202800702a2004c3018aa5084e1432014c027080a001c0a880130052006c2338aed215200ec02787f510fe187c3028f7d1276279c1e38b0e8077004c46c89a904ce2662014c027000e054400986031242187c4448847005200b40778930805b004c89989888053004c4908027008a005c011802d0226282c01d83c5005100b6009802308422d0c00381ed13b9009e0038151008a005c009802d08ce01747f680530fea21fc30f85cd0c0a13d402f8551001e2bd40138a0e80bf13d400b892311c6009c007405d800e004c4e1890b1462426c00b822d1c6d014e022802d0096013e233801b000e05446ff80e11195012e00389d8805b001c02f802c8093105c00b84350026008c1938456808b001c76e801300c2005c02480230036180c490861f1112211c0228abf08c22a9405b800700260184024801b12423b74301861f10fe1fd455f804f0096068400b404f802610ac089804f13b901160038edd00260184024801b0c06187c43f87f5008a155c025c04b140901160098061000e01240118017064e3b7400d86030c3e21fc3fa887d1caa2bac0228dd7137901168908ae280871c1c0cf402f80262d5c015c137002602fc483402995e216d44904007800e01740148071000e018400985108053001c03090851241001e4c4802f002e004c01180070052394450240298026008c83f802f002e004c0118007003617bc30180290a8e188402189ff1112211c507832500de27c4202802b04b500be0228029098e014c009802f0036008c00b802b00ca117c00980fb02be29ba032c42b0c06004c202804f04aa2aa2015c5ff0026008c13a802a80ab004c55b8a9b0a8e057a021c0130706008a017c0130046005c1c18abe805300bc4658013004600a422f89008053005c0098023000e02dc81c80d5005100ae08185ff051a107c100843902023acc631816917ba0934084806c8053004c48588e3124e052448e84050bde0a1200dc01300460094233401794ce010c01480611fda00ac014804300c2006c00b83550386043c02a80770302019443f806900e3))) (q (q (ReplayFast.packedGroup 6 0x1e7c030401f80b202ac016801f1f5a040c07280a500c601da00fc0d1005a01740358e9f184e000c00f8080811b039407f40039312328400180c2803f00ec06a801f0a3a3cb40584081805a3a7c026805d00d6034403ec0f900a901de01e850b08ea4314322802080ab2624036805518a501660168059007601da034c0b10a2601a203bc0e50a6101ae7ba807702ce106c03540758bd63e7c03a87a480f70314082807b1a2901662618f33030a0644078858f00b10176073805d005a03440de84712062033a02ec02d007a3eb423a86450b1e039c02e851501c601f202ec20300f900b60268ef9007e1654799858f0f9a16740e0805d00ca01b4016407d81a206ea03cc101015e028c03d8d4280df32146418089191101a679680e301bd014e398805280ab34040e88d868027004c02a8069010201e403780d500aa3eba03cc03d1fc101be009805501023b04034c055002601a464c8c9d01123292034c06900f6022c71e40699c86025471c40558026316402a80688087036c07587c30082143c28481210bd61914021815301d215ea034cd9d012a36ca02ac04f0026023a027c66701c211ba023c0db01d617ac2c7864508dd010e020815311463cda009cc5900be0394009806f1312034406e401380260124490401398b2004c04e8da6802f0354070904a80272e740098043002e03840678519007a011c7f0804e808f038428c84f501aa16440694017973a015428f8d95055e011c0798ec1002e1e8a023ceab008d015603480431c6202340098e351e62351c068898903961e8402a40699d5601a4023c7cd0192011a034c043002612440348fc90f8602cc7608d1d038a353a034cec1009f026472140438026324c652866708de199c067803d08e9004e0348c93009e328c03c8c9d0026329c07082ae802f03842ce87c3002d004e0278ca300f232740708eab18d6013c6518079193a010c3508b9d002611c43e1846f1856003461d864106be032c0538047124e2ba45488f1f1ab64472027c07d0b2a042c3e1804f0165042e03e858d173a017203ec6a1173a034c3e68eab008d01a66ca806900fa042c7ba827d1bcd042e5ce80b30216163402e410b973a02cc069c0cf00ba00f423a86450c82034c2bd40b381662622084c0db01d63ccc28f8020818b031461b4107809a3d1a082c095011230da081c0d51f59020e6828cff010633f2014c029131104066218c3f0136311201cc0e500be0372002c039000903fe8088004816302c4002405780ae0012038c071000903f6816800480bb0174002405380a6001201ac035000900c60188004807700ec002401b8036001207dc345000902960528004803f007c00240f98e26001207bcffd000903d65da800481e72b7c00240f18e560012077d02f000903b674b800481d7189c00240e98b7a0012073c5bb00090396305800481c7183400240e18aba001206fc63100090376317800481b718a400240d98bf2001206ac5f5000903462e380048133026472440cf8a5e0012066c5c50009032e2b38004813f222c002405183ae0012007c00f00a101b604f806d12390326757800d1bb5031e0878065018e01160228004818f17fc20a87b5000a260c80a809280db01b404f8926805f31343d08c54801300247fe8173005d003e1e5800e81030204063409f813e028457440399fd600e42b4855d09b5031e7188e39010e3272040c0c70102022c64940c79c5a027464c40c59872022461a40c39a02341403d8c308173030c05c809d01363222061ce13190a028c70d40b9990201ec70a40af9a9202746a240a98f42087202ac0551c39023e62c8d95010e3672046c09d013238ca02acc8b013a385a016c0b918a5000e0e18181011e374487d846f0c82000c016808d00ca0152046c06d011a39a464f408d8152071404a808d0e3e35347208fc91c75023671f8e391f92352a016c00321f63eb46e88ec1011e01a40574003a1f63b040618c5708de19c40e18003005a374431487b0805b030c87d8fad1ba2070c00185690ace05d402a808d0a4a149c016870d18b5023687d8c55011a3142061c1c3000601bc2b48174815f02bc65240a983a602a403e80991a263b0468c40c19b0a360c0418d88817f3b443d240bd9b0a361c0458c4c801f01444b0800e817336940518d90816f02dc6278c570106314205acfb5016902de05b8d93010e366a05bc0950146363a05ac7cd076102ce2e18184804f148c01340b18b8a40c2057cc9b0a0630a2056cf2d01ae06e2055c6951ee502a625b8ad4814f1a8c56a40a389722b52050c54315a9027e2a78ad4813b12cc56a409b89622b5204cc4bd15a902562568ad4811b12a456a408b894e2b52044c4a515a9021e2508ad48107127c56a408189362b5203fc47b15a901f62608ad480f712fc56a407989762b52035c34900d501de0f2814e80eb166c1f740258cce0092039ca1f000901c631486271f31015e02b80db20aa06ea037c07515a90116389809c802f07cc02240078a5a005c003406d8a822b52035c3d11f7d01a603c8ad4807f13ac01f8ad4808b01144c4402399f607e4015400f878629b2001c0230006003a032d08100090186458800480bf17dc002405d8bea13d469940559522058c4eb40538ace3c24456405189ca25844ab403f807e14045c78c8c809f34ac0278c588053) (ReplayFast.packedGroup 5 0x34946938087012230f2004c00f00060334004801d016e1e6c00b400f8042034406680031312002400e80b70f3600140738aed00ba074462e8c51189e01fc065879500021d3c1ae8f8f11563aa41ff865d01a226243cd80cd0796003c55e80130d8e0d6a010c0cd0006002400e80b70b56360c6c28087005d007606880cd00170124048400981a203340738009009a07a401a8f2c8013013400480cd000600fc3cd80d10016015400bc0d100e642240c0400f8cc61acc0778e268017000c029803e8013000c01f879b00c1001e02580a10039000e00380cd01ce034400180430012002c070898921f6008a005c0db01d63cb423a84710c8a142401040098006036c0758007019a039c004843b0f9e22dc005800f0a1201d2007c521008d002e066804e8013000c066804f01a20334001804901d60024003804301ce002c0de80231311002e06680e708ea397409a87a4801300dc02d40038006033411e4003801203347ba800501a2005c01d80030f361e540128fe11d823d3c05480bd007a035400780df0a3a177c7c980ba80070344066800b006e010407c8002802f034402680cd001600dc020807c8017033407c8470800f001c1f98203019a039c06880171e5a002a00bc3f307f20ff41d7879101f9002606680e701a21f3400483fd07f221a41d580068013039c06681850012003481880d28013039c066818501aa125c7ea86490c8203c4167852c800f03347ba80d10f320fcc1fe837b000a003c5c84005819a039c016800501ea061406a8f451cba3f5400880f11d32001a002c017009a015c0048005019a011403c4017805a019402680570012001406880e7131203340338eaf002e01445fa4017809a03dc67b801700d90116049804d00ae002400280d11312033407a80730f3602e40e381cb008a33dc619809b18710116032818113060112016c04d00ae00140168063007d00b601680638f3603d2016c0cd1eea013402b8009000a03440738989005a010479f84750f4a018c82a813480c7060477b841116a1005e0068fe1009a03ec078801701ae39dc38d4057819a0344048400981a20334004804d012100260688057000a0334073803b00ca0024026818100aa035406f80e30376402420980ad01da01a428e405d99fa33fc0438c30800b105c00280e701a2115480484370375002607380d120ae0acc0dd400580920344066809101a2262404980490046017406380091306001202ec0d11312008c039818080b321a4084402d805a016467b81c503a2022c69e4059805a01bc67b81c7188a0224620401f81ce007a016c0c500f6345c0458d18803f03440168069003e)) (q (ReplayFast.packedGroup 4 0x43cf80ef000a032c00185250a4e033407387cd01b60124000879f03d603d41f683f1223d001606580e1000600043cf80cd01ce001400a849701de389c0304005819a036c00180d101ce000408380eb000a001c01389e9092a006c07380cd01d6036c001800501c203440008107000e009c2bd864b0c8a032c3cf86ef00c1001e1038201040a00a45fa8018800b032c28f80e10092004400689e9092e17ac32086471b8e021437740038092033400087a100ae02dc3cf809700c1000607c805f000a000c00080d101ce027c4c48aed031a149c6768a0a800b0334068800100b23cc400f4003800203444c480cd01ce000c7e98eaf000a00241008bf50055001606680e700021f343ca83b11d5e3f4c0688989000a036406d8bf5009a33ec0038cf68013000c07280df000203340738fd301a22624011851f019605540384003800203444c48003019a002403c802316da036c07580e70a3e009c038815320ba02fa004c0cd01a2002c066800101ce02d47da80090f9a003c69f809b1a81003e066800f013634ec6a8838b1549003e6a4826f1a7100260018d248003023402480d11312000c0668009000202dc06081c70106335c0198015006100060738aed01a22624004879b0f2a00042c38d85038e005c67f40098092002400180cd01a2) (ReplayFast.packedGroup 0 0x39011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27657 : (runProg 6 (evenMask 217) (s27657,get4 s27657 0) p27657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h42 h63 h80 h103 h106 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4669 u42 42) u63 63) u106 106) u127 127)
  have u81 := (R (R (R (R Z4670 u42 42) u63 63) u106 106) u127 127)
  have u33 := (R (R (R (R Z4671 u42 42) u63 63) u106 106) u127 127)
  have u97 := (R (R (R (R Z4672 u42 42) u63 63) u106 106) u127 127)
  have good : Claims4 f s27657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5271,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6570,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2382,Z7612,Z2382,Z2382⟩⟩,⟨⟨Z178,Z3760,Z178,Z178⟩,⟨(R u20 Z1007 20),Z5621,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6829,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u103 Z341 103),(R (R Z4837 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u20 Z1202 20),Z5974,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1937,(R (R Z7194 u16 16) u80 80),Z1937,Z1937⟩,Z2820⟩,⟨⟨(R Z508 u106 106),(R (R Z5028 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1357,Z6278,Z1357,Z1357⟩,⟨Z2197,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2197,Z2197⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z5439,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6714,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2459 u16 16),Z7712,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1116,(R (R Z5679 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1822,Z6863,Z1822,Z1822⟩,Z2628⟩,⟨⟨Z369,(R (R (R (R Z4888 u42 42) u63 63) u106 106) u127 127),Z369,Z369⟩,⟨(R u20 Z1219 20),Z6046,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2007 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2852⟩,⟨⟨Z544,Z5093,Z544,Z544⟩,⟨Z1400,(R (R Z6338 u16 16) u80 80),Z1400,Z1400⟩,⟨Z2237,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2237,Z2237⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5490 u42 42) u106 106),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1606,Z6770,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z7802 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z4736,Z282,Z282⟩,⟨Z1142,Z5739,Z1142,Z1142⟩,⟨Z1838,(R (R Z6935 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z401 u80 80),Z4955,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1251,Z6114,Z1251,Z1251⟩,⟨Z2042,Z7347,Z2042,Z2042⟩,Z2885⟩,⟨⟨Z564,(R (R Z5141 u42 42) u106 106),Z564,Z564⟩,⟨Z1419,Z6414,Z1419,Z1419⟩,⟨Z2277,Z7490,Z2277,Z2277⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z991 20),(R (R Z5558 u63 63) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u49 Z2532 49)⟩,⟨⟨Z299,(R (R Z4777 u42 42) u106 106),Z299,Z299⟩,⟨Z1181,(R (R Z5798 u42 42) u106 106),Z1181,Z1181⟩,⟨Z1862,(R (R Z7077 u16 16) u80 80),Z1862,Z1862⟩,Z2773⟩,⟨⟨Z465,Z4991,Z465,Z465⟩,⟨Z1328,Z6198,Z1328,Z1328⟩,⟨(R u103 Z2060 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R (R Z2967 u42 42) u60 60) u62 62)⟩,⟨⟨Z593,Z5212,Z593,Z593⟩,⟨(R Z1460 u84 84),(R Z6490 u128 128),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),Z7532,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z671,(R (R Z5294 u42 42) u106 106),Z671,Z671⟩,⟨(R u29 Z1503 29),Z6602,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z7637,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3764,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,(R (R Z5634 u42 42) u106 106),Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z6833,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u103 Z345 103),Z4855,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1206 20),Z5990,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1951,(R (R Z7200 u16 16) u80 80),Z1951,Z1951⟩,(R Z2835 u127 127)⟩,⟨⟨Z512,(R (R (R (R Z5041 u42 42) u63 63) u106 106) u127 127),Z512,Z512⟩,⟨Z1368,(R (R Z6294 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2212,(R (R Z7438 u16 16) u80 80),Z2212,Z2212⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),(R (R Z5453 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z6725,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2472,Z7733,Z2472,Z2472⟩⟩,⟨⟨Z255,Z3847,Z255,Z255⟩,⟨Z1121,(R (R Z5704 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1826,Z6889,Z1826,Z1826⟩,Z2660⟩,⟨⟨(R Z379 u16 16),Z4908,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1230,Z6062,Z1230,Z1230⟩,⟨(R u103 Z2013 103),(R (R Z7300 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2859⟩,⟨⟨Z548,(R (R Z5101 u63 63) u127 127),Z548,Z548⟩,⟨Z1406,Z6354,Z1406,Z1406⟩,⟨Z2241,(R (R Z7466 u16 16) u80 80),Z2241,Z2241⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z941 20),(R (R Z5505 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1630 u16 16),(R (R Z6780 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2512 113),Z7818,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z287,Z4745,Z287,Z287⟩,⟨Z1146,(R (R Z5754 u42 42) u106 106),Z1146,Z1146⟩,⟨Z1850,(R (R Z6944 u16 16) u80 80),Z1850,Z1850⟩,Z2750⟩,⟨⟨(R Z405 u80 80),Z4962,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),Z6130,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z7371,Z2046,Z2046⟩,(R Z2890 u128 128)⟩,⟨⟨Z569,(R (R Z5156 u63 63) u127 127),Z569,Z569⟩,⟨(R u20 Z1427 20),Z6434,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2288 124),Z7496,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z995 20),(R (R Z5576 u63 63) u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1750,Z6800,Z1750,Z1750⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z323 u39 39),Z4801,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1187,(R (R Z5813 u63 63) u127 127),Z1187,Z1187⟩,⟨Z1866,Z7084,Z1866,Z1866⟩,(R u126 Z2777 126)⟩,⟨⟨(R Z482 u42 42),Z4996,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1335,Z6222,Z1335,Z1335⟩,⟨(R u103 Z2065 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z600,Z5224,Z600,Z600⟩,⟨(R u29 Z1474 29),Z6506,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z7552,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),Z5420,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),Z6630,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z7681 u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3794,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1077 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z6842,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2605 113)⟩,⟨⟨Z354,Z4862,Z354,Z354⟩,⟨Z1211,Z6006,Z1211,Z1211⟩,⟨Z1966,Z7240,Z1966,Z1966⟩,Z2843⟩,⟨⟨Z524,Z5058,Z524,Z524⟩,⟨Z1382,(R (R Z6306 u16 16) u80 80),Z1382,Z1382⟩,⟨Z2220,(R (R Z7445 u16 16) u80 80),Z2220,Z2220⟩,(R u124 Z3081 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,(R (R Z5463 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1567 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7743,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z264,Z3855,Z264,Z264⟩,⟨Z1131,Z5713,Z1131,Z1131⟩,⟨Z1830,Z6907,Z1830,Z1830⟩,(R u124 Z2671 124)⟩,⟨⟨Z385,(R (R Z4920 u63 63) u127 127),Z385,Z385⟩,⟨Z1237,Z6078,Z1237,Z1237⟩,⟨(R u103 Z2024 103),Z7310,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2867⟩,⟨⟨Z556,(R (R Z5114 u63 63) u127 127),Z556,Z556⟩,⟨Z1410,Z6374,Z1410,Z1410⟩,⟨Z2260,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2260,Z2260⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,Z5532,Z981,Z981⟩,⟨(R Z1653 u80 80),(R (R Z6784 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2523 49)⟩,⟨⟨Z291,Z4754,Z291,Z291⟩,⟨Z1155,(R (R Z5769 u42 42) u106 106),Z1155,Z1155⟩,⟨Z1854,Z6949,Z1854,Z1854⟩,(R Z2760 u62 62)⟩,⟨⟨(R u65 Z440 65),Z4973,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z6158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,Z7386,Z2050,Z2050⟩,(R u113 Z2921 113)⟩,⟨⟨Z579,(R (R Z5164 u63 63) u127 127),Z579,Z579⟩,⟨(R u124 Z1443 124),Z6454,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2300 45),Z7516,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3335⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u20 Z999 20),Z5598,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6810,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u103 Z330 103),Z4807,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,(R (R (R (R Z5849 u42 42) u63 63) u106 106) u127 127),Z1193,Z1193⟩,⟨Z1870,Z7107,Z1870,Z1870⟩,Z2787⟩,⟨⟨Z488,Z5006,Z488,Z488⟩,⟨Z1344,Z6242,Z1344,Z1344⟩,⟨Z2072,(R (R Z7415 u16 16) u80 80),Z2072,Z2072⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z611,(R (R Z5246 u63 63) u127 127),Z611,Z611⟩,⟨(R u93 Z1486 93),(R Z6530 u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z7567,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3467,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z720 u80 80),Z5427,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z6666,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2452,(R Z7696 u128 128),Z2452,Z2452⟩⟩,⟨⟨(R u1 Z207 1),Z3811,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,Z5657,Z1095,Z1095⟩,⟨Z1818,Z6851,Z1818,Z1818⟩,(R u113 Z2615 113)⟩,⟨⟨Z360,Z4870,Z360,Z360⟩,⟨Z1215,(R Z6026 u128 128),Z1215,Z1215⟩,⟨Z1971,Z7266,Z1971,Z1971⟩,Z2848⟩,⟨⟨Z539,(R (R Z5072 u63 63) u127 127),Z539,Z539⟩,⟨Z1391,(R (R Z6322 u16 16) u80 80),Z1391,Z1391⟩,⟨Z2230,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2230,Z2230⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z5475,Z927,Z927⟩,⟨(R u93 Z1590 93),Z6758,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),Z7771,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1137,(R (R Z5732 u42 42) u106 106),Z1137,Z1137⟩,⟨Z1834,(R (R Z6917 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2708 113)⟩,⟨⟨Z392,Z4931,Z392,Z392⟩,⟨Z1247,(R Z6098 u128 128),Z1247,Z1247⟩,⟨(R u103 Z2028 103),Z7324,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2873⟩,⟨⟨Z560,(R (R Z5126 u63 63) u127 127),Z560,Z560⟩,⟨Z1414,(R Z6398 u128 128),Z1414,Z1414⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z7481 u16 16) u80 80),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5538,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6788 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u49 Z2527 49)⟩,⟨⟨Z295,(R (R Z4767 u63 63) u127 127),Z295,Z295⟩,⟨Z1175,Z5775,Z1175,Z1175⟩,⟨Z1858,Z6974,Z1858,Z1858⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z452 65),Z4982,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1321,Z6182,Z1321,Z1321⟩,⟨(R Z2055 u39 39),(R (R Z7401 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z5177 u42 42) u63 63) u106 106) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1451,Z6470,Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z7524,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3733,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1003 20),(R (R Z5610 u42 42) u106 106),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,(R u49 Z2576 49)⟩,⟨⟨Z334,Z4822,Z334,Z334⟩,⟨Z1198,Z5958,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7188 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z499,Z5015,Z499,Z499⟩,⟨Z1353,Z6258,Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R Z616 u80 80),(R (R Z5261 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),Z6546,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z7580,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5276 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z6574,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z7618,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z180,Z3761,Z180,Z180⟩,⟨(R u20 Z1008 20),(R (R Z5624 u63 63) u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1789 u33 33),Z6830,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u103 Z342 103),Z4838,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1203,Z5978,Z1203,Z1203⟩,⟨Z1940,(R (R Z7195 u16 16) u80 80),Z1940,Z1940⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z509 u106 106),(R (R Z5036 u42 42) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1358,Z6282,Z1358,Z1358⟩,⟨Z2198,(R (R Z7434 u16 16) u80 80),Z2198,Z2198⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),(R (R Z5442 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6716 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2460 u16 16),(R Z7722 u128 128),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1117,(R (R Z5689 u42 42) u106 106),Z1117,Z1117⟩,⟨Z1823,Z6864,Z1823,Z1823⟩,(R u20 Z2647 20)⟩,⟨⟨Z372,(R (R Z4893 u63 63) u127 127),Z372,Z372⟩,⟨(R u20 Z1220 20),Z6050,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2008 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2853⟩,⟨⟨Z545,(R (R Z5095 u42 42) u106 106),Z545,Z545⟩,⟨Z1401,(R (R Z6342 u16 16) u80 80),Z1401,Z1401⟩,⟨Z2238,(R (R Z7461 u16 16) u80 80),Z2238,Z2238⟩,(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5493 u42 42) u63 63) u106 106) u127 127),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1624,Z6771,Z1624,Z1624⟩,⟨(R u113 Z2507 113),Z7803,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z284,Z4740,Z284,Z284⟩,⟨Z1143,(R (R Z5742 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1846,(R (R Z6938 u16 16) u80 80),Z1846,Z1846⟩,(R Z2731 u125 125)⟩,⟨⟨Z402,Z4957,Z402,Z402⟩,⟨(R Z1252 u84 84),Z6118,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2043,Z7354,Z2043,Z2043⟩,(R Z2887 u128 128)⟩,⟨⟨Z565,(R (R Z5147 u63 63) u127 127),Z565,Z565⟩,⟨(R u20 Z1421 20),Z6418,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 Z2278 124),Z7491,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z992 20),(R (R Z5566 u42 42) u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1735 u33 33),Z6793,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2549 113)⟩,⟨⟨Z300,(R (R Z4783 u63 63) u127 127),Z300,Z300⟩,⟨Z1182,(R (R (R (R Z5801 u42 42) u63 63) u106 106) u127 127),Z1182,Z1182⟩,⟨Z1863,(R (R Z7080 u16 16) u80 80),Z1863,Z1863⟩,(R u126 Z2774 126)⟩,⟨⟨Z471,Z4992,Z471,Z471⟩,⟨Z1329,Z6206,Z1329,Z1329⟩,⟨(R u103 Z2062 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R (R Z2969 u42 42) u60 60) u62 62)⟩,⟨⟨Z594,Z5213,Z594,Z594⟩,⟨(R u29 Z1468 29),Z6494,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z7533,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3455,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z692 u16 16),(R (R (R (R Z5297 u42 42) u63 63) u106 106) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z6606,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7642 u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z189,Z3767,Z189,Z189⟩,⟨(R u29 Z1044 29),(R (R (R (R Z5637 u42 42) u63 63) u106 106) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z6834,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u103 Z346 103),(R (R Z4858 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z1207 20),Z5994,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1957,(R (R (R Z7201 u16 16) u80 80) u128 128),Z1957,Z1957⟩,Z2840⟩,⟨⟨Z518,(R (R Z5046 u63 63) u127 127),Z518,Z518⟩,⟨Z1369,(R (R Z6295 u16 16) u80 80),Z1369,Z1369⟩,⟨Z2214,(R (R Z7442 u16 16) u80 80),Z2214,Z2214⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z5454,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z6726,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u128 128),Z7735,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z261,Z3848,Z261,Z261⟩,⟨Z1122,Z5708,Z1122,Z1122⟩,⟨Z1827,Z6893,Z1827,Z1827⟩,(R u124 Z2662 124)⟩,⟨⟨Z380,Z4911,Z380,Z380⟩,⟨Z1231,Z6066,Z1231,Z1231⟩,⟨(R u103 Z2016 103),(R (R Z7302 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2860⟩,⟨⟨Z550,Z5106,Z550,Z550⟩,⟨Z1407,Z6358,Z1407,Z1407⟩,⟨Z2242,(R (R (R Z7467 u16 16) u80 80) u128 128),Z2242,Z2242⟩,(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z962 u17 17),(R (R Z5514 u42 42) u106 106),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1631 u16 16),(R (R Z6781 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2515 113)⟩,⟨⟨Z288,(R (R Z4750 u63 63) u127 127),Z288,Z288⟩,⟨Z1147,Z5757,Z1147,Z1147⟩,⟨Z1851,(R (R (R Z6945 u16 16) u80 80) u128 128),Z1851,Z1851⟩,Z2757⟩,⟨⟨Z406,(R (R Z4965 u63 63) u127 127),Z406,Z406⟩,⟨(R u93 Z1286 93),Z6142,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z7372,Z2047,Z2047⟩,(R Z2891 u128 128)⟩,⟨⟨Z573,(R (R Z5158 u42 42) u106 106),Z573,Z573⟩,⟨(R u20 Z1430 20),Z6442,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2290 u106 106),(R Z7500 u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z996 20),(R (R Z5583 u63 63) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1751,Z6801,Z1751,Z1751⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z325 u39 39),Z4802,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1190,(R (R Z5838 u42 42) u106 106),Z1190,Z1190⟩,⟨Z1867,Z7085,Z1867,Z1867⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z483 u42 42),(R (R Z5001 u63 63) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1341,Z6226,Z1341,Z1341⟩,⟨(R u103 Z2066 103),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z601,(R (R Z5234 u63 63) u127 127),Z601,Z601⟩,⟨(R u29 Z1483 29),Z6510,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7553,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z714,Z5422,Z714,Z714⟩,⟨(R u93 Z1528 93),Z6638,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7689,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3795,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1082 93),Z5653,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),Z6843,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2612 113)⟩,⟨⟨Z356,Z4864,Z356,Z356⟩,⟨(R u20 Z1212 20),Z6014,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1967,Z7249,Z1967,Z1967⟩,Z2844⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨Z1383,(R (R Z6310 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2223,(R (R Z7447 u16 16) u80 80),Z2223,Z2223⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z894 20),Z5464,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1580 93),Z6754,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z7749,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3856,Z267,Z267⟩,⟨Z1132,(R (R Z5716 u63 63) u127 127),Z1132,Z1132⟩,⟨Z1831,Z6908,Z1831,Z1831⟩,(R Z2677 u84 84)⟩,⟨⟨Z386,Z4927,Z386,Z386⟩,⟨Z1241,Z6086,Z1241,Z1241⟩,⟨(R u103 Z2025 103),Z7314,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2869⟩,⟨⟨Z557,Z5118,Z557,Z557⟩,⟨Z1411,Z6378,Z1411,Z1411⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z7474 u16 16) u80 80),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,Z5533,Z982,Z982⟩,⟨(R Z1654 u128 128),(R (R Z6785 u16 16) u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u49 Z2524 49)⟩,⟨⟨Z292,Z4757,Z292,Z292⟩,⟨Z1158,(R (R Z5770 u42 42) u106 106),Z1158,Z1158⟩,⟨Z1855,Z6952,Z1855,Z1855⟩,(R u126 Z2762 126)⟩,⟨⟨(R u65 Z441 65),Z4975,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1304 u81 81),Z6170,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2051 u39 39),(R (R Z7398 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z580,(R (R Z5172 u42 42) u106 106),Z580,Z580⟩,⟨Z1445,Z6458,Z1445,Z1445⟩,⟨(R u45 Z2303 45),Z7517,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3726,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1000 20),(R (R Z5601 u42 42) u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1761 u97 97),Z6811,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2557 113)⟩,⟨⟨Z331,Z4809,Z331,Z331⟩,⟨Z1195,Z5853,Z1195,Z1195⟩,⟨Z1871,Z7110,Z1871,Z1871⟩,(R Z2810 u39 39)⟩,⟨⟨Z491,(R (R Z5011 u63 63) u127 127),Z491,Z491⟩,⟨Z1347,Z6246,Z1347,Z1347⟩,⟨Z2075,(R (R Z7416 u16 16) u80 80),Z2075,Z2075⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z613 u80 80),Z5248,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),Z6534,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z7570,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨(R Z721 u80 80),(R (R Z5430 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z6694,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2456,Z7706,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R Z5662 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1819,Z6857,Z1819,Z1819⟩,(R u113 Z2616 113)⟩,⟨⟨Z363,Z4872,Z363,Z363⟩,⟨Z1216,Z6034,Z1216,Z1216⟩,⟨Z1972,(R Z7271 u128 128),Z1972,Z1972⟩,Z2849⟩,⟨⟨Z541,Z5088,Z541,Z541⟩,⟨Z1394,(R (R Z6326 u16 16) u80 80),Z1394,Z1394⟩,⟨Z2231,(R (R Z7455 u16 16) u80 80),Z2231,Z2231⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R (R Z5480 u63 63) u127 127),Z928,Z928⟩,⟨(R u93 Z1591 93),Z6759,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R Z7775 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨Z1138,(R (R Z5733 u42 42) u106 106),Z1138,Z1138⟩,⟨Z1835,Z6918,Z1835,Z1835⟩,(R u113 Z2713 113)⟩,⟨⟨Z395,(R (R Z4936 u63 63) u127 127),Z395,Z395⟩,⟨(R Z1248 u84 84),Z6102,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2029 103),Z7326,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2878⟩,⟨⟨Z561,Z5127,Z561,Z561⟩,⟨(R u20 Z1415 20),Z6402,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 Z2274 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5541 u63 63) u127 127),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6789 u16 16) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u49 Z2528 49)⟩,⟨⟨Z296,Z4770,Z296,Z296⟩,⟨Z1177,(R (R Z5785 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1859,(R Z6991 u128 128),Z1859,Z1859⟩,(R u126 Z2769 126)⟩,⟨⟨Z455,(R (R Z4984 u42 42) u106 106),Z455,Z455⟩,⟨Z1322,Z6186,Z1322,Z1322⟩,⟨(R u103 Z2057 103),(R (R Z7402 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z588 u16 16),(R (R Z5182 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1452 124),Z6478,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),Z7525,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨(R u20 Z1004 20),Z5611,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1773,Z6821,Z1773,Z1773⟩,(R u49 Z2577 49)⟩,⟨⟨(R u103 Z335 103),(R (R Z4825 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1199,Z5962,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨Z502,(R (R Z5020 u63 63) u127 127),Z502,Z502⟩,⟨Z1354,Z6262,Z1354,Z1354⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7426 u16 16) u80 80),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R Z617 u80 80),Z5262,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),Z6554,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7582,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5284 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z6578,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z7622 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z182,Z3762,Z182,Z182⟩,⟨(R u20 Z1009 20),(R (R Z5632 u42 42) u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6831,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u49 Z2589 49)⟩,⟨⟨Z343,Z4845,Z343,Z343⟩,⟨Z1204,Z5982,Z1204,Z1204⟩,⟨Z1943,(R (R Z7196 u16 16) u80 80),Z1943,Z1943⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z510 u106 106),(R (R Z5037 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1359,Z6286,Z1359,Z1359⟩,⟨Z2199,(R (R Z7435 u16 16) u80 80),Z2199,Z2199⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,Z5443,Z767,Z767⟩,⟨Z1553,Z6719,Z1553,Z1553⟩,⟨(R Z2461 u16 16),(R Z7726 u128 128),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1118,(R (R (R (R Z5692 u42 42) u63 63) u106 106) u127 127),Z1118,Z1118⟩,⟨Z1824,Z6869,Z1824,Z1824⟩,(R Z2649 u60 60)⟩,⟨⟨(R Z377 u16 16),(R (R Z4897 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1221,Z6054,Z1221,Z1221⟩,⟨(R u103 Z2009 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2854⟩,⟨⟨Z546,Z5096,Z546,Z546⟩,⟨Z1403,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1403,Z1403⟩,⟨Z2239,(R (R Z7462 u16 16) u80 80),Z2239,Z2239⟩,(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨(R Z934 u81 81),Z5495,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1627 u16 16),Z6773,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),(R Z7811 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z4741,Z285,Z285⟩,⟨Z1144,Z5743,Z1144,Z1144⟩,⟨Z1847,(R (R Z6941 u16 16) u80 80),Z1847,Z1847⟩,Z2734⟩,⟨⟨(R Z403 u80 80),(R (R Z4959 u42 42) u106 106),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1253 u84 84),Z6122,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2044,Z7356,Z2044,Z2044⟩,(R Z2888 u128 128)⟩,⟨⟨Z567,Z5148,Z567,Z567⟩,⟨(R u20 Z1424 20),Z6422,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2285 124),Z7494,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z993 20),(R (R Z5568 u42 42) u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6795,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u113 Z2550 113)⟩,⟨⟨Z308,Z4799,Z308,Z308⟩,⟨Z1184,(R (R Z5806 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1864,Z7082,Z1864,Z1864⟩,(R u126 Z2775 126)⟩,⟨⟨Z476,Z4993,Z476,Z476⟩,⟨Z1330,Z6210,Z1330,Z1330⟩,⟨(R u103 Z2063 103),(R (R Z7407 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨Z595,Z5218,Z595,Z595⟩,⟨(R u29 Z1469 29),Z6498,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z7546,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R (R Z5302 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),Z6622,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z7661,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3771,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z6839,Z1799,Z1799⟩,(R u113 Z2603 113)⟩,⟨⟨Z347,Z4859,Z347,Z347⟩,⟨Z1209,Z5998,Z1209,Z1209⟩,⟨Z1962,(R Z7214 u128 128),Z1962,Z1962⟩,Z2841⟩,⟨⟨Z519,(R (R Z5050 u63 63) u127 127),Z519,Z519⟩,⟨Z1380,(R (R Z6298 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2217,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2217,Z2217⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R (R Z5457 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),Z6736,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2483 u80 80),Z7736,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z262,Z3852,Z262,Z262⟩,⟨Z1125,(R (R Z5710 u42 42) u106 106),Z1125,Z1125⟩,⟨Z1828,(R (R Z6902 u16 16) u80 80),Z1828,Z1828⟩,(R u124 Z2665 124)⟩,⟨⟨Z382,(R (R Z4914 u42 42) u106 106),Z382,Z382⟩,⟨Z1235,Z6070,Z1235,Z1235⟩,⟨(R u103 Z2021 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2864⟩,⟨⟨Z551,(R (R Z5108 u42 42) u106 106),Z551,Z551⟩,⟨Z1408,Z6362,Z1408,Z1408⟩,⟨Z2247,(R (R Z7468 u16 16) u80 80),Z2247,Z2247⟩,(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R (R Z5520 u63 63) u127 127),Z979,Z979⟩,⟨(R Z1632 u16 16),(R (R Z6782 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z289,Z4751,Z289,Z289⟩,⟨Z1148,(R (R Z5760 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1852,Z6947,Z1852,Z1852⟩,(R Z2758 u62 62)⟩,⟨⟨(R u1 Z408 1),Z4967,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z6146,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R Z7376 u128 128),Z2048,Z2048⟩,(R Z2892 u128 128)⟩,⟨⟨Z574,Z5159,Z574,Z574⟩,⟨Z1440,(R Z6446 u128 128),Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z7505,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z997 20),Z5587,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1754,Z6806,Z1754,Z1754⟩,(R u113 Z2554 113)⟩,⟨⟨Z328,Z4804,Z328,Z328⟩,⟨Z1191,(R (R (R (R Z5842 u42 42) u63 63) u106 106) u127 127),Z1191,Z1191⟩,⟨Z1868,Z7086,Z1868,Z1868⟩,(R u126 Z2780 126)⟩,⟨⟨(R Z485 u42 42),Z5003,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1342,(R (R Z6234 u16 16) u80 80),Z1342,Z1342⟩,⟨Z2069,(R (R Z7411 u16 16) u80 80),Z2069,Z2069⟩,(R u126 Z2979 126)⟩,⟨⟨Z605,Z5235,Z605,Z605⟩,⟨(R u93 Z1484 93),Z6518,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z7555,Z2329,Z2329⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),(R (R Z5424 u42 42) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z6642,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z7691,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3797,Z194,Z194⟩,⟨(R u93 Z1083 93),Z5654,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1810 103),Z6848,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2613 113)⟩,⟨⟨Z357,(R (R Z4867 u63 63) u127 127),Z357,Z357⟩,⟨(R u20 Z1213 20),Z6018,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1968,Z7257,Z1968,Z1968⟩,Z2846⟩,⟨⟨Z536,Z5064,Z536,Z536⟩,⟨Z1388,(R (R Z6314 u16 16) u80 80),Z1388,Z1388⟩,⟨Z2224,(R (R Z7448 u16 16) u80 80),Z2224,Z2224⟩,(R u124 Z3086 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z908 u17 17),(R (R Z5472 u63 63) u127 127),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1581 93),Z6755,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z7754,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨Z1133,(R (R Z5718 u42 42) u106 106),Z1133,Z1133⟩,⟨Z1832,Z6909,Z1832,Z1832⟩,Z2681⟩,⟨⟨Z389,Z4928,Z389,Z389⟩,⟨Z1242,Z6090,Z1242,Z1242⟩,⟨(R u103 Z2026 103),Z7316,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2870⟩,⟨⟨Z558,(R (R Z5120 u42 42) u106 106),Z558,Z558⟩,⟨Z1412,Z6386,Z1412,Z1412⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7477 u16 16) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5535 u42 42) u106 106),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6786 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u49 Z2525 49)⟩,⟨⟨Z293,(R (R Z4761 u42 42) u106 106),Z293,Z293⟩,⟨Z1167,(R (R (R (R Z5773 u42 42) u63 63) u106 106) u127 127),Z1167,Z1167⟩,⟨Z1856,Z6953,Z1856,Z1856⟩,Z2763⟩,⟨⟨(R u65 Z446 65),(R (R Z4978 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R Z6174 u16 16) u80 80),Z1307,Z1307⟩,⟨(R Z2052 u39 39),(R (R Z7399 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z581,(R (R Z5173 u42 42) u106 106),Z581,Z581⟩,⟨(R u124 Z1446 124),Z6462,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2312 45),(R Z7521 u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩⟩,⟨⟨⟨Z159,Z3729,Z159,Z159⟩,⟨(R u20 Z1001 20),(R (R Z5607 u63 63) u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6812,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2558 113)⟩,⟨⟨Z332,(R (R Z4812 u63 63) u127 127),Z332,Z332⟩,⟨Z1196,(R (R Z5859 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2811 u39 39) u63 63)⟩,⟨⟨Z496,Z5012,Z496,Z496⟩,⟨Z1348,Z6250,Z1348,Z1348⟩,⟨Z2082,(R (R Z7417 u16 16) u80 80),Z2082,Z2082⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z614 u80 80),(R (R Z5257 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),Z6538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z7571,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,Z5434,Z722,Z722⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6710 u128 128),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2457 u16 16),Z7707,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,Z5666,Z1111,Z1111⟩,⟨Z1820,Z6858,Z1820,Z1820⟩,(R u113 Z2617 113)⟩,⟨⟨Z365,(R (R Z4875 u63 63) u127 127),Z365,Z365⟩,⟨Z1217,Z6038,Z1217,Z1217⟩,⟨Z1974,Z7278,Z1974,Z1974⟩,Z2850⟩,⟨⟨Z542,Z5089,Z542,Z542⟩,⟨Z1395,(R (R Z6330 u16 16) u80 80),Z1395,Z1395⟩,⟨Z2235,(R (R Z7456 u16 16) u80 80),Z2235,Z2235⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5488 u42 42) u106 106),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),Z7782,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1139,(R (R Z5734 u42 42) u106 106),Z1139,Z1139⟩,⟨Z1836,(R (R Z6932 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2714 113)⟩,⟨⟨Z398,Z4953,Z398,Z398⟩,⟨(R Z1249 u84 84),Z6106,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2030,Z7344,Z2030,Z2030⟩,Z2879⟩,⟨⟨Z562,(R (R Z5137 u63 63) u127 127),Z562,Z562⟩,⟨Z1416,Z6406,Z1416,Z1416⟩,⟨Z2275,(R (R Z7486 u16 16) u80 80),Z2275,Z2275⟩,(R (R (R Z3286 u60 60) u62 62) u63 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u81 81),(R (R Z5550 u63 63) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1712,(R (R Z6790 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2530 49)⟩,⟨⟨Z297,Z4773,Z297,Z297⟩,⟨Z1179,(R (R Z5796 u42 42) u106 106),Z1179,Z1179⟩,⟨Z1860,(R Z7030 u128 128),Z1860,Z1860⟩,(R u126 Z2771 126)⟩,⟨⟨Z459,Z4987,Z459,Z459⟩,⟨Z1323,Z6190,Z1323,Z1323⟩,⟨(R u103 Z2058 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z590 u16 16),(R (R Z5189 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1455 124),Z6482,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z7527,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3355⟩⟩,⟨⟨⟨Z172,Z3758,Z172,Z172⟩,⟨(R u20 Z1005 20),(R (R Z5616 u63 63) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6822,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u103 Z336 103),Z4828,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,Z5966,Z1200,Z1200⟩,⟨Z1924,(R (R Z7192 u16 16) u80 80),Z1924,Z1924⟩,Z2817⟩,⟨⟨Z506,Z5023,Z506,Z506⟩,⟨Z1355,Z6266,Z1355,Z1355⟩,⟨Z2189,(R (R Z7428 u16 16) u80 80),Z2189,Z2189⟩,(R Z3023 u60 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5264,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z6562,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R Z7587 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5292 u42 42) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z6586,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z7636,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R u20 Z1015 20),(R (R Z5633 u42 42) u106 106),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u103 Z1796 103),Z6832,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u103 Z344 103),(R (R Z4848 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1205,Z5986,Z1205,Z1205⟩,⟨Z1948,(R (R Z7197 u16 16) u80 80),Z1948,Z1948⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z511 u106 106),(R (R Z5038 u42 42) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1360,(R (R Z6293 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2209,(R (R Z7436 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),(R (R Z5447 u42 42) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z6723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2466,(R Z7731 u128 128),Z2466,Z2466⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1119,(R (R Z5697 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1825,Z6875,Z1825,Z1825⟩,(R u124 Z2659 124)⟩,⟨⟨(R Z378 u16 16),(R (R Z4900 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1229,Z6058,Z1229,Z1229⟩,⟨(R u103 Z2010 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2857⟩,⟨⟨Z547,Z5098,Z547,Z547⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,⟨Z2240,(R (R Z7463 u16 16) u80 80),Z2240,Z2240⟩,(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z5498 u63 63) u127 127),Z936,Z936⟩,⟨(R Z1629 u16 16),(R (R Z6779 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2511 113),(R Z7816 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,(R (R Z4744 u42 42) u106 106),Z286,Z286⟩,⟨Z1145,(R (R Z5749 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1848,(R (R Z6942 u16 16) u80 80),Z1848,Z1848⟩,Z2737⟩,⟨⟨(R Z404 u80 80),Z4960,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z6126,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z7357,Z2045,Z2045⟩,Z2889⟩,⟨⟨Z568,(R (R Z5150 u42 42) u106 106),Z568,Z568⟩,⟨Z1425,Z6426,Z1425,Z1425⟩,⟨(R u124 Z2287 124),Z7495,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z994 20),(R (R (R (R Z5571 u42 42) u63 63) u106 106) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6799,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z322 u39 39),Z4800,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1186,Z5807,Z1186,Z1186⟩,⟨Z1865,Z7083,Z1865,Z1865⟩,Z2776⟩,⟨⟨(R Z481 u42 42),(R (R Z4995 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1333,Z6218,Z1333,Z1333⟩,⟨(R u103 Z2064 103),(R (R Z7408 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R (R (R Z2972 u42 42) u60 60) u62 62)⟩,⟨⟨Z599,(R (R Z5221 u63 63) u127 127),Z599,Z599⟩,⟨(R u29 Z1470 29),Z6502,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z7547,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),(R (R Z5309 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),(R Z6626 u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7667,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3793,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,Z6840,Z1800,Z1800⟩,(R u113 Z2604 113)⟩,⟨⟨Z353,(R (R Z4861 u42 42) u106 106),Z353,Z353⟩,⟨Z1210,Z6002,Z1210,Z1210⟩,⟨Z1963,(R Z7237 u128 128),Z1963,Z1963⟩,Z2842⟩,⟨⟨Z522,(R (R Z5053 u63 63) u127 127),Z522,Z522⟩,⟨Z1381,(R (R Z6302 u16 16) u80 80),Z1381,Z1381⟩,⟨Z2219,(R (R Z7444 u16 16) u80 80),Z2219,Z2219⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,Z5460,Z776,Z776⟩,⟨(R u29 Z1565 29),Z6740,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7742,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z263,Z3854,Z263,Z263⟩,⟨Z1128,Z5712,Z1128,Z1128⟩,⟨Z1829,Z6903,Z1829,Z1829⟩,(R u124 Z2668 124)⟩,⟨⟨Z383,Z4915,Z383,Z383⟩,⟨Z1236,Z6074,Z1236,Z1236⟩,⟨(R u103 Z2022 103),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2866⟩,⟨⟨Z555,Z5111,Z555,Z555⟩,⟨Z1409,Z6366,Z1409,Z1409⟩,⟨Z2249,(R (R Z7472 u16 16) u80 80),Z2249,Z2249⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,(R (R Z5531 u63 63) u127 127),Z980,Z980⟩,⟨Z1637,(R (R Z6783 u16 16) u80 80),Z1637,Z1637⟩,Z2522⟩,⟨⟨Z290,Z4753,Z290,Z290⟩,⟨Z1154,(R (R Z5768 u42 42) u106 106),Z1154,Z1154⟩,⟨Z1853,Z6948,Z1853,Z1853⟩,(R Z2759 u62 62)⟩,⟨⟨(R u65 Z434 65),(R (R Z4972 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z6154,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,Z7383,Z2049,Z2049⟩,(R u49 Z2895 49)⟩,⟨⟨Z575,Z5161,Z575,Z575⟩,⟨Z1442,Z6450,Z1442,Z1442⟩,⟨(R u45 Z2298 45),(R Z7511 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3333⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R u20 Z998 20),(R (R Z5597 u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6807,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u113 Z2555 113)⟩,⟨⟨Z329,(R (R Z4806 u42 42) u106 106),Z329,Z329⟩,⟨Z1192,(R (R (R (R Z5846 u42 42) u63 63) u106 106) u127 127),Z1192,Z1192⟩,⟨Z1869,Z7089,Z1869,Z1869⟩,Z2783⟩,⟨⟨Z486,(R (R Z5005 u42 42) u106 106),Z486,Z486⟩,⟨Z1343,Z6238,Z1343,Z1343⟩,⟨Z2070,(R (R Z7412 u16 16) u80 80),Z2070,Z2070⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z606,(R (R Z5240 u42 42) u106 106),Z606,Z606⟩,⟨(R u93 Z1485 93),Z6526,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z7556 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z5425,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6658,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2440,Z7692,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1091 u81 81),(R (R Z5656 u42 42) u106 106),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1815 u97 97),Z6850,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2614 113)⟩,⟨⟨Z359,(R (R Z4869 u42 42) u106 106),Z359,Z359⟩,⟨(R u20 Z1214 20),Z6022,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1969,Z7259,Z1969,Z1969⟩,Z2847⟩,⟨⟨Z538,(R (R Z5066 u42 42) u106 106),Z538,Z538⟩,⟨Z1389,(R (R Z6318 u16 16) u80 80),Z1389,Z1389⟩,⟨Z2225,(R (R Z7451 u16 16) u80 80),Z2225,Z2225⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R (R Z5474 u42 42) u106 106),Z926,Z926⟩,⟨(R u93 Z1582 93),Z6756,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z7770,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1134,(R (R Z5724 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1833,Z6911,Z1833,Z1833⟩,(R u49 Z2682 49)⟩,⟨⟨Z391,(R (R Z4930 u42 42) u106 106),Z391,Z391⟩,⟨Z1243,Z6094,Z1243,Z1243⟩,⟨(R u103 Z2027 103),Z7321,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2872⟩,⟨⟨Z559,Z5123,Z559,Z559⟩,⟨Z1413,Z6394,Z1413,Z1413⟩,⟨(R Z2267 u60 60),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5537,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6787 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u49 Z2526 49)⟩,⟨⟨Z294,Z4764,Z294,Z294⟩,⟨Z1170,Z5774,Z1170,Z1170⟩,⟨Z1857,Z6957,Z1857,Z1857⟩,Z2764⟩,⟨⟨(R u65 Z447 65),Z4980,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1315,Z6178,Z1315,Z1315⟩,⟨(R Z2053 u39 39),(R (R Z7400 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z585,(R (R Z5174 u42 42) u106 106),Z585,Z585⟩,⟨(R u124 Z1449 124),Z6466,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2313 109),Z7522,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3730,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1002 20),Z5608,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6813,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2575⟩,⟨⟨(R u103 Z333 103),Z4815,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1197,Z5954,Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z7180,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z497,(R (R Z5014 u42 42) u106 106),Z497,Z497⟩,⟨Z1350,Z6254,Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨Z615,Z5259,Z615,Z615⟩,⟨(R u93 Z1490 93),Z6542,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7572,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),(R (R Z5436 u42 42) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),Z6713,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2458 u16 16),(R Z7711 u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z5671 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1821,(R Z6862 u128 128),Z1821,Z1821⟩,Z2626⟩,⟨⟨Z366,(R (R Z4885 u42 42) u106 106),Z366,Z366⟩,⟨(R u20 Z1218 20),(R (R Z6042 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2004 103),(R Z7282 u128 128),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2851⟩,⟨⟨Z543,Z5090,Z543,Z543⟩,⟨Z1396,(R (R Z6334 u16 16) u80 80),Z1396,Z1396⟩,⟨Z2236,(R (R Z7459 u16 16) u80 80),Z2236,Z2236⟩,(R u124 Z3094 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5489 u42 42) u106 106),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1604 u127 127),Z6769,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7798,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z281,Z3887,Z281,Z281⟩,⟨Z1140,(R (R (R (R Z5737 u42 42) u63 63) u106 106) u127 127),Z1140,Z1140⟩,⟨Z1837,(R (R Z6934 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z400 u80 80),Z4954,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1250 u84 84),(R (R Z6110 u16 16) u80 80),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2041,Z7345,Z2041,Z2041⟩,Z2882⟩,⟨⟨Z563,Z5139,Z563,Z563⟩,⟨(R u20 Z1418 20),Z6410,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 Z2276 124),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z990 20),(R (R Z5552 u42 42) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z6791 u16 16) u80 80),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u49 Z2531 49)⟩,⟨⟨Z298,Z4775,Z298,Z298⟩,⟨Z1180,(R (R Z5797 u42 42) u106 106),Z1180,Z1180⟩,⟨Z1861,(R (R Z7068 u16 16) u80 80),Z1861,Z1861⟩,Z2772⟩,⟨⟨Z460,(R (R Z4990 u63 63) u127 127),Z460,Z460⟩,⟨Z1327,Z6194,Z1327,Z1327⟩,⟨(R u103 Z2059 103),(R (R Z7404 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2946⟩,⟨⟨(R Z591 u16 16),Z5210,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1458 124),Z6486,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z7529,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩⟩,⟨⟨⟨Z176,Z3759,Z176,Z176⟩,⟨(R u20 Z1006 20),(R (R Z5618 u42 42) u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6823,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u49 Z2579 49)⟩,⟨⟨Z340,(R (R Z4831 u42 42) u106 106),Z340,Z340⟩,⟨Z1201,(R (R Z5970 u16 16) u80 80),Z1201,Z1201⟩,⟨Z1936,(R (R Z7193 u16 16) u80 80),Z1936,Z1936⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z507 u106 106),Z5025,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1356,Z6270,Z1356,Z1356⟩,⟨Z2193,(R (R Z7432 u16 16) u80 80),Z2193,Z2193⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5267 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R Z6566 u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7606,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27657 ok27657)
