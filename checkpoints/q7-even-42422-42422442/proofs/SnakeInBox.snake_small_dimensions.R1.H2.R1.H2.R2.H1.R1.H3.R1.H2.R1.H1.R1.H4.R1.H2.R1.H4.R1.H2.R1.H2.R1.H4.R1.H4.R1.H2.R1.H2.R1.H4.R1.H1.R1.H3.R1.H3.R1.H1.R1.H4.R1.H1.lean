import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s31982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 61026049810471) (lf 16643981396) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783495310) (lf 140754333892628) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735787) (lf 140748494864420) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1122439) (lf 11543273516) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424759972) (lf 9150485876150976970798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 1130534361507938372) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 140750777417798) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 963869282075574307) (lf 12147925139) (lf 12147925139)) (node (lf 16980091053) (lf 1135019264605519936) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 140749837500424) (lf 1876131) (lf 1876131)) (lf 136905775456441)) (node (node (lf 11879637157) (lf 11543511084) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 9372081014206750490710) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 1153018271562596372) (lf 132506789404873) (lf 132506789404873)) (lf 3227907))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 35737416622125) (lf 139654620758136) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 1130522264732368932) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017710) (lf 1153051258119880742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1206988890263601156) (lf 13691543628) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 135802102669479) (lf 1135002771931267118) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 138004682096720) (lf 778267) (lf 778267)) (node (lf 66528440377431) (lf 140753461772398) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 5972877333) (lf 13086916672) (lf 5972877333) (lf 5972877333)) (node (lf 1441187619047702576) (lf 8855355999663247949896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 8707836055084459556872) (lf 7852630117) (lf 7852630117)) (lf 1024123)) (node (node (lf 12416589961) (lf 139649654702126) (lf 12416589961) (lf 12416589961)) (node (lf 128106595147913) (lf 882780298318929928) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 7231916392896497319958) (lf 7449976939) (lf 7449976939)) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1130537658029604902) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 8560181059691454447664) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11610988677) (lf 16643981379) (lf 11610988677) (lf 11610988677)) (node (lf 136351858475188) (lf 98962489638964) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389402717) (lf 1130537662727225452) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 9076861041537218084932) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1400995) (lf 1135017068199903304) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 9372026963314640552008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 882806691430170636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9445872513900345131228)) (node (node (lf 11745452171) (lf 117659958689846) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 138001058463756) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1062931982679932950) (lf 68726792429645) (lf 68726792429645)) (lf 3391789))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 11363716796102272647188) (lf 9150548925446248644652) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348821) (lf 16845832272) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 8781713125362212110384) (lf 7986913395) (lf 7986913395))) (node (node (lf 11879440521) (lf 107213927120940) (lf 11879440521) (lf 11879440521)) (node (lf 2056383) (lf 9150485880549023481910) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 1153003977105915912) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2039929) (lf 1071984262045827152) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 136352529055828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 9298276018015710412876) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 7231916388498450808846) (lf 16577847527) (lf 16577847527)) (lf 9445881521099734106334)) (node (node (lf 97318390243469) (lf 13422461000) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464516) (lf 137998239399950) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 792723699739787300) (lf 139104127590573) (lf 139104127590573)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3293521) (lf 548871) (lf 548871)) (node (lf 97318524510351) (lf 131955757547606) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 1130512368188047382) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1153051257985663012) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 12080930868) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 8855355985369596788782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564376776) (lf 138001997496390) (lf 14564376776) (lf 14564376776)) (node (lf 139104933028069) (lf 134152767570000) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175955) (lf 900819985864613942) (lf 3691175955) (lf 3691175955)) (node (lf 4362592303) (lf 136347495596096) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 8560172030501967134728) (lf 1892515) (lf 1892515)) (lf 141303956283577)) (node (node (lf 12416589991) (lf 139649520484396) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745221) (lf 137997836312584) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 1062930883168305172) (lf 136905372803301) (lf 136905372803301)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369155862660497452) (lf 783720899605282860) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762089264516544363790356) (lf 1130537657895387172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 1044936280431722544) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1207006484530044932) (lf 688195) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 135802505322663) (lf 98962489475124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 1130531064315183192) (lf 1810643) (lf 1810643)) (node (lf 69827109511223) (lf 8560181070686570725444) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 153937533648916) (lf 136352529055808) (lf 153937533648916) (lf 153937533648916)) (node (lf 581699) (lf 963880277192114248) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9076861008551869251592) (lf 7852564517) (lf 7852564517)) (lf 2089211)) (node (node (lf 1044936280432230564) (lf 112162266251316) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044953874296258756) (lf 137997836746760) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 9076590800270807924758) (lf 15906726059) (lf 15906726059)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 9150485875051465343020) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1130511270421233712) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363561) (lf 1044931877553176624) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1215997189164187654) (lf 16913031292) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1007677) (lf 9298122882434240004148) (lf 1007677) (lf 1007677)) (node (lf 16980353229) (lf 140754334613612) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421687) (lf 1062958370958999622) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773132750418740527108) (lf 1144024269602144328) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 963882476215369804) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 140749837533196) (lf 7047274567) (lf 7047274567)) (lf 9335178535360133824700)) (node (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130522263121756172) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 8781623039076013375510) (lf 132507057873101) (lf 132507057873101)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025331) (lf 1116987273641721900) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348809) (lf 138004682702958) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 1153052358302613552) (lf 16577880275) (lf 16577880275))) (node (node (lf 1450125) (lf 1080971124496269356) (lf 1450125) (lf 1450125)) (node (lf 1126004373065187498) (lf 963870382258569270) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 7231916385199915925512) (lf 843877) (lf 843877)) (node (lf 66528306077785) (lf 140753326932048) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10847144907794593103878) (lf 1135039060579942512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430036103) (lf 1135024762163740756) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 882783597659455502) (lf 16577781927) (lf 16577781927)) (lf 9408965512754617893054)) (node (node (lf 130303739076749) (lf 138551887888456) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1130538755930636302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 972878685588357156) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 16107044960) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756680) (lf 140747554906134) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194287) (lf 101166210482214) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 1116988373153251374) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644776136) (lf 1130534361642156102) (lf 16644776136) (lf 16644776136)) (node (lf 1135043461982863588) (lf 1071975470918910040) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 118209782145171) (lf 1080963977066709046) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 1117010363385823296) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 8560181037701221892104) (lf 1990851) (lf 1990851)) (lf 141303956185273)) (node (node (lf 15637880999) (lf 109962840309806) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852041) (lf 138005219033115) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016101) (lf 1153055654958497812) (lf 16712016101) (lf 16712016101)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 132503030849709) (lf 7527082324569524437036) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 138001058676774) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 140749837828144) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988683) (lf 786467) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651925142) (lf 900818887963639860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1130538760896692312) (lf 1827019) (lf 1827019)) (node (lf 113039213253971786519593046) (lf 1071964470836330564) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1810581) (lf 109964249694280) (lf 1810581) (lf 1810581)) (node (lf 1630403) (lf 1135017065582329928) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1153003977374351372) (lf 15638241477) (lf 15638241477)) (lf 14020088513050675347548)) (node (node (lf 1044936280432214152) (lf 131953475846196) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044953874296242312) (lf 1130533257969762312) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 1062950677196406806) (lf 1941613) (lf 1941613)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 16308920467) (lf 918828888426643500) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 1130531061630828592) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419347121) (lf 140749300170800) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1171591) (lf 783720904101576748) (lf 1171591) (lf 1171591)) (node (lf 417835) (lf 1135006070466150452) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1130538762775740532) (lf 6510338135) (lf 6510338135)) (node (lf 140204310192311) (lf 9076861042636729712710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12148121765) (lf 1080976073842098252) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 9150548943038434689100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 140746884251660) (lf 7449927719) (lf 7449927719)) (lf 14093884496544902529086)) (node (node (lf 59926672416805) (lf 688192) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 1130537656284774412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 1153049058022850582) (lf 130307900154029) (lf 130307900154029)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 7896017207143898185774) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901719) (lf 891820483057057819) (lf 8120901719) (lf 8120901719)) (node (lf 2007157) (lf 972885284000301124) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 107214061174830) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 1144014369366736950) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 8560081958509419560968) (lf 876647) (lf 876647)) (node (lf 141303956300021) (lf 8781713156148537688168) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15503581351) (lf 95669054717996) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 138546787385428) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 1153040261392826382) (lf 66528037642313) (lf 66528037642313)) (lf 141304224751857)) (node (node (lf 8707709976289488486540) (lf 13690994764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681615) (lf 792714901499109396) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 1153029267752779812) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 8781442908838841073806) (lf 136355548954736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 138001058660388) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 972868784883367974) (lf 17114718439) (lf 17114718439))) (node (node (lf 909820592747806859) (lf 548928) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437512780695877238806) (lf 9150548926545760272430) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761883) (lf 118753162035227) (lf 761883) (lf 761883)) (node (lf 1135041812513980596) (lf 1062977067757174888) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117659959222418) (lf 1144021519950659638) (lf 117659959222418) (lf 117659959222418)) (node (lf 139650796011694) (lf 139646433230912) (lf 139650796011694) (lf 139650796011694)) (node (lf 7315726437) (lf 1062924286098538504) (lf 7315726437) (lf 7315726437)) (lf 9445854497302812360888)) (node (node (lf 15637815461) (lf 11677728814) (lf 15637815461) (lf 15637815461)) (node (lf 128106595147973) (lf 1130493675550572552) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 8707601875600417259542) (lf 16175145161) (lf 16175145161)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 1450157) (lf 819749694476828716) (lf 1450157) (lf 1450157)) (node (lf 65426780905495) (lf 1130522264866586662) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510992464) (lf 8560172052492199690288) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472325) (lf 16107462768) (lf 13758472325) (lf 13758472325)) (node (lf 12416639157) (lf 918833286473154612) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1130537662458789992) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 8707836088069808390212) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 303139) (lf 1080973869248479299) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1117002666804510792) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1153012773467504652) (lf 15906676901) (lf 15906676901)) (lf 114852565098911132447113276)) (node (node (lf 7181033515) (lf 12214337590) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 140754333794312) (lf 15772262603) (lf 15772262603)) (node (lf 62129722662957) (lf 7969876227838769135638) (lf 62129722662957) (lf 62129722662957)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3342711) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 963864884029325356) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076770979996205891734) (lf 1130538758212337712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587504) (lf 1153040263674527792) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9597722761) (lf 900814494413422636) (lf 9597722761) (lf 9597722761)) (node (lf 1548459) (lf 900819986669961270) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 6493929528659879837704) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968232630) (lf 1098997064119550032) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15369281669) (lf 117660831105108) (lf 15369281669) (lf 15369281669)) (node (lf 12027736542807803314182) (lf 1135019264605683788) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 1153051256375050252) (lf 16040927463) (lf 16040927463)) (lf 141304358953183)) (node (node (lf 90673421238059478307651596) (lf 16643981376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 1130500273023090702) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 1153052356557783062) (lf 139104396091597) (lf 139104396091597)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 819750796135940142) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865737) (lf 972885279906660420) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727597867093) (lf 108863999836230) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 945853788350218387) (lf 1080959579020197934) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12685058221) (lf 1144024264971190336) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 101164197216264) (lf 1892581) (lf 1892581)) (node (lf 141303956300009) (lf 9076897092324469669996) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 100617059360903) (lf 109962706092076) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 9298239994716249522262) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 9002749779680795328532) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 141304291885296)) (node (node (lf 26941189349415) (lf 139651667968076) (lf 26941189349415) (lf 26941189349415)) (node (lf 130856783528134) (lf 1130512368053829652) (lf 130856783528134) (lf 130856783528134)) (node (lf 69826572574767) (lf 1062939679261327396) (lf 69826572574767) (lf 69826572574767)) (lf 3227975))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 16912449620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 1130494776001740822) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194347) (lf 8707836070477622345764) (lf 16175194347) (lf 16175194347))) (node (node (lf 13490004103) (lf 11678277678) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 9371846805035894243374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967257) (lf 1130537660042870852) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 118759604551760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147925125) (lf 1116991674574110772) (lf 12147925125) (lf 12147925125)) (node (lf 2072765) (lf 117653516222528) (lf 2072765) (lf 2072765)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351)) (lf 136905775325369)) (node (node (lf 12416508069) (lf 131952938975276) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 1135039055815114848) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145191) (lf 972878684514615316) (lf 16175145191) (lf 16175145191)) (lf 3293443))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 1130531060825522212) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 882806693846089776) (lf 1974385) (lf 1974385))) (node (node (lf 1207006482449645572) (lf 13690830915) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135802102669463) (lf 1144009971320225838) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 138005084799056) (lf 680011) (lf 680011)) (node (lf 66528440377399) (lf 140753864425588) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5972877321) (lf 10939531328) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028272) (lf 9150503904843137646664) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 1153040260990173192) (lf 7315693637) (lf 7315693637)) (lf 1040507)) (node (node (lf 15637881009) (lf 100067638165556) (lf 15637881009) (lf 15637881009)) (node (lf 128107668906181) (lf 1130511267736879112) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261412394) (lf 7305703369191469744150) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 7896107278036934131756) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1130538757541249062) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107241) (lf 9076689893756261417008) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13758472325) (lf 16644595832) (lf 13758472325) (lf 13758472325)) (node (lf 516157) (lf 1135006070466052148) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1108015258624950299) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 1153051260133146692) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1466531) (lf 1135017065582231619) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9298276015816687157320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 101164465651724) (lf 1892455) (lf 1892455)) (lf 9445872513900345131196)) (node (node (lf 15772016811) (lf 12214599734) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 1130511268005314572) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 140747555340310) (lf 68726792233005) (lf 68726792233005)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 11363716799950764670996) (lf 9298122878036193493036) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 48934106603593) (lf 138003206307928) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 9003074054247129382960) (lf 16577896691) (lf 16577896691))) (node (node (lf 1450127) (lf 94568939520044) (lf 1450127) (lf 1450127)) (node (lf 1466539) (lf 9298059833138968330294) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 738665111048454152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 140753058463824) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368103) (lf 138549404860500) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 117654187327572) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 7969786151448175050766) (lf 16040911047) (lf 16040911047)) (lf 9445881521099734106302)) (node (node (lf 130304007577765) (lf 13422559304) (lf 130304007577765) (lf 130304007577765)) (node (lf 990904631520952460) (lf 1130531059349127182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 7969786163542802956324) (lf 130307497500845) (lf 130307497500845)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 136353804124246) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192777) (lf 1130531059885998102) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 828759099599880230) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1006739467) (lf 12080144436) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9298077843139431333934) (lf 1499191) (lf 1499191)) (node (lf 16644776150) (lf 972886377069330459) (lf 16644776150) (lf 16644776150)) (node (lf 139104933028021) (lf 135252279214160) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838659603) (lf 900827140072210486) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 138546787287104) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 1153029265873731592) (lf 1990891) (lf 1990891)) (lf 136905641238713)) (node (node (lf 11879637129) (lf 98967723868206) (lf 11879637129) (lf 11879637129)) (node (lf 48933166948361) (lf 138004279394331) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 9003074038853966594068) (lf 132506789388489) (lf 132506789388489)) (lf 3449251))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1369155863667154988) (lf 8855220876281263800364) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 102762974726248130400632852) (lf 1130538757407031332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 1062950678941237296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155211) (lf 1597524) (lf 1155211) (lf 1155211)) (node (lf 135801968320663) (lf 1135006070465888308) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1130533263338471512) (lf 1810635) (lf 1810635)) (node (lf 66528440148023) (lf 972885277557784644) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 153937533632520) (lf 138551552344128) (lf 153937533632520) (lf 153937533632520)) (node (lf 614467) (lf 109957605916744) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1153051256106614792) (lf 6778560549) (lf 6778560549)) (lf 2056435)) (node (node (lf 1044931881714614408) (lf 12080283700) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 972888033719779464) (lf 972852292208517128) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 1153018271696814102) (lf 16040943819) (lf 16040943819)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 9298059827641410191404) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 1130512369932877872) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419363505) (lf 1062946276331094064) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11745222795) (lf 17046986878) (lf 11745222795) (lf 11745222795)) (node (lf 516147) (lf 9371909858729212428340) (lf 516147) (lf 516147)) (node (lf 1810637) (lf 1130537662861443182) (lf 1810637) (lf 1810637)) (node (lf 135805995245751) (lf 8560262136579375169606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773348927599370608674) (lf 112155823800387) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026932878649893058) (lf 112156629172300) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 7969876222341210996748) (lf 7047274535) (lf 7047274535)) (lf 2089087)) (node (node (lf 26941055131685) (lf 139650191573046) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 1130531059214909452) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 9002983967960930648086) (lf 132507057873069) (lf 132507057873069)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 1135001672419639340) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 138005085356148) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880243) (lf 1153055656837546032) (lf 16577880243) (lf 16577880243))) (node (node (lf 1450121) (lf 1135001675037114412) (lf 1450121) (lf 1450121)) (node (lf 1548349) (lf 9150548930943806783542) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 7305703361494888349704) (lf 876645) (lf 876645)) (node (lf 1693419988264583256) (lf 140753863868496) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10847144912192639614982) (lf 1135043456478969976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 1144031961552699476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 972855590743834638) (lf 15503777959) (lf 15503777959)) (lf 141304359002361)) (node (node (lf 6936768500368374268044) (lf 139651399532616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097415308) (lf 140754333843470) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 1062950678135930916) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 16643981408) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 140754333909014) (lf 1728595) (lf 1728595)) (node (lf 17114718443) (lf 972878685722574886) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 11437260579116744491030) (lf 1135002771931168814) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778333) (lf 1130537660177088582) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 1098997068683182168) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118209782145159) (lf 1116999922186387510) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 1144031961552699456) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 8707754990291166740488) (lf 1990819) (lf 1990819)) (lf 141303956054201)) (node (node (lf 15637733513) (lf 112161863598126) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 6493992586751244533782) (lf 15638241481) (lf 15638241481)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 1450159) (lf 7896017206044386557996) (lf 1450159) (lf 1450159)) (node (lf 65426915254343) (lf 1130511269750145062) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695729) (lf 7305793455477668479024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758472331) (lf 1335392) (lf 13758472331) (lf 13758472331)) (node (lf 9076626847213796245654) (lf 9150485879449511854132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 140754334449752) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 1107993268392165444) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1810573) (lf 963880284506996808) (lf 1810573) (lf 1810573)) (node (lf 1663171) (lf 1144024264971288648) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 738667310071709708) (lf 15638241445) (lf 15638241445)) (lf 14020088513050675347516)) (node (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 1107986673470193686) (lf 62129722712141) (lf 62129722712141)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3211639) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 8855355984270085161004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 1130533260654116912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419314353) (lf 8707836077074692112432) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1433743) (lf 810742501865848876) (lf 1433743) (lf 1433743)) (node (lf 94905178124558540946620442) (lf 1144013269855109172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 140754334679156) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 1044953867785797712) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15369347237) (lf 1117004870861127756) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 9298122895628379537484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 8707836057283482812428) (lf 7986798663) (lf 7986798663)) (lf 14093884496544902398014)) (node (node (lf 59926672416781) (lf 14362001472) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 1130538755796418572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 9003074039953478221846) (lf 139104396091621) (lf 139104396091621)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 134702859493557) (lf 810743596881182766) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287332425) (lf 1130512371275055172) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306159701) (lf 1044942878038360132) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 900815593925050414) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 109956800512064) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 1153018270757289992) (lf 843811) (lf 843811)) (node (lf 136905775554793) (lf 9076861061328427384936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282290311) (lf 98967589650476) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 1135043453861691476) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 9076861011850404134926) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 1157564759124410608)) (node (node (lf 8707709974640019669132) (lf 131955086458956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 792714906532446228) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 891802891542118436) (lf 1957999) (lf 1957999)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651726) (lf 138554572243056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309182611) (lf 1130511269615927332) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 140748629082150) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 1597504) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 9298122879135705120814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778323) (lf 138003205521488) (lf 778323) (lf 778323)) (node (lf 1135043461982748852) (lf 1108015263054217324) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 963870385950048390) (lf 109964249595968) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702576) (lf 1144052852273938496) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 1098953083654373384) (lf 7852597349) (lf 7852597349)) (lf 9187586568371679461560)) (node (node (lf 12416491657) (lf 131953073193006) (lf 12416491657) (lf 12416491657)) (node (lf 110514274869385) (lf 1130494775062216712) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 1153011674626949142) (lf 16712016073) (lf 16712016073)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 16174686381) (lf 7896026213243641315372) (lf 16174686381) (lf 16174686381)) (node (lf 103366625961301253300994070) (lf 1130531060959739942) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13577312605488510992432) (lf 1153029268558086192) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1417357) (lf 16107044931) (lf 1417357) (lf 1417357)) (node (lf 136901614297269) (lf 9150503893848021368884) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967398977738) (lf 1130538761970434152) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204444672231) (lf 9076770969544670511172) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 319523) (lf 1080973874818842696) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 1135017065582428232) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 828759097855049740) (lf 16443547845) (lf 16443547845)) (lf 141304224719085)) (node (node (lf 11745468587) (lf 109963377180726) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1130493675819008012) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1153029266813255702) (lf 68727060930637) (lf 68727060930637)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 94564443127852) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 140754334122032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011731837104) (lf 8707908134668730171440) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1171597) (lf 900814488306475052) (lf 1171597) (lf 1171597)) (node (lf 2056381) (lf 7896107283534492270646) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 828744803935240200) (lf 2089183) (lf 2089183)) (node (lf 9150697582724241866934) (lf 1108004263508508752) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99517413499013) (lf 10939531348) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9150666036628746534988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 7969669057857863204878) (lf 16577798375) (lf 16577798375)) (lf 141304358953151)) (node (node (lf 130304007577771) (lf 16912449600) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 138001058480142) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1153056754604359702) (lf 139104396091565) (lf 139104396091565)) (lf 3473723))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 103915996881045) (lf 95663954591790) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 1130522266879852612) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867061) (lf 972886383511928902) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 112155823800384) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 972878683709308936) (lf 1925349) (lf 1925349)) (node (lf 141303956299993) (lf 1153055660864077932) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 9372026971011221946454) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044872) (lf 828759098391920660) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 141304291852528)) (node (node (lf 26941189316623) (lf 14362001492) (lf 26941189316623) (lf 26941189316623)) (node (lf 122059348295822) (lf 1130531059751780372) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826438324271) (lf 1071946878650286116) (lf 69826438324271) (lf 69826438324271)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 91277957943850287122169894) (lf 17046683732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 1130500273559961622) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 8707908128071660404772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1122437) (lf 11677491246) (lf 1122437) (lf 1122437)) (node (lf 9002839869819446395028) (lf 918829987132964910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901705) (lf 1130538759554515012) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 127555697705040) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966046916740) (lf 1135006073083625524) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 6443139136) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 882780299124572168) (lf 1990887) (lf 1990887)) (lf 141303956283625)) (node (node (lf 11208532105) (lf 136350985551916) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 1135043453861691488) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 1062950677062189076) (lf 136904835915977) (lf 136904835915977)) (lf 3326211))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 7379481350381815316524) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 1130533259848810532) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 101166881570864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270128132100) (lf 13691805772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968418983) (lf 9372062977818008420398) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 138005219033168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511271) (lf 891820483728162884) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 5972860937) (lf 131952334995520) (lf 5972860937) (lf 5972860937)) (node (lf 175926223011888) (lf 9298077857433082495048) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693605) (lf 8707908112678497615880) (lf 7315693605) (lf 7315693605)) (lf 1007723)) (node (node (lf 15637880969) (lf 12080119860) (lf 15637880969) (lf 15637880969)) (node (lf 119310502109321) (lf 891787497707888648) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 7969786155846221561878) (lf 16040960235) (lf 16040960235)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 3557187603) (lf 900814489917128748) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881943) (lf 140754334040102) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419363565) (lf 1153030368069730352) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13758734477) (lf 16912769148) (lf 13758734477) (lf 13758734477)) (node (lf 499763) (lf 8855401024664405458996) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 1108015258960576620) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 972886377069412422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 1144024267454660680) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9372062992111659581512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 972878683977744396) (lf 7449944167) (lf 7449944167)) (lf 9445872513900345000124)) (node (node (lf 15771984011) (lf 131953610063926) (lf 15771984011) (lf 15771984011)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 8560262110191096102934) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740197) (lf 9371909854331165917228) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 138004280049768) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443662547) (lf 9076861030542101807152) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155209) (lf 107213927219244) (lf 1155209) (lf 1155209)) (node (lf 2056371) (lf 9371846809433940754486) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 1153011673687425032) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440393817) (lf 1071986461069115472) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10846928735012479320070) (lf 138551552344148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 1080981565829988436) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 972878684111962126) (lf 16040911015) (lf 16040911015)) (lf 9445881521099733975230)) (node (node (lf 130304007577741) (lf 131954818023496) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1130533258372415502) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 1153018272636338212) (lf 139104127393965) (lf 139104127393965)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 131404458762415) (lf 138552827412566) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271052884082760) (lf 1130534358420930582) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17114734831) (lf 7969786164642314584102) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 13087703092) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 9371864819434403758126) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354006221000) (lf 1130531063107223622) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641205941) (lf 17181376592) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659591) (lf 963877534855512118) (lf 5838659591) (lf 5838659591)) (node (lf 4228309039) (lf 139646433132608) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 891787498379329544) (lf 1925315) (lf 1925315)) (lf 136905641107641)) (node (node (lf 15637815463) (lf 100067235512366) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 138004682096667) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 9076861015148939018260) (lf 16175145189) (lf 16175145189)) (lf 3482023))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 810742495222071340) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 140754334023716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913457) (lf 1098979475960266800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988683) (lf 14362001475) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 900818887158333492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 1044942872669454404) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 221203) (lf 918844286085726280) (lf 221203) (lf 221203)) (node (lf 680003) (lf 1080973869248577608) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 828744804203675660) (lf 15906709733) (lf 15906709733)) (lf 2056427)) (node (node (lf 1044936279761125512) (lf 117659824472116) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044945627757707400) (lf 1130522262853320712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 891813891356016662) (lf 16040943787) (lf 16040943787)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 9371846803936382615596) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 138000521101360) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347177) (lf 1071953475720052784) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171595) (lf 17046683715) (lf 1171595) (lf 1171595)) (node (lf 516123) (lf 1080962874132398132) (lf 516123) (lf 516123)) (node (lf 2072797) (lf 1130538762373087342) (lf 2072797) (lf 2072797)) (node (lf 140204310323415) (lf 8707836089169320017990) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773348923200854310916) (lf 112163272949836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 918844288368394372) (lf 1117004865827668044) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986864231) (lf 1153029266142167052) (lf 7986864231) (lf 7986864231)) (lf 69826975227967)) (node (node (lf 33538393350181) (lf 13422362688) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551661581) (lf 1130533258238197772) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1153040261929697302) (lf 139104127639757) (lf 139104127639757)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 9150666019036560490540) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 138005219573878) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 891820490707484740) (lf 16309182643) (lf 16309182643))) (node (node (lf 96766553849992) (lf 1135014320024813612) (lf 96766553849992) (lf 96766553849992)) (node (lf 4362575925) (lf 9298122883533751631926) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 792708306576998408) (lf 942181) (lf 942181)) (node (lf 1693419988264484952) (lf 8707908156658962727000) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282355879) (lf 1135043453861691459) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 131948912312404) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 140747018469390) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304359002353)) (node (node (lf 8707709976289488486564) (lf 13690896460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681671) (lf 1130493676355878932) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 140749837729828) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 7010555477762724118670) (lf 16912449632) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 140749837746214) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 524323) (lf 13624270987) (lf 13624270987)) (node (lf 11437512784544503578662) (lf 963865984212058158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761939) (lf 1130538759688732742) (lf 761939) (lf 761939)) (node (lf 1135043461982863540) (lf 1108004267937939544) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 100065692762246) (lf 1135007172595253302) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114325175) (lf 136347495694400) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 972852292208951304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 136904835801273)) (node (node (lf 12416589989) (lf 11677630510) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745161) (lf 1130481580922486792) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803273) (lf 738672807629848598) (lf 136905372803273) (lf 136905372803273)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 16174686383) (lf 810742497369554988) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 1130512369261789222) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722499121) (lf 882802289357127728) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1155205) (lf 786499) (lf 1155205) (lf 1155205)) (node (lf 9076653869361651826838) (lf 9371846808334429126708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1130533264412213352) (lf 1728715) (lf 1728715)) (node (lf 140204444672243) (lf 140750642348100) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14832279693) (lf 109962102308936) (lf 14832279693) (lf 14832279693)) (node (lf 1728707) (lf 9150548940839411433544) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7969732107153134878732) (lf 16443613413) (lf 16443613413)) (lf 14020088513050675216444)) (node (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 1130537656016338952) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 140749837615126) (lf 68726792478797) (lf 68726792478797)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 1482805) (lf 9150503889449974857772) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1130534360165761072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153054011731837160) (lf 8781623053369664536624) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 819749701120606252) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 100062001102902) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 140754334695542) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 1062968266563715152) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12148056197) (lf 1135019267223158860) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1080976068271931468) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1153040261258608652) (lf 7986798631) (lf 7986798631)) (lf 14093884496544365527102)) (node (node (lf 59926403915789) (lf 786496) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 140754333827084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 9076861016248450646038) (lf 132507057823949) (lf 132507057823949)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 7379517380278345973806) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 138001863278660) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329415253) (lf 1062957276547874884) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161191059) (lf 918829986595848227) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 109957605818432) (lf 8389107765) (lf 8389107765)) (node (lf 876579) (lf 882806691161735176) (lf 876579) (lf 876579)) (node (lf 136905775554777) (lf 1153051262549065832) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15503646887) (lf 100067101294636) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1117010363385905238) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 1153051256509267982) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1157564759124410608)) (node (node (lf 8707709976289488437388) (lf 136353133035596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040648847) (lf 1130500273425743892) (lf 16040648847) (lf 16040648847)) (node (lf 62129856929839) (lf 972867685371740196) (lf 62129856929839) (lf 62129856929839)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715618958) (lf 139654083887216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1089988771729391762) (lf 1130512369127571492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911023) (lf 8781623047872106397734) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217674763) (lf 13423108168) (lf 42334217674763) (lf 42334217674763)) (node (lf 93696104730988573316399126) (lf 9371909855430677545006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 138004279394384) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 140753327554668) (lf 2023543) (lf 2023543))) (node (node (lf 117659959222406) (lf 112161125400640) (lf 117659959222406) (lf 117659959222406)) (node (lf 1441187619047702576) (lf 918844280784126024) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 140746615816200) (lf 7047258181) (lf 7047258181)) (lf 9445854497302006923448)) (node (node (lf 15637880997) (lf 136351119769646) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906183) (lf 1130500272620437512) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 8707610882799672016918) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 94563637657644) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151126) (lf 1130533259983028262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510795824) (lf 891809488611885104) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1679501) (lf 16107724912) (lf 1679501) (lf 1679501)) (node (lf 16711622839) (lf 9298077846437966217268) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 140754334580840) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672215) (lf 1153040265016705092) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1351843) (lf 1117002669690388552) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 9150666034429723279432) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 7969786150348663422988) (lf 16443547813) (lf 16443547813)) (lf 141304224719069)) (node (node (lf 11611234443) (lf 112162400469046) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 1130494775330652172) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 1153030366324899862) (lf 68727060930605) (lf 68727060930605)) (lf 3309863))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 11363464594523139899412) (lf 963864884700430380) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798001593970114710) (lf 138001864130628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731804336) (lf 8781695110963702595632) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11879440525) (lf 918828892922937388) (lf 11879440525) (lf 11879440525)) (node (lf 1564851) (lf 900819987475267638) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 7969669054559328321544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957162926262) (lf 140751984590928) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125906229502117) (lf 131954482479188) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 9298239989218691383372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 738668409583337486) (lf 15638257863) (lf 15638257863)) (lf 141304358887647)) (node (node (lf 130303739125925) (lf 17046683712) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 1130511268139532302) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 747687703466000420) (lf 132507057627309) (lf 132507057627309)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 7527172397661583638574) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 1130531062973005892) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 1062958376059502662) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3556941829) (lf 900818886352986164) (lf 3556941829) (lf 3556941829)) (node (lf 16980091061) (lf 963882476215304256) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1044936277747367944) (lf 1990885) (lf 1990885)) (lf 141303956299961)) (node (node (lf 127005338427527) (lf 11543412780) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 9298276023513268551766) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860028488) (lf 7969786154746709934100) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 141304157634800)) (node (node (lf 61026184060967) (lf 786516) (lf 61026184060967) (lf 61026184060967)) (node (lf 130855441318030) (lf 1130534358286712852) (lf 130855441318030) (lf 130855441318030)) (node (lf 110621361578709332567834670) (lf 1098968476817162276) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 91277957943850287122169870) (lf 14362083414) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 138001058545686) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 9076861023945032040484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1646729) (lf 13087653934) (lf 1646729) (lf 1646729)) (node (lf 9002857884217955877012) (lf 918829987938271278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 140754334285892) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576181) (lf 129754720993360) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 900819991971561526) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 131948912214080) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 7969876220142187741192) (lf 1892547) (lf 1892547)) (lf 141303956283609)) (node (node (lf 15637733541) (lf 138550008840236) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 1144050653250650208) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 140749837598740) (lf 16712016103) (lf 16712016103)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 7895990184446622285868) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 1130534359360454692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 972878686393663536) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1207006484530044938) (lf 1335380) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105015642742935) (lf 900818886352961588) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 17181925456) (lf 1827037) (lf 1827037)) (node (lf 69827109511255) (lf 7969885260326791331908) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 153933104447496) (lf 136347495456832) (lf 153933104447496) (lf 153933104447496)) (node (lf 565315) (lf 9371864833728054919240) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1153049057083326472) (lf 7852564549) (lf 7852564549)) (lf 2072827)) (node (node (lf 828759099600830600) (lf 109963242962996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595131529) (lf 1130512367248523272) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8707655918795945803798) (lf 15906726091) (lf 15906726091)) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 8855337969871575646252) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 138001058758704) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107185) (lf 972874282441506864) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (node (lf 499739) (lf 9150548929844295155764) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 1130538762238869612) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421719) (lf 1044943972181082182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29140078338053) (lf 1144024264971190339) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 9372081006510169096264) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 1062950676525318156) (lf 7986815079) (lf 7986815079)) (lf 9445872513899808129212)) (node (node (lf 8633859947400709554314) (lf 136351656640566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 137998105182220) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 8707836062781040951318) (lf 139104396091627) (lf 139104396091627)) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740181) (lf 1080958476085887020) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 138004548485228) (lf 5973401685) (lf 5973401685)) (node (lf 16443662515) (lf 1153051258790969392) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879424137) (lf 1080958479508570156) (lf 11879424137) (lf 11879424137)) (node (lf 2056363) (lf 100062001266742) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 828759097586614280) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440295513) (lf 1108015258624950352) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10847144912193109418018) (lf 1135039058432458864) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 1117010363385823316) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 140749837549582) (lf 16577781959) (lf 16577781959)) (lf 9445881521099197104318)) (node (node (lf 130304812884133) (lf 136352864600136) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 1130534357884059662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 101166076264484) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 139652339056726) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756684) (lf 1130538756467507222) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140203907735727) (lf 1153018272770555942) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 65425170161703) (lf 95663954755630) (lf 65425170161703) (lf 65425170161703)) (node (lf 136354006221000) (lf 1130533262130511942) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664461493) (lf 1044953873154637912) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 100066497658934) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 117654187327552) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 7969885227341442498568) (lf 1925283) (lf 1925283)) (lf 141303956185305)) (node (node (lf 12416508041) (lf 11677466670) (lf 12416508041) (lf 12416508041)) (node (lf 57730333810761) (lf 138005084799003) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899593) (lf 1153051256911921172) (lf 136904835899593) (lf 136904835899593)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 7379508371979579588652) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 1130500274633703462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856716849) (lf 1107986675215024176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758472331) (lf 14362894422) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 7896107282434980642868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130537661385048152) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 1062957271447371844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220749) (lf 109956800512067) (lf 1220749) (lf 1220749)) (node (lf 1614019) (lf 1117002666804412488) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 7969669056758351577100) (lf 16443580645) (lf 16443580645)) (lf 2072701)) (node (node (lf 1044936280432230536) (lf 12080382004) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1044953874296258696) (lf 1130531058946473992) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444023324234301610) (lf 972878684648833046) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 7896125292435443646508) (lf 16308953267) (lf 16308953267)) (node (lf 122609976533143) (lf 1130522265537675312) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 1107982273275887664) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (node (lf 1007679) (lf 1116991671688233012) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 140754334629998) (lf 1826911) (lf 1826911)) (node (lf 140204310323383) (lf 8707908146763358076998) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348927598900822020) (lf 1080976071694614604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 1135019264605585484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 972854491232206860) (lf 7449927751) (lf 7449927751)) (lf 14093884496544902529118)) (node (node (lf 26941055082509) (lf 13690830912) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1130534357749841932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 8707908120375079010326) (lf 139104127639725) (lf 139104127639725)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 7379508373079091216430) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 17181925560) (lf 5973401673) (lf 5973401673)) (node (lf 9224480056519836713138) (lf 107764488208452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 95668450885678) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 1116992771199860790) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 7969786148149640167432) (lf 827427) (lf 827427)) (node (lf 1693419988130267224) (lf 9076861052532334362712) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11745419399) (lf 1144050653250650179) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 136347495694420) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 8781623034677966864398) (lf 1908841) (lf 1908841)) (lf 141304358969585)) (node (node (lf 8707655931444491223180) (lf 117661435084876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 1130494775867523092) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 882795692287361060) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 17046683744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 1130500274499485732) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 882796791798988838) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 1335360) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578646) (lf 8855401021365870575662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 140754334302278) (lf 761931) (lf 761931)) (node (lf 1117027414004498612) (lf 140751985377368) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 117657878806662) (lf 1144014371850010678) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325167) (lf 138546787385408) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1044909887320621064) (lf 1876069) (lf 1876069)) (lf 9445854497302812360920)) (node (node (lf 11879620745) (lf 117659421818926) (lf 11879620745) (lf 11879620745)) (node (lf 119310502125765) (lf 1130485978969063432) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712081641) (lf 7969732112650693017622) (lf 16712081641) (lf 16712081641)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 16174686383) (lf 9297969755648862617644) (lf 16174686383) (lf 16174686383)) (node (lf 65426915254295) (lf 137999850012710) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129454063665) (lf 7969876242132420296752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11610988677) (lf 1597536) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 7896125296833490157620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1130534363923857512) (lf 2056403) (lf 2056403)) (node (lf 136905775538391) (lf 8560262135479863541828) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120958896734348) (lf 1080973872671359048) (lf 120958896734348) (lf 120958896734348)) (node (lf 1613893) (lf 9298122893429356281928) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1153011673955860492) (lf 15906676933) (lf 15906676933)) (lf 14020088513050138345532)) (node (node (lf 7181017131) (lf 139650057355316) (lf 7181017131) (lf 7181017131)) (node (lf 1679563) (lf 1130538755527983112) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 882787995705966614) (lf 68726792478765) (lf 68726792478765)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3277175) (lf 1543577607) (lf 1543577607)) (node (lf 29140480991253) (lf 9298077842039919706156) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 1130537658700693552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464107210014896) (lf 9076770958549554233392) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11745222791) (lf 94568939257900) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 1135007169977516086) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 1152998479547695112) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363702) (lf 1071975465952673872) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15369412773) (lf 1135019269370642508) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504451858498) (lf 1117004865827766348) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 9076861010750892507148) (lf 6912794663) (lf 6912794663)) (lf 141304358953199)) (node (node (lf 90673421238059478307651620) (lf 16107044928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 1130494775464869902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 1153051257046138902) (lf 132507057823917) (lf 132507057823917)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 7896026214343152943150) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 972885277557686299) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415221) (lf 140750643200068) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 918829992434565166) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 1080973869248479296) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 891813890416492552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554745) (lf 9076870070726705397868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15503515783) (lf 11543248940) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852103) (lf 1144031961552781398) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 738671708118220820) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 141304291885304)) (node (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 138001058529300) (lf 16040845455) (lf 16040845455)) (node (lf 62129856897071) (lf 1044925280483409956) (lf 62129856897071) (lf 62129856897071)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 137999715794980) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718383) (lf 9076861025044543668262) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217674757) (lf 13423370312) (lf 42334217674757) (lf 42334217674757)) (node (lf 101717107859607) (lf 1080959575597514798) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 138004547862608) (lf 1007711) (lf 1007711)) (node (lf 69827109511283) (lf 1099009163311087726) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1543675913) (lf 112163272884288) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028284) (lf 918844281589432392) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 8560262102494514708488) (lf 7047258149) (lf 7047258149)) (lf 2056315)) (node (node (lf 15637717129) (lf 138550143057966) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125705) (lf 138001058430984) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 828759098526138390) (lf 1925227) (lf 1925227)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 1974449) (lf 94564442964012) (lf 1974449) (lf 1974449)) (node (lf 119311441748167) (lf 1130534359494672422) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488242360368) (lf 7969885249331675054128) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758734477) (lf 16644333688) (lf 13758734477) (lf 13758734477)) (node (lf 16711622837) (lf 963869282075836468) (lf 16711622837) (lf 16711622837)) (node (lf 6510321741) (lf 1130534364192292972) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 1153049061109858372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1368227) (lf 1117002666804314179) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 9298239987019668127816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1153018271025725452) (lf 15369543845) (lf 15369543845)) (lf 141304224653501)) (node (node (lf 15772000427) (lf 12214501430) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 1130500272888872972) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 972859988790345750) (lf 62129722466349) (lf 62129722466349)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950764785684) (lf 8855401020266358947884) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777753) (lf 138001998348358) (lf 1777753) (lf 1777753)) (node (lf 1153054011597586608) (lf 1153049059767681072) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1171593) (lf 918841537910636588) (lf 1171593) (lf 1171593)) (node (lf 1564843) (lf 8855337975369133785142) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 8707538817509052563464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372058511608756486326) (lf 1062977062656868432) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229436549) (lf 136350381572180) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430052551) (lf 9372026965513663807564) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 7969741115451901263886) (lf 15638257831) (lf 15638257831)) (lf 141304358887615)) (node (node (lf 130303739125901) (lf 112163608428616) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1130512367651176462) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 828759099465662500) (lf 139104127590605) (lf 139104127590605)) (lf 3375425))) (node (node (node (lf 1188989884648439812) (lf 11544059948) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 900815589428756526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 1130533261996294212) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329300565) (lf 1098987173078532166) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5704687637) (lf 98966985932852) (lf 5704687637) (lf 5704687637)) (node (lf 1548461) (lf 112156629106752) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 1062950676256882696) (lf 1876163) (lf 1876163)) (lf 136905775456473)) (node (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 9372062999808240975958) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803303) (lf 9002803822876323872788) (lf 136905372803303) (lf 136905372803303)) (lf 3162371)) (node (node (lf 61026184060943) (lf 16107044948) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528078) (lf 1130538756333289492) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503521126143666995246) (lf 1107975676206120996) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p31982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x402c21186dd079a37f46bb8dff1a6609e414880471c9a365282ec16920b7414c6fd81a303fa378236ec3270db94166198807f005600cc6f7839920af14c41a8505580b204ec3cb881f0f7a05ac0b2855120a637ea36ec0330686402c21186dd1bfa09e46bb505387ea35740fd905183463782827c7111c0141360e182e89f673ecc3f6504b8066402a36ec033201637f429786dca0931574198839d06d611242238d951bfe015c8228797103e1ef481b8ddd02761554148816aa07b40f46fb43a3809e0e8a823c13b0aae05aa7d0cfa11bf540e681c807ea08b01fc821c02b006637bc197853107470e8c1a85041805e3ea281fc1fb02d140f66f990371bba016c81c9012a0771fec8118168a0731e643ee87fd1f7d40de0c88de6a06b048c6ca45538652154c219835aa0673fe40b450318cc21aca7fccff90f7d40be2488df4a05b1b84225848ea05704946bb5029821e0d6a813cf390fed409613c8104a047207c3de50218e26380280fc13b02d63fec0b4828b1bfe07dc80ec5610eae3f242858620a027404c03f44458a3215e2220c445088212ea80dd0150af140662bc901786b240567c88836800b01dc6ee80791be6155c0388d5d0002001400381fb02d21efc3ee87fd06b610c42198119054637fa809c02f202335dc807c12f1fe513d627a84f1201b07f40b4500b864e149c2108342a0131e64803c7dd0ffa0d627d0c7571c01116e198839b1f41116622c84af08b54016331853b0a29400e2118342a00312441af848a9fff14ec7d14ffd865e3c227fdc2911fc13fe63ee883f0ae93fde1b683970af214746f74ff58dd2379c13c8dfc9fe700c40168d329fe3154c21c835a9fdf207c3cb42b58ace01bc1b542b385660b7415a4fed80ba022c0054fe182763f827f5c7b91fd321543d14fe788920daa7f2c011001a04527f1c00d022d3f862a5806302d50a2633186f70db50a1614482d705093f7e26b835f08a51ac627b86b1105e218c4294f3f89b618343b04aab862e3cfa516ca3715560bdc5164a3785e20bb41778a36823b12b425383150ec9046608e801902311a6e35f8f6a8d2b0edc1fd45f18d3613f434a45ed8be213ec2f647c390a21f0a7eec5490af13f6e0da82069fb314fc0b04fd78a761a4a7eac31305593f4e07881169fa31f7441f4fcf8a6e3cb20a6c139006e07540a64e4d81e20412725c7290e4e1dda36ec6630d2d1b6636c85050db939267258e4d0c4a39227e6c13f02ff15a40bf4fcb852e21e643c87d590ba1f527e4c5610eae1b5a7e3c32f0a7e0d4a7e2c6d70daa0aac22a4fc3828206f40144fa980b63ea27e0c01b0a2913ce27484f302993efe2ab835986520d62106c20d0ebe18827dec32900ce0d6a7ddc24705d13ee609f85650a293ede78387909f6b03dc220841c8f5b01fc3d68fb390c61e4a7d8c83b0f9721543e54faf8aee3eb60b48fab9e0e20da404c81f10111f2643087c89f530ca41ac807f0fea21843c84fa787260de45d34fa5884e21ac407c85d101d3e8e19783a51f4301141a84f9f8a2a1cac33484ba9f3b0ca409d87b50fea05ac355835a9f370b4c3ef88750fad219e184831c8f13219c3c4882309c1216e43586eb0f171e2c42d473385e21cca7ccc4c10e613e5e19383409f2b0ca41ab4f938f563e4643087f49f1f04e40a647338e421cca398c7210e613e3639082f50e653e2e193851d070a0d027c4c79f0f5d19963ae84bb0cca1a427c3c51d071215e224bc49709c13e1639484d90da21d927b2c3091ec93e0e39186a70e9d3e0617b85c30e6d3dfe271849786420f5e414882b0fcd0f461e8849707ad213626385bb10991d1e26487469efb0ef439684db0c261d9c16f85ae9ef71c9c3a287470cc614d428a4f79809e0d327bbc7290d6a1d94257866e9eeb138c3aa8f7390e620823d3c85d0f4d3dc618b87689edf18b42a2857a9edb147c0a64f6b862a1d8a276c6b309da15e27a7c00900023d3a7b4c24f05d13d9e12382ae9ecb0bc41904f63809e04127b0c861106d3d7e078811a8ed31ca43b44f5d865e04f402880289eb714dc1ed8352908f21844234f599eaa20e27abc53f00a20d3a3f8c81f0fe13d5643187ac9ea709541604f5181e60ba23d9c04d04fa04123c3c7870f653d3e28e85791e620d0a7a6c3b707c53d2e394817f0aca15a43b44f49827e05fa7a3c0f102293d160dd822d04353d0e28586929e833cdc2714f3f8e52136c30f87669e7b04fc2b5817e8f3f21543cf484590aa211279dc7270e8d3ce643187ec902b21d440a47c190d21f0279bcf031045205e41588169e6b1fc440f87b09e67166c1d847638e521d8a798c7ed10c620e2797c67b05ea1cd2796c5a50bd13cae3e7885d10d53ca60dd82169e4f156c2ce484f8ac21b5a3c6c78d109d3c960a0814305d13c8e0dd81f09e431c9c18085e50e913c7e786831e9e3b3c3418e4f1b82a20be40f54f1984be3c5e3f087cd90d21f3278ac333066a12ea789c41508793c461238f0f83760be41744f0d9e061f8253ac309060e29d2785c243052d3c2629d83509e0f21843da47e9863a1e3e3c787e88f8f21443e347c590ea1f12782c0f10051213631e8737109a3c0e434886690e721d44394f0185f60a02273c2f903d90c96190832390e621d43ef42c3864a0b0c19144e589ce124c2724eff860e0c8a77ec3bd07f1) (ReplayFast.packedGroup 6 0x3c222cfc005064e14741a084f70aee0f042cf86230b6637e429a9050a15f01e47af8d77000a159c83b8289072e37f46f7851b084a42b61938342a14f379c1048005215237742a590a51bfe3fec3df87dd107e428c84fc5791fee146c6fe90898e1a1232832c13b02d5082667180051be60ca42a4805b20ca10c41ad87fb0fea207c430883d0f2208247ee851d1bde41bc220420999c637cc02d8de7000a1524194906508620d6c3fa88610f221fec40f883d0f7a02446f086e10412112c6ff90891bfa06246ee813b02d60a2c160827904e3421c6bb420999c637cc02d8de7012237846ca82091bfe4174133c1891bb908266ca86e119c637cc02d8de7000a1524194906508620d6c3fd881f107a1ef40488de1183e429c6ee813b02d60a2c08f8d77058209e413382711bfa146c2bb8e010c46407c3bd8dfb0eb640ec3128f2505d235746fc85a9041141966f990a32152377484f8ce300b641943fd881f107a42b42205065a0ca338a856c0051fba14746f7906f809641ba855c2fd05d1427e84f8df2a153379c853c0910312378281dc13b20a6080c81d50a59bce1c0c24550a38dc2122a850c54920110aae3a586d882ff01dc09f82ab02fd41be19780050a923f74222851720de37e284fcce300b642763cc87dd21271ff400290118a920d62276c83f10b213b2048cde719c602448498431202237cc002821f0ade06ac03d81231b2a0a7c092864ea02300141ca83290a92016c1ad87f510c21e44808509b8a361ba47ee50999f0e15e46f7851b1bfa09e47b150979ebe40aa84ac0d50051424e0028ce30122087c2b78de7035640ac0918d9500ee0a7c7af5091886a0d6a847c56b0ac637746fd900d82764032846c54b207d422e28e85450c5a15da048c0911be9422628d86e31fb942162a49016a07b198c29d903c88833fcc03f4091800a087c2b781b12042087c002856f036206ac8428d95053e024409ac4490231024610f80050ade06c48428d95035601dc09f8ce3183e37cc19485490702016c24883ad065e422c218835b0fea21843c890891aee03c4027802900fe3fcc09a80910881422e14f8118a113016c0028381210f00bc03f502da05a37fa842d00119c6047c6bb8057000a37cc19485490702122c218835b0fea21843c8900fa01e01fa840c5350b4a414639d85e69fa31e647e88576a09f3f443cc4fe78c3e3dc26fbc6330aed00166fb8de7209e37dc6f3800520a11f5e03c8fe6800b00146fb87d70a6237bc1c590811be91f5e3eb8331000a0db48428df5071637bc82b902a87e70fcc25d5085800a42061b68490a0ef0cc403c845106d5415e02783509eeb134c7ba47d79bee1f5c83b8ce28faf1f5c006801d1be600141b68df706ea415c6f7484390c6210a200c3b709750ff61fe84b108011f5e6f980051bee379c3eb8df506fe41460d28ce28faf37dc0d28ce320a237dc002836d06ea37bc298819100b641d40088ddd0aae0ca47f28117051610c43eb90468f931f2411450519bee00141ba8def074641166bb811f1b291f5e3df87dd0ffa0d723dcc5ff0f7e1f7442547a383f605a43dc88550f46032404590808dbb136c78a42a990ea1f5c16940059bee0aa4002807900de36546718de7208a1c5436e50459bce01d46ae806f19c601e46ca807b1bba014c36e9051073a04ec2ae81fb208a1e5c40f87bd207e05942aa8551051637fc6fd84470db21b6c30684fd0b39420e2c88514800b37dc6f381a5000942060728d32a0ff3e8c6f7503781d207ca002cdf7055237cc81b8ddd0aae338c6f3907f000a4142821c6610dca1aca002c0711aba014c81f87b510c21e4403f9043000a37d281fc13b207d41fe6718d95024637d482190371be63774029807f0aae0ca43cc87970fba207c3fe87bd06b6043c823507d8a5a169432185eaa0f71b14159507981d63782154c2a919c637dc83bc1a51bcd41d61978350a0e712d42588452a0e3037c6ae47c98f921ed2837c3df06a5416e197804b20b541b6138826705d141ae1db83fea0d316842e2506788621b627f3c55d06620e747f3506580b63efa82ec32905223fc48239023a0461fea82dc3df069d416626b84baa0a7153c1ac44f590c61fb480542a99bee0aa427a5007a00e1efa104c20903b6024c0e3501387b212ea277c6b50a290aa627784e920a6404a152c2a505520ba2809cdf300b6404c2749008a0a7414c02c90371bb9414e82c8797103e1ef481b8ddd02d2416c6f3501180fe0494808504990c620bc27b503d84f21a5a36ec1231be90e8e29883a289eb37dc824903d20a637d427a8de70e0237fc0c88ddd027601642aa90590f2e207c3de816b024604941458d950c9f3d1c6bb44f589ea37fc6f381911bba04ec02c855520b21e5c40f87bd20b913d68298df50aba14b481b8ddd00b241643c987990f2e218c3ee881f0fda212c3de8de70dba37bc1cc859d0c46190c3278dfb1bc2154427a81fd0bfd418e19380330685414e2ae839d20a61c546f350538a5a414a830c4310516046a829d0530b390e8e19783a2a0bf155c7d4505588963d7a829c64d1c0141266fb8df9207a41246fa90371bba01646f39059209e1e5c40f87bd0f26218c3f6905520be016409d855d06620dac0d18de1206a37fc2aa816920a607f46fd503588a240d282fc3991bde0c9c01983430682)) (q (ReplayFast.packedGroup 6 0x379a0f7c1ef05b207d23c1c4ab07fd199629d845a86a3184432c4341812200143198df90a6e116a031c091031e36540488ddd01d6378480180631ab90ad6312857280c7001404880630a9604ec3d142ab8a8e20347fd40ef873e0cc422382b4806b02440028df306a200d4077836d06fa0dcc6fa8def1ffe37f4371902c81df00d41a886e11be602440028de701de37d437386e91bfe37f4700818f0546198c1558ddc81df024483c803506a2379c8128d770bfa00146f98549065202440778dff0dc638046fe8fff1bde00f482b8ddd1f5e3e746fd88610fd620dc1a08df70aee0f046fc86232101112e2d285e681df17f46f3803506a21b840028df30a9202440c7844b0546377436c8faf1f4100d61a886e1000a37cc2a48329012236543da8d7701de04846f38df50cca0dcc6f78fff1bfa1b8c6ff8e01031e377409d80df01ca357469980351fda03ac3c18de1103e1ef47d14665812241e46ca87b51aee04846fa85fd1bce199480f8ddc8f6b404c1a886e11be600143da836d205d1ed66ca83510dc237cc00290571bba41746ff86650a2e146c2fe8dfd1bea198c7fa86968ccb37cc00283510dc2152419490930fba1efc823810f06b61fec40f883d1fe638021ecc549202e3d847ee4351909600146f983511bea0df481e8549183e37847d68dfb0fea35dc3f68def1bce1ed443088370af215ec222909b1c02145c3118df91bfa1cec2d287090bce1dd41ed83d90cc91ed61a88df5207a00143da8d951be60df409d85490652338a3fac091207a00146f087b51b2a01ac6f9854906a237d41be8fad1bf60104078901710c220dc2bc857b088a3e1c84d8e010a2e188c6fc8def1bfa1cec2d2832f0bd2041483790508f6b00146f983511bea0df481e81210f6a41746bb8de70a3614746ff8dfd1eb637ba1a8cde7204202440758350891b14dc82d4351800a37840488df320320dcc6f78045065e0db42fe85490652123421883510a6e37e43198575106e21843fa835ca03317f40028df30a9240623dac13b0a920ca47ee883710c21ed43fa902902d53c461898f10a05f0df48175057a03e379a82ac0df07f9414617c8fc303d5411612a8104a07b02446ee9035831e379a80fc18f01213e8e0028fe105163e8a7f9c0050a923ebc2bb8dfb0c463fcc80f502b8fba1efa812c0910082001403580f1204a37f43718dff0546415280bc13b06521ed43fa816b20c20d6a809c84b1bc1403e0788029017a132c1dd83e6909703ac04845fd8122001428b851d20fd0aae04880051f9237ec15581a11bc10aae09d8549065218b40fe8faf02d213ac3df87dd0ffa212c1ad82ab0bf93eb609d8f6f03fa3eb2155c43105553e8e048813b02d207f46fd8fc909fa3e8a803c3b707cd400e06f80909f5f04ec0fe862d1f5d3fde7d585769fe700147b8c549200d338e3da87f502d60d6c145883f88620462417c4d91ee11fb601e8f871e621fb2406cfab0af11e5e80b85768b3f40542bb444f896a1172133c0e307f908261db83f88123338c0028209071a37bc19783951bea0e046f9836d012237846f3844f009e0d4429d8dfd091210c422384491bfe36542a3882f0dc61984359885710921eec7f08266889f379c671800504120e546fa83811be60db422784491c021c4c247444fa08a338a226c4270883208c1a1c8691019082667190a91bba016400290a91bba152c1a18331088208246fa8ce3107e41446bb8ff31b2a11342278ff71bde1e5c2cf4ff7800a3e1c3cbc83d103e1e5c8074f5b8dee40f241fc0050dce40d46ff47ed864e147480143439bce110421882091bea338c002856f1be60ebc194854900b60d6c3fb87fb10c6207c3f6883d213604946fe8d7706863f747c385171bde0cbc82b4343824a35dc00286e10dce37fc81e8def0a3a00cc23e83428b3f013c0028c1f0af2111428b8df906a63d6c8094441841237d40488de119c600146f3859f1fee11046ff8547205603c4848807903123d7c6ee828b027601640b587bf0fba20fc84c5091a05600142208dff0a8e3fdc2cf8de7041237d4671856f1be60ebc02d855308661fec4998b35103e0af441e8f5f1f0e15e40068def0a2e0d42815cce3041240ac6fa44419fee379c0488de119c60a8c8288d771ebe014c03c8df3213a1102828c2091bea04946714ff79b2a3fce1048df50246338a2cfcde7041237d467180050dc21b9c3748dff1bfa3804331859f1bba152c02c81231b2a0a8c1448fc90ace37ec6f9903b1aba01c484b4f09865242422cfc56905420a22138c0f5097508260488de119c6001410482710862111c2248dff1b2a015c6f3859f105e13b43ee8799088303a4220482f8522099a2cfc00519c609c410484471bfe11246ca8de70122378437086e31c0237f40c48ddd1ff61edc43187ed023e35dc13c84910be20e5c39d812f1bde37e46998ff3064e14741e6834089db151c2764271812237846718de704e2016413342719bce08246718005214e36542cf90a3214a37fc2a3827100f200147af828b053e377409d816b0f7e1f7441f909e8b3f08248538d9500f2379c1988ce3000a1e4c3cc87972152218c3ee881f1bba20bc3f6883f0f7a04ec2a5816b05163d7c08d8d77002200bc8578dff0b3e15e47fb85170a3a0d446f7459f8662001435186e31c0237f42cf8def072e) (ReplayFast.packedGroup 6 0x3bba1f9d0611cca3bdc773862f1fd234a403f87930f2a3ce440383f32052355a1f9c3f3009a013c7038f3d1d810fce20683c107923b04298902c87df0fbc1f9500d8aa24032814c0db20c2399477b8fe91a5235cc74d90291e0e41c40c88e1ea0533a6c83b8fe91a5201543c8807f1fd234a48148ed1206636348178ec1074640c4777502f9fd240bc69450779fd234a4018819d1c0d41c62a88848a0df14bc382859ca0c3068c74d505d8a563e5a79ec52b1e79416e2a7802d1f51415e1dc85aea0a7091c15850519f0a1e42823d0331b1941162a88059040601fc81ecfb702d140ee2a78fa8a06b049477750339fd234a408f81251baa1f5c777503187223b9a817c3871dcd40b61cc834ea0533fa4694902786f63b9a7f4c0e51fd1409631b83790aed3fa67f48d56a047201c2064fe99d3603ac732819b034a063c7038ef31c3e147c0e7854b203e1eac3d78f551e0e1f2c41c8e011ae63b9c31b857704520de47f450219f2e3cc42bb4d9580be365280fc037039e3e3a1aec43106b9406e123831305613ec61148fb10af5406605f83e4a02f3d5441c8576a027019c2ab900ca00b387c801c1911d353fe631b8ee69fd307f47f48ed09feb14ac7c78f3521593fce16f81f09fe3053c7034fed89ae41aa7f5c3a31d813fa61fa8ef687d700fc822814e84af1e4c3c88f551e0e053c7c7816920ca0bcc12b81b5061a1e043e9829687cb0f9425583ea8ff3155c03381fd1aed0d667a683b7094e0fe2064c54906f20d643fc8f91100e20dc0644fe7842615947a44f2f9e5e3772784c0651e113f66341851483bf077c2d4808e8bff13843ec882289d713ac2ff4fc787be0d4a7e2c1c30a293efe10d82e3038200a407c84af895e12d41ff4fb59e6215ea2ffc1ff0bfd3ebe2d6808f811e071a2b9cf310ae53eb61e083529f170f1c7c5457d8afa10327d1c3b707c13e8618a82e89f3b1464318857285571474155459f86b218ac2cf4f859f221ed27c1c66908393e0628c86310aed377601c8ddc9ef3149c8564f6d821e0d6a064c40d0aee0f047b6400b801603226cac08b03f636527b6c517069d3d861ac90150af5002e7f4800a9eb7409c1ad457d900e1fba2bdc57d09d215ea7abc537200d3d2e0378ce29e7f0eec04c4f3d87923e5a797cf311bf93c866fe851d007a20e479c90ac9c0b0efc1ff4e0180be42326ffc54b02d137f628e85769bf7158c1b54df98dc615d26fbd023109537761e48f8a80c301846ee4d779aee1ed26fac537069d37ce31b86351c0937be25784b507f5379e29890749bc302ac0144ddd8f6a155c0fd8d769b2b03247f581689aef1ff4815816890eb129c43a4d5d85160462699c56b06d5338e2ae836a90eb12ac1fd48698ad23f12426c7211099218e2a58fae90c3153c81d485d80a23f1a42bc13f1e95215639684ba90a30df484d484980b240fa420c32f200920d6033905c90670ca47f8420d8c960832418c1391ed920ae3908f80905313547c147398e421ce20a5c1390295052609c8148829f04e40a7433d864e0cf219fc327067d0d16193834482cb04ec0b2435b86520d6a0b4c13b02d1059e09d81668ea31c8c3a847538e461d4a3a7c7230e9d207e3908f2e8e6b1c8439a435d86520d7239bc7210e6d1d563918754902320ac4144803905620423eec82b10051ea641587a88f0b1f743c247998fba1e623fdc81f0ff51e8640f87a09003214440047cf90ba1f3a2d1c8690b451f6643487d88f0321a43c047ff90d21ffa252c87509491f4643a87d0903b212442b480790aa201a3cec8630f391dfe430877e8b4721042d144f7906a13da40dc83309ed1f6e41884f6894b206c25247d9903a1292169c7db05a51e063ec82d280171e04005477f8efe002a3c2c7850015307e28585e890b30184829484b80ce411a3fac13d1fb10536292814c8fdb0cd47da47b98e523cfa3dac0671f7d1d1e39387468ecf0cbc7bc466f8e5619ba0e3c141038d1d8639487608ecb1ca43b247498e521d9a0b0c13d02c10d36197834c86a70cbc1a945af8e5a16ba3a2c7270e891d0e39387428e831c9c3a0436b86620daa129c14304a5107619a841c8c9f1c9c3a4434f865e0d3a1a5c32f069517f626d8fe686af159c83b4341862a3e12144c07b1e7905ae1978f5681231324790403585c60b7c1574005812200146f9803500c241c2031c5490652406c1ab40058122018c00286e1051237d41cf8664800b024481a8005012205ac1cd8def073e37d41b68ddd0a96018c3f68d7701e20244031806b06be045a0b5cddd1bce00142a5813b06620244031806b02d637d42fe844906d61fd408c856301c20a2c6fd884b1bc105ae80180050a960244031806b1aba017c3da843108a237fc1a0816b1bde0a2c1c487ed0c9d1ed66ae805f000a152c198809100c601ac1b580eb0fea158c6f084eb1bf607ec31687b9211d1996224848e8683017c04887b5000a152c09d81a11bc207ec1a0903282d71ed4002854b027602440fa866502d51efe1c487ec8ccb0e243df8def0fba199442c90311bf9212e0fe862d1ff2059a3fac09100c601ac198836b0ac637ec002854b1aba03ac02f8de10c5a3fe484747b58122001428d851d1bfa19946f747a38e7e1de2144c063000a1b9c3748de71bfe37f4228856705460a220fac54b027620340b5406380c6))) (q (q (ReplayFast.packedGroup 6 0x205c21e5031816e40c281ac1bb045e034c30f8317043540ce2fc8754a06302b4014502f847205440d3502d848e0a0a814c4b107cd409e1f190098a6e41d2802cf1d0e69399626286eb1cca1cd2801c31d1fe33c3439b47dd8fba0f3a43cc8790ea53bce17a8ef30e693fa643987549fcf1e3c42f4fad8d4e1d4a7bcc15105013d2e33e86ea9e570d9c28a4f0590de204426e4ef984f217c2779cf2b04bd3bbe17181ec9d77131433c873488c70ce42318eba9dcf1abc3a94ed1821e0a5a760c30f1d371aa43a94e658f1621aa40bc81710f51f763ee886e9c0f07ac6abc1bf0bcd34a6083869d0561211e0b682148f8f14ac80f43a187423d2a1f9c0711e09095e6ab87c71fd234a412b802b006200cc7038ec10a6641d212bce6507e6095c1fa8ed11fd234a4773837b108e01fa732c3f304ae0fd47688fe91a523b9c1bd8e9b0f8d355e3e3836d1aae0e647688e651d371e447c887b5200939961b688471fd234a403f87c720ee3a6a70fc0f11eb9363634b8691048e42aa6abcfe91a523b0401987c706da095c1f983f51da23ea42ab900499871eb480f484787e6095c7f488471a511f1e12b83f31fd234a43e3884780b6330a3e3c25707e6330c7f48d29108e00ac0198ec1005e36340168d570f8e381c29f8e9b04ea40c2423cfe91a523bcc1c085492012211a6ead08f05d135ce370857a998f01cc7f347c79fd234a477987c71da20e042a4902c8f8f095c1fa83f285a7152c02c8dff20ca090c18682070f8e0b4a661c3f51da10f762128f7884af3a6c6638fe91a5235cc02a8cc31d8200cc03f8fef107a1e4478383dd1c3e3754832828b1cca3bcc28e85790dc20b0474d8cc71fd234a46b9805519863b04019807f0f263d5412b825504ea3fc2732c3dd1c3e3fa46948d7300aa331c6618ec1006601fc3c88f071baa40fc8308e649bab3a6c6638fe91a5235cc02a8cc31d8200cc03f87931eaa095c1ee8e1f09d2152c779819d1c0e068c732901f025e355a663ccc3205e3b02661ccc31aae04bc12b4cc39baa3bcc12b804f19863fa46948d73011600b402a834d0782331c3c99002998f3fa4694802d0f3a028a661c3dd1c3e3fa46948d7306da427c3c88f9119863bbc1cb8cc699870db474d83dd1c3e3fa46948d7300aa3754779854b213e1e447839065051621247328fef107a095c66185790dc21ba416082791df137567f48d29005a095c1ee8e1f07463bbc6ea8ed10aae0dfc7d44dd584ae14c4027902884af3a6c6c68fe91a52095c81a4cc59ea6053a12bcfe91a52047c12b4cc38a3e40ca12bcd731f5a3bcc8138e651fd234a4017805507ba387c83c807f0a96410476883f3198633146ea8079089237ec1cb8ec10a3a095c819c1951c0d409e1ee8e1f1fd234a40178d7300aa38043de8fef2007411c03f4fad9fd234a401783dd1c3e35cc02a90331da2155c0d18e65207e1ef47f7902700fd331e3da8ed087bb0f748018ef287d714ac1f546678cce094a1eed0a91da241e47f48d291ae601548408e6507ba3b04019807f1fde20f477386370af61b8428e87931e7242b43ca8807082211d48008eee87bb0fcc8548ed100f63fa46948d732102399402a8cc71f5a3bbc1cb8d3307da110c07683dd1ff3012c1a64fada0f23fa4694907f00fe3fbc41e8ff90af61e5440387931eaa1ba474d8ef90306381c8538d571dce012c29d8faca0ff3fa483f8d28a1630e5c83a50a99fd234a41c085491ae6015480490a8a15f14ec1a950a99fd234a403f907f806241fa853c51f203d41fe83f8e06a14b1f2c11450a38a920e04018909b8a3e3f4284cc1c705d1423e2d681c6a11b00c403f508183123a6a77bc4870d2d13ae28584fb0d2d0fce77b83f31de6423484c8e0709d6147c2a2908089d7423c6ea908d09d6355c77b83f31de615147f48d29107a3fbc84d509f805a015403f509d81e209d40825099a13a1e447838ef71fd234a483f8e1f00b2403484c8e64a13b423c6ea908d09d6355c77b83f31de615147f48d292137426c029805900b6387c7688ee70c563cbc760909f213a3bba84fc449072e34ca84ecfe91a5204946c68e9b053e3d1a84dd08d1fd234a427590931aad423e8468fe91a5213ac6ab802d00ae01fc74d908f1c0e3fa46948ef700ae1e447838195030639948068e1ea12f14fc84b5099832a3a6a84bc05120e9423e7f48d2900ae42342758d571dee0fcc779851f211e3b9a849c02d00fd424641e8fef00fd423e01685450c563f467e8807ea11b0fcc77990799fd2411c6944443888610fc25d44eb87e63bcc7f48d2909d6411e1c98ee689d70fcc77984eb1c0e147c77b854520f2411c7f7883d210315dc3158ee6a0f33fa4694805501b635ca823d047108f3fa403f8d2889d7411c7f48d2901b635cc02a807f01b635cc77b83f31de615143c88fef20f2211c41e8e650c5a13ac2bb507f83063a6a83ccfe91a5201541f98ef31dee1e4478381811c3e41c61018dfea08f3fa4694802f025e3632818c353017e05827d6cfad0819167e2a2859e87e73fa469483f31da2409c77b83f31da2418473290310ff2387a818cef707e63b442a78fe91a52061c703902d80623ea27f5c04f1ff90fce7f48d2907e6016480243f3a08e3b9c7f48d291fd60fcc01580310066381c760853320530e6483a4feb9fd234a41c883871fd6) (ReplayFast.packedGroup 6 0x1d928eec10f1b693f1617182d91f89476e17182d90501100e1998402a3b3092c33748e58f1a1f92471c8e311ca14523d4c1290f521f9a8ebc5bd14a13dde12586851eed20be35e882ea3ab0ef42d751d3849200a238cc68d0e31474633c847d0dd5473e2658136a3731b3c8dc43bb87720eec0e34fc59e4a3f1417451cd860e270a53cc30914f10a660b18298a0ef183426d831520ee1da28e5c12f03dd29e61838a78a393092c17451c7865e0cc41d451c589fa13e436d51c385d23c940df8514a2ab0ccc8aa51c19e2a3f0a8dfc04b06a519a63348514a313462478751bd8126071a8ddc4c50b7a1cda30dc61b0a2946e63648514a36f1dbc55551b58d7e17f28d9c78f063d46c60ba81a8a19b16ec86651af82ae06c28d6c5f3040946ae1b183fca3531454361817b055d469e1238f78a34b16a417446c38d721b0c28a51a38c06182428a51a182a206c28cfc4d707fd45be1af84588c0b18143058514a20f132c8834f758e463dd214dc373053515ce1ca8572a2d70de48b547958ca21e528adc54b22b5446e178911aa18712f4861459f86f2167a812c5492049441629d9104a0670c448194f57876e3d5a789c4d11e250ad62a282b4a2db146c8b750718a5245b27bcc2f91ef140fe02c90709e7b00dc79e4ff5807e3fd2392c05f207d168e39285a29dcf0c3c773518b85fa462a8c1c4db2305417601f905ca17f133485f5041898a4102825c38b20950f7601e83dca16301ac7e94833809e42c2032c06510653e3678e8f8c83d314e40f4466784de199a8bbc53b22ed43d626690f49a6701ec69947f580a21fd28cec7270606193c2ef85cd0976105c28a519b897e10242714fd582da3f52773c4d51dcd436e26a830b0d4e436c16151058696132c882519989a613827abcf5707c5465e78291958efa2aaa8bcc23d0b2e45e25e4cbc90975464e43987550ea2128414682a8a3230b7c16a823903d9463e270918d9ee61d4a789c4611e25211e1898846a3171a2c3a1518985c60b5c0a881ec9ddf0be4777518785f20afc0a88eef9dde3de28c2c2f11d75460e30c86bb0ec146060398fcca2ff013c804517d8b62196a8bdc3170c1e1d8a277c6bb09dd45e605d82ff02a20afc78d81b105c60204042827f02023f0a0f4c04903d205827adc53522790a6e2a480330a3a0a6c7ee847d08e23d6c856429b806620e441b8f391f2242b4233913e85330a6c16582988ccf03cc3334dff80b237fa2b9c51d20961ba42b943eb9eaa0faa8bbc04f06a50ad628c82b4a2eb14c422d5173821e271a8b8c4470db145be2a386e30af145b612d814ea2d7019c2cf4ff79fee05a2406c80d02d145a60e482289e6b14ac79a4d7780ce35da79ac03f1e6921860338860a2cf00fc2958f8e9f8300747e04f359f2e3cd47c7516581a608526bbc5571aed458e06d83fe9f8f14dc0258fc6a2c314747cb4f419e821cda3cac73b0ee9028e051879f0f29457e295803f0f5b1eb47c7515d8066417a797c3851e5d456e28c8576a2b31f8418d47c38f861f9282dc37b20b51f260fe87c92019455e35e84528f8f00fc29587c71e6a3e5a852d0a7214a1eba8aac33107f1454e3b58744a2a3037c1fd514f81a603b28a6c62f08190cfe7d9833ea2971a0c337514983d617b28a3c0d31e913d0e7a185e8814b3e2405250ef809a43ba8a2c50b0bdd428e02d90a2a287019c431514180b201fa89fc05b06b544f62d28fb8a09f413c89dc5470dce15e20adc15b03d537766ee87ef100e0f241c2840ca273037c1ff5137874e41d289ac5030bdd44ce3c384f6a263015c03f512f811602922bec57d1f2d44b602d86330a320e042a48fd0a2570f341c68f96a2530fd407651279f2e3ecc03f512581a6086a891c0592019100e1988402a2430cc41fd511f810e06aa80bd017106117262e485d50a29447619a833108a9446e2608f1f0e6d42fe3b890bea2331dc418184cd21ea3cec341911085270c1c149831f0fab1f543f151178e5a16ac25d511589221162877c27d21dd444e0e0821aa223174c2e38514a21f1a1c3478514a21b134c74d8f7309c1442e26884d31625442628284f90d2d3a6e1878e9aa20f04dc7f583e4a20b14ec7f590752207030c09b5101896a12c422b50fb846a43ea227c4d7089e100a87fc4d313b943f67568d1706ea3b1a693c387070a349a75fceb51a160e4c75f50fb82da086287cc0d106d20ff287bc16d056d3ede7db9064a1eb0c0c3a250f3882a119c21550f1899a42fa874c2ef044243a2877c53d02c143b630f8218843b1af426c87648433087416f8218a1d71dbc35e87b89e0b1af42fe482b897e3c1441550e9836a0762873c5d907c143960b682b2a1c7183c86e4e6b8be239aa870c035042d437e2998160a1bb0c5c3a450db86461d4a86cc09b07a5435e33d867d16614356260881ea1a7106407c50d186d21a52840d08110d5433e1df8098a19b131c39b50cb8d7e1d92864c5f90ea1431e25e847509b9431629e85390c9d3a6e2698e9aa18711d421550c1836a088c0ec50bf86063cea85ec4c7105542ee3b7860f0d3542e630880d307fd42de07d8428a16b1054232843ca1671a2c3a250ab8be61d52854c49b08554206407842aa0ff041c21e5079877e033404c50778d921b3c830c5d70b9614527d6c4d51f59411e1858752a0830bd43408734902f)) (q (ReplayFast.packedGroup 6 0xc9481953338616285a96fc74725be0b543b253318a6a17aa997c69d082611728b2c16d22c94be60ba81aea58b4b144e15221899a4882796c52d1e591a4e29e869296e34be45b88ad0a5f319ec97c532d857a05b401a8846a65714f434c4dd5803e09346ea522b857e48aa994c48b1cb14c9e26c87488cd33c5433484baa64b050c012801b022e0ada991c5e126431a243a1531f85aa1d1286ec4d921b94c7629a8698a6370c94773531985e2410498bcf0d10cd473e17f91ce84bf0bb412f531581ea3d8a91bc04d03d547ce4398723246e47ca989c2ed06414c461788736a5cb0f1c5904ec190e64b942508ec0a61f1adc20b8452a61b03fc12f4f9f8ace3e7a879c0ff21e54c2e0da82f30f011ce617a8738a61313e429c806c83af1f043c0825903ad475e24c873697073cb42d292e896ab2d545ac8a6b0b7e2e0a5aacb550b76475a5aacb5514cd1f561218307248e1f5414a530786021a0c3a2530586020ba2981c2bd055d4c060a981eea4d3163493452ff862a136c33686130ed14bf635f8768a5f716c40f752f98cf22b0297bc47123c12dc633e8b708cdb136c28a91b90c321da2129c66d0832094a97ac24f055d1e0e2538782a5a308b40b683131e514afe18592be8837106c337429384860a4a577d2d115dd4bce395825105d14bc634084c501fe3bca3a7c5f30e9d4bbe17692e2a5cb090c97252ed85ea433233bc67720914bae09e813f03514ba627c86209f97043c7e552e78bf239a2972c7230d5247ca971c30b063d4b863ef88731f592bc6183830b15e14b7e277874189921d0291fc6630dad1d062ef86890e813f6618a923e8e8f13243a387450b9a177c7ec52dd8cfa097a96dc55d0a294b6626485d9200d3d2e20a842897e711947a54bf197e22fcc3c050fba1f6211a8efc31523bd43ee1718fd4a11f184487d42118422423a7e5c30f0d5e3f2c7734f438a6a3d0a96bc24d05d14b5629981eea5a71f849234b878a5e1a4a5bbcb7715de2bc25bbd2d1170e1aac5bb52d18d521abc5ba52cf85de075a30dc6150c354b362cc81b083b30bbc0ec5253850601341404b398502055c2f545818b020d841d64b2ba4a62cac23e8b38a59718448354b558b862d52964c3b70c3e0ffa059c0b31e7d4b1e2378b0ea58b043c50352c38a16140c36d42858a6a17a20afc10302be0a12960c5690db54afe90a8754a57b07048675113828204fc10b4ddfa12a444a69dce2b1bbe075469d52bb8a7217a2826c2470d1a1a148d4461d8e5a413230bc6170c3a145295cc5030bd1444e10c911302f200a28e4c72b23914ade02380490509454e17e868b22a5423e049908ea56b11f45b152b38d161dac87a510389960bec88152b18b321972768c6ab1da14abe20c84baa43f0bec081921ea55b0c8c95452ab8a1a00a2954c2ef064146b60b191aca54f04f40a18280a54b19c407d90f29e570ffc1fe83bd1e55432e18a90caa54709fc29e8282a54320e42ba529f88f60ce4213929d89460f3a036c1a9036201b47a4529b87760ba294cc4c90bb2193a8c9c3110f8a464a94bc30b06414a560388114a3e70c3443987d123e60aa2949c6bf05614a4618885f9040d4a3e2b88640a51b1a3434291a2a517159c36b528986ce0fe2943c5970cbd4a1625c8095077a4262941c47d020e04a2933c55924cd49ee309927aa5033f047a450c9861a432293fc5650c4149f626d87490eca184c8dc527b8c32443a93cc36107f949de20b86b70d0a476293ad06124e7475428a4aef95de1a9c574527186e634326c0ccf31b02047c6d5526f90e63b9a936c64907f949ae0358114a4d3160c28a52678ab61da2932c35f24c7135c1fc526185c607aa92fc3111f5909ae13582e8a4bb091c35f82aea4b71c140d65259866e10a292bc4d5206542ae8558218a4ab03149185253890a11ec5b752518c1a47e2927c4d7062a1b4491e524d862a47f2925c0c52493132c8035233848e4814788872b2465491e183831ea48b0924078827ea4870b8c143524185e21cd291fc6d10ed148f63068768a4771a2c91cc77121e948de2508752a46b176c3b8918aa1931aa486451f3a3e61d42919c2471e220c4c39691a8a463054411d81eea45f16541d7522d8ed61afc08e8744a4571a340ab8284a1d343a417787c122b148a6327910f03864752913c2df0ed148961de86130b5d488e1af83aaa0ff1a7483f473d8e7a3c5488752219e2a3dea90fc15504fd48762d8873b03ae051414051fd8c1a47f290dc4db20d548662ec8746a42f0e641fe5215a36621f2909c35f07f9484619c83d0a41f12a425a83e88caf165c32b520d8286474a905c17b1e5148261e68e6ea053129c81452078e5a06fc174520585f205743468280a327464c10252038be61962900c2dd05aa0a0a8efc6bf23bd473e06291cea3ff1a3414251fd89b61d228fdc6711ef147e63b7869aa3ef1dbc3dc4eef8b6219c477751f58b2e08ec0a881a8a3e70b441008294a32b46d48ca51f19e061cda84ac0d721293c3e1248f0ea3df163c346871a9ccb19e423e8e64a207040c88151ed88ce2dba8f5c691050547a6080810300513dde18a82470b2a1dbc7bb869b0d7e1c641a086010c0e0abc1588fc11f72009c08b51e78b161962790c4251e4147961848998a3c70be4171826b03d545be243916ea3c3043c09451df89b6) (q (ReplayFast.packedGroup 6 0xc6417453ab896612e41ff445589ae11529d4c07906d54e9e17d86510662174c2e3873b254e47640d793a58ad614528ffc85d23fe0d4a720c1431c8149ce8cf836a9c830b8c12592729c7338e41ba8e40a4eb14540df9274a70707f46af51598e6e3c0c18591589f7f3efc1a9804f026d33c69c08d072706347a675ccf119d20dcc67553a389f20daa9d0c2fd0c9d4d269a4887aa31b463427152818cb20d44304860325013fa67f48820a73f134c823539d877e0fea9cdc2dd05aa0a029ccc2fd0e7a193a9cbc4d306163dfa9cac4e527270f5c1615367a6ce1dda9c8c4cd0c9d4d9e9ae84cd066a4d9a9c7c85d07594e361858f74a71712cc25c83f8a7130a240d75387931225d48868984a70b0e34755528989ae4a229c0d3811d6e0dd4765538386e6343a9c0c381071a3a9a57dc4bf097a2bea542c4bf097a2a129bfd0bd133d259626084bd12c94a5e1789296a6fb2e749bdc12318094a1617d91e9241a4a129bcc1af0cb244d47a453778ad617229bac1311e2a47a29b9c52f0a660a029b8c47716394dbe15f87769617130425e8b0a90f30bbc4c3429d90f20a72581c47708da2c0a74ac47708da2da2709cdaf1d2a0a44709480390061f9a9b6c4bf097a25329b5c013002a4da617e9367a21e193a802c4a72009463e269918ea6cb13241f0514589fa45129b1c5d30bb20d4a9b0c2fb241a0a0c140813d23d14d7e26583e0a6bb1ddc72584cd097505fe0bf8452a6b704f409f81aca6b30b7414351bf827a46fa9abc5b10cb14d564bf8a0d0b8627ba9a9c0b900514d46280850f0bdd44d627c9134a69f120c23684811669470e17c91c2a69b1f847819240a6970b543b45209a4123a1a8e9c11901f146fe09f81a688ff166423f83b1075e0a2442e82b90361444e7628ed3070234527f2d17705010d2e29b834a88c727344e789b913b227444e986ab08c53efe29b91be9f430f345204e558e52091c7d04b018a761a4242ac48308ee1204597447985de0bc4475440389824902124c4c1097e2c02049c23f0492136c306840307fa0ffc25583bf01260bec05d81371e3605049a540938c1a1dbc3b6809304920ff426d83ff20020efc1de840320d60bec39484792696006c2808f251e8e17bc3ad86592202166467144798c1a024c12484db07fe12ac1fe840305f604dc05a8479062e17f4889821902de3efc228811888f3183426d824907fe12ac17d813701ca02d43b7876d01260ff4800906b051211fc23c834d07fa0a248008e3710a935f617d8cef9e4a474c174485590aa34f47f248559ac621546be8e5519de38340179044a69747a4037812f01d94d2640884e2a68f3c341614e1d83fe07ec70e5345840639529a1c50509f21a428e5c5dd2495401625583f88493038c124485785e24012124c249206a092404984db0176034406f88569c6f120c23b8a0090af05449188f1b0c9a0b7c42b81aa9a7b0c248e548559c8e33bc1c38e3688f3377c4e7897713b2276c4e886790b8642f4435886d08fe203c40089cd080a4a7a124c249062e0c1404982fb0eda1dbc30684db0e52036c07180d1019a037c8aa847922060edc26583e707c612ec09b9009020247a49328513083911e68aa8d3d09f611e48f485010a1e17bc32c85991fca215223cc2fb026e3f9423c4e6385de0c7a23cc4ab16ce499423c4d3da2aa0bec69e91e90a2614042878897114e231445f88a110fe1a442f78fe50cf2170c7314d3d826e12ac1fc8289200211fc69e8fe5131e27344e784051c3207f476b4fe59fca25f44c28987267f461499ec2f11e3d3f96110899f1326170c88d4d3d9c8e34f4677933b1fca0d3471b83870792277a23fc599035621741d8447988f211fc78692a89bc734f40ea8de2a4870bec28591bd23910926071824890ab0b0c3f08f0308ff215423c90bd08fd0a5618382948493183426d82fb0e523c9406980db01a2033406f915523d2092227dc48308ee2c22124c60d09b61da4049918122aa0bec3948f250eda1dbc09b84ab07f2159c27d91eb049200a40aa81a689f7183426d87692302455417d87291e4a1db43b784fb0496099492181aa89f70bec17491bd0a1613ec2d486910cb20674143447992f225f423c8984a3970c1c4c651c186123d9495489869bbf130425f8b4f897a2d3a23fca1f08fe27a242ac9ed08ea27d2049c60d09b60c5417d8729048e0ba404991c110aa0ffc1de823d046e071a42ac0932382136c30684030ede1db418a8769267e1b3c36482fb0e523c9412382e9267a04046ef8855038e46e4830815d2395215618a84db0c1a1dbc3b6933d02021da4364924f083a0ef442a5341817607ba8e0c3bf2681024e17d8729062a091c174876f0eda136c99f933d012603448e0533d862a183426d933d0ed14a1609b8029095203e2049c0d30c1a136c18a87690d92493c3b7876d05f61ca412382e9267a040420e8093038e4a1442ac13110a94cf612382fb26794d0630684db07fd4cfe3b7876d05f6183426d83150ed2091c081933d857247ae141866323d54cee6d28cef023e35f28e0c1010262470299cc81109c92d9e236848308ee2d9a99bc4830dd94cd67138ce7024a35ea921c76d0ede18342c6864d0a2a1a441de92430b5d47ae95191ea962311b42418b10a5bf12a4337528f880e4a3a7bed18309b64b7c2e68f7c864b) (ReplayFast.packedGroup 6 0x15642b281aa9fef152c2bc4e818a963fda6c3c30b09823fa2424c475097a46623dac5f91ee9149e05e83e4869f0d3c29387010df21bfc74b836d0f6a34041bf8e8106ae407a3dad1751d020ddc746434f8a4e1c0437c8591069e34040229136869f1bfc37c87011d2e407c29387010df20d3c740839906ad0d3e37c870100b60d3c3da8e14869f149c38086f30df23a8c2c8859b031a165c0c38e311bda14a40188cc31a92012c2468e8d069e3a7431a81d1017e291a3dac7010df21bfc74b905110921ff43da48498aae016c8158d871ace2124718908d033237b26c3c071205604944258d8722430a2c7a345278df21c0473b86ff1d2e1bcc75185271a02412c3f987990066463403f805b00ae3a046da859b06ad407e0918db48a4f1be4380852701d638c2293d18d0e021bcc37c8ea31cee149c37f8e9722423a340728d4907920cf43f98787203d3ef62ab8fbca03f067c80f8deca31b1c0437c8e770dfe4632716ce7906e239ba711ce2d0842388a8cfd215208d46762699349208d463674b83831d19448673b84211d454206269918ca0e316ec77d506d890613927c6c2ed044e16f47c64fcb84863f2a82bc22725513fc626982f106163f942714fe985e246647f2d1b310593efe42d92409f5f0bc411385bd1fe24aa27bec68b27413dde31e878d104d38e63b58f7c9c670c7c99c87e68ec70c5c3b144638b9a415a1fbc2ed063d0fc6268846b09c109b68208681210109a693983fc84cb0c448c741df9c720e341c08e32815708fc13682bf05f609b404987771c961334055864d0c92193c29782790d0e485c09b80bb016a036c1a983fd200215742cc82b903221b5c10c8319273204645b393b308c502ae0498777099a392c17d826d01561844322864f04f209a409b80bb1f5e0fc417440ab81261ddc725826d0cb2176c39d83f7015602d417d80db025e0ff419881df050e06ac03d920c83bf0ae40c182650432077c9d64f4185764972720c2bb1eed387615f91f48537016c14d47958e121e526b7c3012645357e01d90708837035495e425184a2106a579c03100090f6603383d88c0713348ce446989823d021fbc0930eee19642e384cd1c960bec13680ed026e034c8de906d07e30ae418c42a7890211dc579426d854e09b405d864d24610a9e136823d234109b604982a70c8a192430486030c9611a43b882fd099a4e849b5826d07e20fdc8df93668e7b12f4542426d8d1e0bf439380ed017a0d4c9ad81b1221e1cf4136833109ae3f941d6937488d30a9c32586110c9219142f9809326b606bc8d781b102aa11a406880cd07e20fd41fb8cc70eee35bc19a832f26be0eb46ef8d5f08be4edc36284529adf091c301928d0d86468c20d80289abf233c5428311110d11a615386490c9646bc9ad809301da0bec09787771c3a0cc4153864926b6192c8d782fb01da04bc04987771c3a448426b80bd036205540d78def1abe0d3c6b7889f08d233c270ed28d2346092c1414d6f8c96192432287070df60a0c8ec82472501357e8ff83ac950b134c7f484e088ff11249d442a7847e0a9a1acd39309c10a9e1ac82a7150a485c23f4a85899a0bf4198873b254e2a1406880cd01b647a409b4a8585fa1cec953864d066212bc076812f274e0a0c2b3824b222111fe1538359099a0bf41988a8501a2033406d847f026d2a161538359099a4e8432c852f06621574720868705fa1dc495b8093095e03b409780b504fe0d4c8df8599030e443c91483bd0b5e4d748cf82df099e4d3c9d486d51ece118e99d84631c3a357c0fe8d6e88c72a149a784e1105a1e3c9c384631342398e1858e62854f0d6419882a705f602f426580ed026e0344066847fa37e47a2153c35901261ddc8aa864d256e469415383b11f7e034c23f4fbf8a6e0bec3c18fbea34b01ec0d742a781261ddc1ac833122aa4d4489a836b09ae49dc15380db015602d4795868d26c10a9e1ac82fb26a2193419880ed01a603348f48137095a06bc0d89379234a05541539284a2ab165c32c435987fa03340689005256e036c17d813702060d643b892ab0c9a1cec9b183af26c2455426b9375a69e33c444f52aba42e1dc41fe80d1019a401417d80db026e034c9c58093274209f48bb83ab26ea069a1acc3fd200a0bec06d81370206040406680d1256e024c3bb922f276a4ef4804868d06b217bc9a892aaa76b4f0c32c53758206040409f93750052135c9a7936d27694f0e04985970eed4dde198813f26ed4f0668383851a3d469689a8f49235e091c8d285eea77f120c2368a60a777120c4c2534585023fac13f4e0d9c3a4d14706538f85ee1cd295bd2b701a203349dd864d036205549c7833120021c1c9b0538fa56e4eec32681b101264efc32687770bb24e3c24853bf8ee21c1c9ded005019a034406d82fb026e4a9c8f4832f09fe14341ac85eea7771964387859909214ade1fe92b70e1e400295bc3fd066203b49dd8707256e02ac0d7807b26c14eee80083fca2430ccc89053b993723b9c4ee53b788d224cc2308930a3e30bc48f8446988d211cc4ac539989ae0bf41fe8783233e0d9c1de8f252731485e1db85d926ca132480380b90cb214c406d921720e94ed69d984e1104222bc44388cf118621cc92f53b389a6134450753b189660fea7f2d00109220eb442e8fe504fd4ebe69983fca75b))))) (q (q (q (ReplayFast.packedGroup 6 0x6740218baf00b20654628872d0e5604f441f8c7d006601fc3c987911e723c1c8068cb717f6323419885630a2a145c29c8f97196a0f1c64e4bfb906a048c65d8703195120fe3fa8bdb191a20d441f8cba80c3026415e82bf033a30ec0218baf032a31440308c7d006636546fd91410662010c5d780590e5a1cac09e87930f223ce4783900d196e158c28a921702b239345fd4dfb870e32726fbc38b197a1c4c6544d95975e31f461d8c8d235e4572030c0610fe920fe37e8cbc80c330ec5ed8c8d00b201845e58c9d06f6424c3c88f91107e3ef2030cbdb191a0144197813d18a232741bd806117c601c4046802901e22fec017905e9aef18a43e44bdba42a158c65b81c900b231443e4862f193925260388f5e92331cac39486d50dae10c4145890a92271a9c66a490b9bee3ef23fcc72d0e560cc496d41e387ea2eca0f0c38100b642120ccc3311f3d026604c8043173e30c40cc8c5d242a078c62f855d0ac606bc6328c69123248542b18c690aba319403c8051065e016409e81e1106e20f47838fef207e2f6c3fc8c63072a04945fb80f1005202348498bc08ff30e5c84b47978e4e1b84371934318d5078690a855d18ca4a9c0f041e38332317490a81e318ca161c2c18557926631ba0f1c043173e30c402c856f070206bc0f1908503c3456c63389130ca231ba0cccc310086078462f8199035e319428e8043173e0dd42ab80590f2e078e311891318ce18c4630419980862e7c0f08c5f06ea30c40cc8c4703c615643fc41e3988e30c40f187f98ff231a20f1c1e30c9231ba0f1c72d0e5218840fb8d7683c31cb4395813d06620784632853325b50786618813d0132010c5cf805903c231b42aa83310ade0e340d781e30ac631a44858dfd1233188c312891318cd242e1c68033088b016484841e38aaa010c5cf80330e5a1cac09e85150a72055c633890b10723ce47c58c6083c30cc439684b90e5612cc256872906ae11442b38f9f06da1b7c36a85170b220a2c37081f518c90266021872b05c21ca417282ad013206645cf8c3118ca301c2a581e118da24640f18c5d1292111462f856702461b7c2238c629293147439587291bfa15e431186e11226213c6ca8c66888b152c02c88371e0e3e447b6884a83c7010c5cf819918ca246402c872d097212cc256813d065e14fc7cf8c5f210a48542b08c69096604f419784ad0e5a12e429f8f9f18be010c5cf819918ca24642a5872b0e4e37ec635894902a2078c3498c670dc211126fdc51b22d631824a4c7f505b61c9c17290ef0246318c37a91ea92330e341c08c5d18be159c90a41e180862e7c6188c07013206646328ffb1e0e20dc0f0891906da0e3484b8c5c923345b463590ef023e2fda0f0c099033231946188c071ff63c1c41b854b00862e7c0f181e118ce0e4c7c0490b8e561c9c28e838d0af245b4370869318d5078604c819918ca30c46038ffb0f6e3ce40218b9f03c607846338bc11292317495385191862301c7fd8f07106e1a742a5890b0aee24646cac62518d1252601685192255244e3968727122524662b1921518e9244e0f192ba921b1b847c38bac83373e448084197a12e2e8a077c5190c4a15d204cc2e505c20ab402184b3096e04f40d7853301de065c2ac855d08ba31b417382e1042e0b941568c471862301c62f8c69052210e404c4197827a0b9417082ad008606bc29980ef0e5a1cac90a85150662066c486870f0b36065c64b8b9f06ea3172486c4b3096e0cc422e82e505c20ab44898197123224345db8c9506ea3212486c729121a0a446034919973630d41ba8c3292270cc41b6890a921b246448686a7122524ce39387290ee5242e6188c0718be20d4636419b973e301c0918c62832f12cc25b833108ba0b9417082ad0e52242c49989490d5e31b2077c72d0e5612cc394855b0dbe1b5c28a86ff2239010e0cd91f5251a010c07781970ace485407cc0f918f60e1464d419781de318c1be8c5e81df0db4077909718be0dcc62e4043a51a47d41b68043212e4aaa021d25d23ea0db425984b700de010c22b8dfb01be4eaa07cc389071e31d204cc1fd14ed010e92e928d23ea066c0cb818500de0cc402182e709720b9425b813d01ca037c04c802901f24adc9918c85186631245e18bdd0a8e3652991c38518c14ade29f8832a4bb47d41b6819b030a0b8417292b706ae0abc09a925d23ea4a340cd8c5d0712318a92ed25d256d4af63738c6ca56f4a348fa92a725574aac1bc838518e54aae644837318e94a9e1b69096a51b067c0cd8c64a3eb066c0cf91f518c94a0662f8067186147d606f8185032e066c8fa8c471e0e30c47008bdaa4e71b9c631525d8a7e116a8fac19b032e47d4623523198aa18ac62652298c56312c2b18c54a3eb20dc0cd8185033e47d463252178e5a1cac09e92150a2a31f429e83dd19714856396872b027a0cbc29f8514a3ff148421083c7067947d639684b9096612b409e91f50662485429f8f9f23fd48566188c5d0a9648546fe51f5a3ea485c62f8c5d0a3a409463052178e5a1cac09e832f0a7e14542b091ffa3fe31b4373857b242b18dc63051ff98c631b47ff916d18d547d662f8c690ff230c28d7cc8d18fa0dd45d751a58a3a146c641518d80ce3a028bac1d11f1d44de02f81fb1d0134d60e88d3488d310242dd8468a0a314741b98fdca03f) (ReplayFast.packedGroup 6 0x30fc31684b3065e04f429f84ad0e5a12e47cf8c430726019461c81f9072e31040b5916d0782408c41d4065872648542b18c3f09660cbc09e853f095a1cb425c8f9f18861b9c7b788390f3a048c0928c0317de03c403c82751eba1fd4097808903922ef401680a0805f0144021808d173602640ca8c2f00c206741aa805b005e0ebc61b8637019100be61b81f91882146c1c0805b242a01442cf9025187e20dc41e85611f223fbc621806500fe300c017909d17dd02360308043011a04d44a4808d0086018413b8837026a2e9c033819a826b02340218099032a2e740308277106e3c1c7008b9507ea02340218bb31772010c04c8195011a2e7413b88371e0e403400081fd00c218b40cb82bf03c604d45d6883b0f9620e479c8709176a402c5d191690fe904d60468043013206545ce806104ee20dc7838e01172a065c2a5816705161c0c5db8ffb026a2e5a0f1c08d00860264030819703c62eb43898bb883c70e3c5d44197808601842a5808d013206545ce8277106e3c1c7008b9502ce0a2c3de8f91107224345da851b06ba2eb41ef8ba703c60db41c4819683c72ed41458aa5176e19841988bad1e7204ec396872b0e4e04f40f192150a2a2e8c29c832708422ec48248b730b6a0cf20f1c28b154a2edc5ce82e705c2158c10b8bb303c607f41b28a80954b1cac394928a87bf1ca4033837d0aa63ef48338bb686bb0184021808d0132152c0ca8b9d04ee20dc7838e01172a059c3de8f9107be2edc7fd8b97154a2e9c033835d1ab92a9622483f503c72e7417382e10e52085c5d981fd154a1abc54c416782ce212c0fe81e3174d1ef613b88371e0e010c04c8195011a2e7403086e1121a2ed437186e9176e2eb41efc3df05160a8c7f08b9687bf1cac3949171109e2e9c8098bb284ef010c04c8195011a2e74030854b0e5a12e425984ad027a09dc5d1832f0a7e1ef437083df121a2ed428d86e30aee2edc7cf89499f4e2ea2486c72b0e4e2fea3dec08d008602640ca8b9d00c21ef41ef857a8f7b02340218099032a2e74030854b07be15d428d8bb503f21a4e5d4838f17590f7e31b8ba884ef010c04680610a96147413b8bb507be15e42d1c38517510f7e1da8bad0e561ca437086e3176e2ee41ef8373174e11162b384470da90f7e39387291bfa188c3ba43b58dd23e1a13bc08d00c2152c04c80430e561c9c13b869303f22432046c061011a0ed41c080591ee10ed60468f07106e1ef47f780610a9602640ca872b0e4e25241da853f088a485429f832f0e5a12e425984ad027a2efc28d85a318ae324c65783930c6e3e7c2bd86e719a10ed61ef83b497a7320c3748c7a9293023478388370f7a3fbc030854b0132065409e81f912920cbc29f9215177e016428c851b0b46324c660839321260e5c2468bd0977f2efc1c985770c6e48a25dfc72d097212cc2568c4d1912328c7cf8563194a3284371862d0ae9252604c81f9011a3c1c41b87bd1fde01840ca83b5a34a0ed41c98877871a31d21dac54b0aee0ed4624863718e9023602c80610132065404683930702206e6268e01201a19ce6508c8907ea2f822d1c51b194507e6395872704ee1c34349408d81320f7c04c819500c202344a481f9107a3fbc1da805901320654030808d129220dc8068e0119022f741fa8f8518e50ed6019914083f3469402c900d0a9641941458bdb0aee15e431b86e1194645b42d18033064e37fc11281f900b240342a59065027645043c98fef1e7245841da90628b471cac3948c85109e32021dac7270e5219e4339881b076a168c43b90c9163525262a5805920ca0a2c3958729189214741ef8c570d3215e48b686e10dd2316462786d722e225246254699806642421efc72b0e4e09dc995408d80c202640ca872d09721cac25984ad0e4e04f4197853f011a0f7c34c8f9f18b245b462b82770d261c2462d469987be485402c8c4b12921a6462b49498a3645b462c856118aa167c62646998a7e1cac393844584ee1a621efd21500b220dc7c883df18aa158c8088c4a87bf40fc5ec883d1fde016403f802d01b62efa046c05900c2152c04c819d201a0f7c6508637011a09dc13a8ccb17fa146c01781e9888a15da046c059201a38045f3853f065e152c832828b0e5a12e425984ad0e5204f44a48ccd1f3e32445e99093179e07a465f915b106e3e447de810f181a01c40464bd38f223fbc7c8883d1f7a15ec21886e10db1252602c900d1c022f9c90a872b0e4e1a747fd856d181a01d40468bcf21263fbc41e916d0af6332c3708692811b01640f4808d197e3d748ad80f1107a2ff47f7908687bf018470092150a96016483280990e561c9c2b08bdf2142424c4a48bd317b645b41ef8bf903d22f1c5f48bd097f31cac3938c9f19822fa631b8d730d250f7e29f872d0e4e09dc0a88cc117a20f7c2f74bd380c2026402c908517bd252602c909305162fa46528bd30c6e01fc0178bff04ea07a412b915b106e3e447de8431021e25246074bdfa42a15842b18e010e561c9c5ef8c9519123fec31b8c0917f23fbc41e916d0af6324c3708bfb84ee1a4a5fcc07100b2424c03f8bc5005e023470f8bf897b718cc8ad483f8ac63232030c0610132067439387290eee32f2030c099033a30ec0218baf032a0afc0308c0b107e2fec63e87f517b632341bd8c9c97f737dc5d7483f857e)) (q (ReplayFast.packedGroup 6 0xaf48724a8186620cbc1d541338ed6008c49d9195110e2324446889b11564c6445e8887044a226a011c2fb02662a042868027003a008c18a86bf0576387c7b38247022e2dcc3838281181e3952540c027003a045419a84db15021c3c244833106660cbc8a883ac9503136c1988333065e2434540889e82673e7c15d801d004e045419a8c09003a009c08a893b0e52143427f832f1b764acc26d8f151f1204cc2f38d311bae0f344524f9f804e00747d38315022a3e7c19ac331066a136435e845c9f4f087400e8027022e387c7cfcc09004e007408b8db49813302444943c3878617fa7cec3811a093e2e400882692a7136c7c4492b812647f248fc76d249923a626084bf125623a448f491b86620cbc486895312353e262658f1492770cc419984db12753e0626d862107f93dc687a86510c9d3dbe2ed90be9edb176485f4f618602176c3a14f5f8ade1bba474c4c911d13d7609587a70fc60c7a7a0c105026d3cc633d82f1103e3bcc43882cb23653c86199832f09963c7605e83e29d4f136c6bb4e7990ea04da736c4cb017a04da72bc0bb1e3537de1858df69c7f0c0c09b4e2d8992454a70fc247062a4a4a6fdc60d0cb5215e33c88569bef0bb497092e29b2b388c7134d8f85ea3c748204d778e4e133478a44259d8610940988d8e9ae73ad41e68d509abb0bc49234d07a3320c2c7f24ceb86222a12668c30b231d33364118f03208125664ac84e0981f05440b681c697df0c547a049519ee61372474c333065e439a46fc8df12a2170c47448df8b7616f446f4439887238fa5efc2df03d524365f7890d06620cbc5ef8ccd06ee303c0d28e2c999b2f7c5f7890d06620cbc60781a51cd92f7e5f7837107062f7a657c52522e9303e198832f181e3aa41c78ea4981f0df41bb8eac97df0cbc5f7890d181e0694738836f1d05324e0e8916697df0cc41978ea7121a3b141c28bee98f7073c6a94c0f981e3aac1b98ed2981f0de41b78eb6981b11042144c09821e22ba601d38106fe0e541c58ea897ff136425d4bf986e20df4684490d921a2fe25fec23301a64cb25b9c4db16e52fee13e81ee97f30cc41978bf91a0e343c1b78d1497f30cc41978bf906f60e1c7534bf986620cbc75583751d89254e2ca83a8929b253433c895297bf2434198832f1d4a0e2476381a51cf124364868331065e2f7a5f7cecb034a39ea5f4c38d24e12f9e06d83fc97bf2f6c68183771a092f6e1c183711a1924361c5890c977f08947b24b97847205440f74b7386620cd48ab43ab810e0eaa540d1510755258627084d1115d2566236847712b1252623b848312c124ee30683f8921b0cc4197839106fe3a9221cce57087236922e2c3930a3a00cc7cb8fb30f8d13c631a872509e217123e3c055072601fa3d6c05b00621eb23dec51f0aed077e0ef8cea8f2f0bdc2de84c10e6d1b5e0e78037079605347c4912e8d330f243e345a38cb207bc523459f8a3e40922bec5a525d2179a2abc03f215914fe7848c0689d349cc95e8cb08337037c0cd444580b235da0f4c54b0c6e07a21efc62720d10f768ff86e91e7220e47ce43b58dc61ba45db8bad026a2e7a1aec6e918d50cf68058f31076909de37186e9194a318409a8c9a84eb1cb439386430bcd07e6389877483c703841fd419b89724ec20cbc0db17b9060e0728bc082d716548e341678e26392a0acc72b0e5215a415086d6811b1cb4394820b24fd022665e86e319a501867d38ba907023222021c62d00be1f22017c043005e061c030819b0ad64854044808d1bf62eba046c38d0b4502265d18c7d072631d2030c02f00c2060c6304061805e018409e80890a7a02640cb4089811200bc0c18187027a02340b3819b0ad6026490a851702b2055c0f181f90c6215dc41c8f3902d631720fccc7d181600cc1e38057224d078e7268c6518ba31ac5fb86311e41066e030802f032f060c62f416b80663e2a0b3c02f0306059c29c8c6682cf01840178183027a317c04cc72d0e560cc49d2408d8112018401781830302061c396872b027a150c90a808d0132323465a83310a72145204cc02f030e06040c180610112150c90a8043027a023404c872d0e56151463385390a2a0cc41d68c911276191464b409980c200bc0c0872d097212cc256813d013218dc2a38c4b18b2314c19885391f3d0266030802f0302061c3958c51191a32d431783310a7244f465b408d811a18d43188c50811b31742748033078e15f2044c02f0306010c5cf4061805e060c0218b9f005e061c030818318c9019631b862b18a901860178061242a15a4396872b0a7e0cbc7dc83810a92016c0c18181188e31a4636862d0f2e3d82030c3810a92016c017818318ba1a648288dfd0dc2188c2ab402f808602640ca8061011a30bc5cd802f1866022461a816710723ce403241678a3a409461b4065811a01840218b9b005e30cc1c68099032a30bc0448c35053630e40fc8c4100ca20f2044c38d011230e40fc8c41026a310c8b68839107a3ce4032cfef00c904d639587290e061112044c331071a1cb425c84b3095a04f40448c431f3e14e429e8c3d188218cc82586e91f6902261c6851d00661cac39385470dce44ec3df883917de3ce413a900b26563102032c03307ba2fbc0268275020a03c48988c02805f010c0468b9b013206546178061005e30d461b92150ac6) (ReplayFast.packedGroup 6 0x30b401d872b0e4e053c6af825519a61c347eb41e5808e32cc092888719aa31bc0178c2d08fe112427c90891066334c600916d1eb2357a092c36b177204940178c2d190e14ac01f80471966079462d81f3197a1f5c609805700fe457c3c981d11e7233247cb83c1008e32cc63787150aba1cb4393852d0b3a064413a85ef0c46311466781c90f9107ce1b58bb9194e079462d8125005e30b4643852b007e011c659888719aa151c0f486371bfa311441e8d331fde112403f805718250796653812503e62f541b58bb9024a00bc6168c870a5600fc4438cd518de06240d18c45197a15540f283c10b8a40845f5862b07ea333a0f2c88719aa31bc0c48c450aaa068c65e8125190e011c659872d0e4e0fa41e38cc903ca44d42f7847f0a6a304c04482aa87d300bc616852b007e1c9c79a8b252042072431185bd0bda33220f9cca7190e00bc616872d097212b4393809b079207cc1f18f35039208fc27f85ee86d704946438c6f194e0d6c0d08c5a86b700bc616869906b504966438125197a0e146534125990e04945dc8387194d04960d28c6e808f221c66a84b305c20b9425b845f024a321c0238c1308ae10dc6998c45056e0a4456d8389071632f41d08bb8808f049464383e9002a01e44438cd5024a011c65e855d0e5a1cac1b588af0a290dae643852f19a61b942108591165d011e0178c2d190e00fc637872b0e4e151c3738389067a1efc7c38cd3180220e413c80f107d6011c98e81f2824b0dac2ae8cbd1136221c1b5856b0aba213c03c802f185a32f428f8c4519aa44ec0928839106e2ee47aa8f07116d213e66a8cbd0dce311422f84b305c20b9425b8c1308ae0adc21b829115d60484427871686d7117c4438cd5005e30b425984b706d632f428f88a5227620dc78388bd1826115c7fd8d33188922f64438cd506d632f40178c2d0a3e229489d88371e0e20e47aa8c6f00f222dc5dc803110620494622813f0132062429b88e8824b00bc6168cd5197a147c89d88371e0e151c02c812520ca448460048b798de00bc616818f188a068462d8e01214e2fac06c8bd4914b0dac44d8cbc86d7005422f888718de1cb439584b3096e14c47e0851506d6115c45781a5114922be0128c6f126a120c49e88ab857a0452443cc6f026a0d5c6098887197a32cc63781a502462ee2452cbb90722329a443cc6f026a32cc443889b871e329a443cc6f110e2ee40c78c45005e30b428f889b1fee20e47aa80eb18b603948538bd4913731bc1ab8c13026a32cc39386e10dd2334c0908ef91801221e1ab8c1318de04d40918cb2909f3fac600435b81ca2f521a7c5610e561ca442786df08620d6c1be834f19790fa61c18ca683e7321c664802f185a0b9c25c82db095a2f540f983e903aa3e82288c2e305b209fa286c1cf214913fe2f6853707c50eae39387290e1e1dd20fcc7270e5207e2057c015015e4d4a19fc015016a3782013cb03004d0cce00a853922790cc6019833f00fd0cbe0088fe282d705ac1978d4f078e352a197c3cb079a3aaa0b5ced51aa60f2475c4027960a119c58740238d4e411a00ec30b09a613040114015803a22dc49d801512ca009c0b58961105a1e3c27f889a804f0cbc198833324c5005600e8027002a0c0c26683ab247604144788136875735dc1d584d709162a021d5c491075505ae0b5894889ff233c464842586160bc418f401d9156109427f8511116e0074443877d0d2222f4790850d09fe179c00e88c31192229433c9070910f3a9c212c8b712a6233c45b88af084a208443988b7115e0cbc19883fd01a6221c45e4425865e0ccc8cc842524ca25624a9cf2126d925462ca8658910f233c8198886853b090c14e493189a640ca3dac3110f6924a605d81ea9243165c32e490d92a23a6a212c45f121a109248dc0d3043123c6197833117cd23b60178c211836108461448e99992074462d47898f121cda470c02f000a074462648df85ce34c244fc3790726340a36ec4c5082a03fc136432f865e22da0b5c45f121a05ac212c47712610cbe19788df11d2109422f8483123624a2212c89f0dba134c21284dc91bf227c36e8f210be64db49c6489f9e42229446f8405113d237e36e8f21065e17cc30888a5110e12fc1888a8508be05ac4a4488d899a3d023aec21f05851b76197893b119d109619785f3104221cc21245078a3a00fc81044258eaa0c2c188861111e10cbe79088b7065e229420488bc865f0eac283875d11da223439485f312a643c445b845f0e52237c36e90f1003a13fc288832f0d223bec212895d1242255c470475d8eba141a4abc227181123b6283888d11da1ca436e48ed8a1a13fc19a85ea91bf237c4b488ed0b7e255a4a6cf850f56324a446c5070eba0cbc75a888d116e007428684ff0a22136c6bb80bb0d22179c6a88eeb1dd20f344a6895698133ddc27245079812141c286862106620ccc19780d310ea3c72698c02f03d9349e6938ebe98130eac2f988b708be4db44678c091509303e17e90b298130c2c44d48af89a6233a3aec8b7003a1d746bb877c87570cc419783ab121a227a446c333065e132c06283e2866b13242f4413385e24332011c2f1092d0076013801d004604cc08a833509b62232449c2ed248d223649d8729117a224c446889b115e0bb426892470fce20448cd8f89114904ce09991de96e7))) (q (q (ReplayFast.packedGroup 6 0x30cc89b8bdc807b12b425c83e1043e011c01d802f0236148c01e854103ca07cc31982ab000a328c470803f024a20c49558f5504ee4a82155c01503e618cc10f802f0e5a1cac1e38385164204944968659185214541ee8561184230ac38986e3164507ce00a802f05ce087c16d81ed0e5a1cac6118c9d03a20f1c31a8a4114a623741b78659107e14520f2c015095a12e41f0802f05ce087c16d81ed0e5a1cac2a1851503ca308c64e81d1078e23720f2c13f0a8e152c0f98c37078e24b201ec03b008e046c25684b907c200bc173821f05b607b438481e5007a151c2a581f304ea0f1c52081d11856056460a4275994a056461b41f3870a4aac07c81351949079601d802f05ce087c16d81ed008e308c64e81d1078e29040f0c38302ce32a201ec523005e087c319803d06e60e141c6800511c22ea401f88310f561ebc783884503c20f345e380d917c21c940c78c3683c3087c4709069031e19cc3928c36807b18cc291802f024a00141e3802f0e4e408401e8ef917d904963198523007e074480b411b805e1c9c64f8c25196a18dc01f852b070a046c38481251bfa20e47aa814f04aa17c2092c5470a96095c0ac8c3c8237005465a802f0e5a1cac2a08cc10236150c2a58515027e30f208dc02f184a14ac01f87271bfa0cf441c8cab1e723d5404487130aae053c33e8b42808f0644023406783a62eea023c03b0e221c9c39481250236059c388802f05ce0b6c17087270e5206940d18047042e07b413a81e1176632b46508cbf00ce0e4431a88d903e6291a0f0c02f055607946108c39175a078465542ab805e001461b8c9f03a207f431482aa83cb00bc31781e517362e645d881fd03a20aae51588d103e50796017839103ca30f461281fd0aa20164151d03d2119079631784b9095a0a8c3fc85310b1a0f8497281e4854700bc46c88f303a207f460a4275834606940178729189e30bc6268c1718aa2e74629855100b20e4401885a10a4a189c8228bd900ea338c218827506ae316415182ab069e1b943548c57128a14bc3fc434f927a07cc59e42ab827641944848ae515c21edc34f90488547068c0d28b9d00b21cac393828b057241945c387bb18ae20748214275a6f6313a0f9c58d0ff107960178c3318fe2e8c60d8c8103c30744222412580761c4439387292716046e324877480cf00bc61381d1197d011e388864d0ee900ee0238c9700ce00ec65e8c6f034a2ee41bd8ca680cf00ec65e8c6f00ce06446224067802a31bc0238c97007632f403381e50e5a1cac394811b199e15640d18c5b024a14540f0894483cb1c0438a8cd5086632ca0f0c4310e561ca436a8913127904960178c2d0a6214b4643894d1991046e02385f32715022601f8f391eaa155c340814e80cf00ec65e8047192e31bc0178c2d032206946228bb91f7a00c43fe8799228100ee0238c97005e30b428f803b19660df40338cd508661b9c031406780ce333c0238c97007632cc637811b02b231140238c9700ce333c0178c2d0a3e022208dc37d0a9200bc616851f0dc21bdc2bc8cd3107220dc7aa8f911abe3c2442c8c0118262fac07882a300e20f6408d8c450862063c89f8bb880cf011c64b803b19660df42a48c6f0e5612cc39484b700ce31142b2812510d20a840c786f70dbe2ee46698431227e40544284125802a1cac3968047192e00ec6598067188a3ee41be856f18de12cc39384b719aa114c21986e7166e2cd438b868d0ce214ec5578b29190e107c2118ef304860af456d406786fa00bc616851f00ce049466a913b202a154a092c067005e30b41be85490a3e158448c86e11fee07d441b828b1f220d3a01dc047192e07940928bb918de00ec3818159188a00bc616851f008e325c48c8561199e450c4308c5b01c22faa092cc6f00761c0c0ac8c45008e325c0178c2d0a3e0e0448c8561199e02268b58ca68077011c64b803b17720e040178c2d006233542a4851f0ade0ca409c87270e52049462281e11fba1b840448275051607cc425890b19921edc81586a70d423d5427b8b470b6e20c213ac047192e0e040178c2d0062152428f872904ea0d6c35582ab227e3e4c7c7435b92161a9c57242ab839215bc04486e1070200bc61680310a92147c19481390e4e1aac351913f0fee1fec7aa9049107a053c2db87bd04aa33243118f4284eb1c9c3948b470d522b8a0f9c72b0e4e078e29a8690824b011c64b8c6f024a062462d4125802a0e042a4802f185a147c2b7872b024a3f743de80890c5a18cc6678f5b199104961c0802f185a016c018909080773354637812503c6063c01d41e3808e12e425981e28077011c64b8c4518de316c0f9803b190e0d6c653403b80d600bc616851f0ade3ffc669808922da0f6441c80f11eaa00ec60041f3808e079464b412599aa011c64b8c13024a311441a81e586f2329a092c18f18dd011e6378047196604940f28cbd0fae0e8c6098c01034a047c5dc41e5824a011c659888719aa31bc0178c2d0ade147c2a381e503e6300401d8f551072329c1c98bb91ffe02240d085750c6e316a0f9c125008e32cc25c84ad106614dc3b383e703ca329c1c980e5177107960178c2d0a3e04940238cb3110e335463784b9095a079460981f30076300441985370ece04bc1f341f38f563d5478388391ff645b46228cd3027e14ec04c403b805e) (ReplayFast.packedGroup 6 0x1962092c21f03960e4c31b802f03a206ac0e5802f0e4e04fc03d856b013214ec61481250dc21b8c0ac8c2a824b15ec41d8807081a170c59f8b4306a204920e5c8e1193d03e602a8355043e00bc0e581e1000a327c5d4851f006218cc41887ab1eaa3c1c41c80f9186e04fc04c853b194609dc2ba8547055507860e5821f008601540f9863703c20fd432c8a47071e07e45d641e18396087c021805503e608ac699856b00f60782115c21f045300bc0d541e1802a4eac396872b1f7214ec5da83b5045207847a442298c6e087c0fb83511f6229b41c787131759078625984b703c107ce31b821f005e12cc25b8393148e06ac32c807b1a6615ac0f1c6111e9207860b382a1053e115a0e5c19700aa00bc6118c9d196a2ebc31a852500623e3c3d587af1e0e21143e5822903ee3fe41e09069196e0fd42b18be309e230ec03d8f49057a392a0cbc055043e010c25c84ad07ce019c0cb8c9d196a2f2c31a83cb14a644a432c419780aa019c25684b907ce087c021802f032e072c5d88b930796078446e853b013206aa0e5c637043e0e4c0e541e18c6e019c25684b907ce087c01781cb07260e3c5d88bb5175a0f2c1da871314a9019e01781e100ce30920f0c1d1039e2f320e5d1290b45065e1aa821f005e001464f8ba9178e149431990a70a1a1eac7aa81f71e0e20e407c8c37027e01ec2b58f4901320af429d82751946151c6fc40f980b2206a02ac21f008600bc396872b0e4e14dc2f485ef26ee06aa021c02f05ce0b6c0f5848d11bd00f6023802f0086308c64e8c7d0a5600f40e480f9175e0e1c8af87ad00a6015402b8059191a2f8c6058c3b053e15ac8a340f985ce087c16d802f01ca07aa01ec047008631f464e803b03c2011c0218c7d005e308c64e803d00761cb4393816701f232dc3178197039617bc1e0905d0fde201c8a641cb808e32a40178c230a5600fc5c5871f0e4e1ca429a85d51972402c21087f31fea2c745988b330f0e072c0e690bd029e219412c90d705522cbc18782bd15b1065e654872d0e4e0a1465c8421165903e664e8167195200bc61186991796087c39687270e5219145c185ed050a0f0465c81e508422ebc0d58331042601545f14043807a087c01d802f0e5a1c9c021800518ea00fc295819719421514316822b01f2422c283883907823d542f7814f0a6a328c86b833d011207b464d40f9843e00bc0028197194218b42a28c75255603e41c687131752078c85381f3178d078e01780050a561cac3938f55107215d413b81e3194508ae316802f000a31d401f81c910621ebc7aa87cb1072422c1c68ba9031e30dc0fe8228832f31d401780050e5a1c9c3948645032e2ea41c6822b039217b45c18285078207dc651905d0fd63ce478388391bfe45b4155cca50dfa09d2115c38d0c8a00bc002803f0e5a1c9c3948f3510620f043d587b11eaa15f42f38f070fe220e40fb85351bfe328c825916d19361c4c13a419783ca046e01782e709720b6c25687270455010e01e821f007600bc17384b905b612b439380430236065c32281e504570f8c8a441e585ce0b840f280d9031e08520f2c7270e5207945c14197870a065c072822a832f065c2a283850a3a00bc1558c2902ce308447686e91e9e063c4318c1485571cac393870903c5065e2a283850c6e1cb439386990a0e1ef41e088391eaa459c0e485ef0a6a065c0f9c0d92755065e28e803f1eaa053c79c8557097212cc2568727096e2f44044833d0cfa07b45e4411b807600f402183850a3a18dc10f802f0e5a0b9c25c82db095a1c9c08d83e303d644d42f785ed0a6a19140f9803303d208ac2a2908b20763cbc41c8bbb17a22f145de8f5500f6065c0a7422b805e309c34c8bce83e72ecc0178b99007e147439687270a8a422c283883907823ce47aa855722ce053c0e485ef0a6a2ed4044833d0cfa2eb40f6c7131685046e01e803b0e4e1ca43bc86450235065e79c8557097212cc39380890cfa2d0c85c8125857a3d2208dc4b90966458a021c637005e306c28f8043039e2f0c08d8c33024a2e8c1c9803103d10496619802f1836147c092913701b22f72092c0f901b207e432293aa823700bc60d8043039e2f0c08d80e51745046e09f802f183618dc8518c73013214d40178c1b00620e4c0b38bd30af620f47f787c7032d010e00a802f1836147c31b872b0e4e1ca408d804317460e4c01881e9214620c46198c730f5e3d5409f856b01321f2c403883920c214d4115857b167e2d042088c830dd2361a021c2e7043e0b6c017811b03d618dc0928c81031e30cc06c804317b90496173821f05b600bc0f5864503ca063c09241e58e4e1ca405f857c824b30cc0178c1b0a3e087c17382e103ee08541fa8c732556463208dc63702362e8c0f2821f05ce0b845238645031e3204619821703fa289208dc02f18360e4c0188a47106219147aa8c81107215143de403d843e011c01d802f05ce12e416d84ad0e4e1ca40f683e1007a31d460d8c7d18fe18dc09c852503a204942a0870903e6292c5268a4111b629242da83cb1786046c0d58ba302b200c464288310a8e1a7c899411b831e046a0f9c1e518f9049663e812503cb059c07c4125802a31f40178c1b18fe07442928c750c6e12b425c83e105ce087c16d81ed0e5a1cac5208a4711b20f2c32c8515203e2f0c7dc811b81b2)) (q (ReplayFast.packedGroup 6 0x804178805b9f360c7202ac03b0002010c02380c9000e00ac01e806100120a341478055005e1c7c393872900b62d1c0d58af905e20c743ef87e11e0601ec526822d04762a0c5a081b90bea2e34154407b836e16dc8eb82a880b7152c017871f0d5215e441b883d1e0e3fbc6ff85fb037232846138b8d0062053c41887c705e60b4a004c28b005e1c9c3948c15186e30fc61781390a3e18ac07085450f7a002402d8839186a019c621807b2092168461e86510ef101ee39486610d461ab462087091689018601e802b000e00ec02380010086032401787270e5201846138c3f0a3e152c02c81f520ca1b847838775106e188c3de4061807a00ac0038001007600bc39387290a8a018402c808920ca01ec7838c17000a30ac41b862b0dfa456c3ba8651184901860158545007a001c0218001007600bc39684b9095a1c9c60a8c37185e00c431587bd107220f47aa8fef10621f1c0e480dd177a05340308c3c81bb010c5eb800101ba30ba070c02f182a00c42a2862b213502262a2802f0e5201648328f07106e45b403d8c17000a30a4315879522b6309203dc54520ca3c1c41b87270e52147c3de81f500cb188c3708774807b015401580070076011c0008043019200bc5ce8ba917362ecc5cc854b0c56147c3de88391eaa00f45ca80dd00c9019e37e8aa480cb00bc5cc872d097212b43938b93006e05344188bb10392018632884ff0bd1015601580070076011c00080430192037c075802f185e313460b8c5517b2019428f803d8406017c740402b8002011c628807b008e0004628803b0086032465b802f184630ec0038031208a038c5f140078076011c000800718a2059c044400780860004023803b000e00ac0338c4d071e313a015c6e1019200f402a802b01de01841c983851745018643b8ba8805701840708393005503861da8bb4807b1b84626803d070a04d46248c5901de1b8c62b4055897212cc07083fe800f010c00080470076046c0038c37072606845cd40078076011c0008043023600bc39387290a96001c002851f00aa1dd431186510aea327c41c88371eaa3c1c0a68bc701ce2ea402c803120ca053c1458f52800f00ec02380010086046c00380558e26019a003c03b008e0004021811b00ce001c09a81a100a9001e01d80470002010c08d8393000e06845db40078076011c000804302360e141c9800701de06845d140ef8e561c9c58040078076011c000804302361ca439387750ca2032407c81a1176a19842a5813b005e1c7c393872917662e645c48bb10b4203bc41c88371eaa41247838007001225bc493896d1062053c0b4874d05e20c7412c930b0fc1046e064802f185e313460b803d0a9601941c7851f0aea313c41b8713026a3c1c62c8ffb0cca3012064c0c918a2313408d838f0249046e064811a824b059c627411b9c9631440178c170a3e30bc2a586e10e121bf42bc8c5718b220e441b8f551e0e357c7fd8bf5180a03c4114806b1155032639387290c961dd40fc86e10e121bf407580e3019103e6017851f0a3630a2064c4b909660fec017872d0e52158c31081f70112032407c8bb717322e545cd85470a3e017c40640f981f2147c0188125106e046c7838dff186d04967fb85790a8e310a08dc837107a3c1c7f78dff0f8e2f5a07cc02f182a30a46158dff1f5645b2064c02f184630ec65d8be30aaa017c1518bae8113019c64e8ca9072201ee0758bae80cf03ac3498393072a326a021c001008e00ec02180670c960232033cc5102ce0054033872b0e5a3ee428b8c4f00f6331c0c7829f26f901ee6268c4f17b20e3c0178c17031e2e7401887c71fde20f42bd913b0dc2056462c4067802a00bc60b8c4d0e561cb47dc87290c4618c493f8c5304263d6c29b8bd918ae312408d8385007e07945ce81670f8e313c27a8792808700040238043031248c462840438076011c0008189271600bc60b813918aa31442a2851f189a010c09f87270132063c3de8b9d10723d540338031029e312429d853718ae314c32c85a1167e24e433b4067805e305c3de88391eaa147c393803f20420f1c629814f0a6a315c86b8573011207b462740438312010a02ac061193a2ebc1bd8c8c808731446268393031e2e7201ecc51189a0de46254001807a00040229009007a000402284b9095a03941f3834c805709dc6514001843e00f40218047007600bc02a806700f600040028df3184630945cc8c1d00b644b401580c88003087c017872901f2018452681ab024a20e441b8f551f2220c4000803120222e9a092c125193e322431985490f79049631b859f0af61ef437086a502b2325207ccc9d196a2ebc646852506f61eb203dc21f00861cb439385370bd219149c54067843e010c017872d0e4e019c29b848d0bd2188c322807b000a2e6460e8bbb20b6309a03dc1cf17962e4c8518bc480cf087c01781cb024a019c6128cb5191e18dc8514067824a019c025802f03a218d46118c1d00b6032202ac03d008e00ec017805501f2049403d8c2303a232d2092c02f173207445d8407b843e00ec023803d00aa03e40e58637032e00bc1c98125184a147c01881cd03d230f403d80db072630f40178c250062147c01d872d05ce1ca49d58be524fe1f1c0b388470f263fbc57b8cab15be3d5441e913b0faa053a03dc56b1a6601ec25984b703c6) (q (ReplayFast.packedGroup 6 0xccc0f540b1837602c406a90ce851b0ce41e7428589b21d8213bc4cd21e243d412c933084eb19ec7df41e78c32184c0214009870e00220eec1dd03ce0ba2136cdef1fbd096e019838700b2449a051c08b0146427a077c5030576091c28284f901dd096618093071ade3cec2e78042846b158479d85a500a908ae25e84e081870d2406183e28453281425e84830dc21f843f187e706861e9c40883f109c21394507849b099a0c0c11480fb085604ac338867d00fa1d144db80ab0ef508a618184cd026e036c05d80bd01ca012c4fc8405081227ac50e835f075a0ff4936907d1e75084e1788ebb1e1a3572105c4db077a184c1ff42038db6395436a404b80963f1c1a9853b0c9d005600a83f2840300549b041f9802a470a0fac01524e907ce00a936883db005490641e9802a4a120f2c01519dd078e00a8d7c83c300548f441cd802a38e20e5c0150cd906e600a92fe836f00543a3419b802a41320cbc0150c2d063600a861a8307005493d4169802a3caa0b3c0152345056600a927c829f005484a414d802a3f120a5c015246504ee00a91b88273005483b4135802a13ba092c0152279046e00a917881f3005483040ef802a46a2073c0150c05038600a860481bb005436140c9802a446204cc0152221023600a85c881130054887407b802a40c2033c015201d019600a8fc280c700547dc4055802a3dea021c0150a2900a600a80288083136435e8760807708dc10c40018002010a018c4c109a61e22015c0e5026d0006018802b0ade00040178055036100c601d8001005600c43938041097212cc39487790c960fe202ac03b000200ac01880410335011e262826c808304fc2b7802f05ce0b6c17084ad0e4e0b942b580991a6611fc22382b1051201040238611041606c40728f5703d617b42a080450699011e2b58d3305ca0b8423f844705620a2417382e10e4e1ca489282350ef101061728d33088e0b842b5847f05620a2409f80990e4e1ca438385350082011c11a8774808f1964499404185ca34cc22382e10ad611fc15882890c2224ca018c0410002010c09f8063013214ec018802b00ca00bc17282db050215bc023871b1566015402784b71a6612cc7268456808f00ac0008041008604fc03180990a760194033803106ae04fc04c8537008e01ec41c8f55180e048c6338b9f029a060a03dc13f0132145c2bc857b0a8a188c6338c690c66023462340638002011c00a802b0a3e0004021807b00621cac396813f0082022429d85150ad2019c6368c5f0866018a044c0150056147c000804300f6019c0208031027e058c2b7802f0e5a1cac16d84b30e520b9425b8281011214dc28a85430ad215e4229871b106e2cd45a28ab31f2213540ba8c5f1e122b84219830f053902260008c67000200ac28f804300f600c40448c5f00aa3f7441c8f55029a04bc5e04089805e0b9416d8001050200ac28f804300f600c42b78ab30e361a74044814b145e3d5446f823b107202347ee82b5192102263948031156a07445588aa709a60c2c956904680cf000463140418002318c018804300560004033804718ba01ec62f85490a3e0a6c7ee87bf173e20e441b8bf700823e4429f407b8e5612cc39484b70dc221a4274404181e201041f54067800200bc60c8043027e0264018802b000200ec033851718ba00fc03d80890ca2192c6338c6118d20f1c2a29020811300fc03d85170e4e2cfc0468c690a8a0cf46fe902118d620e429a8f5518ce170c8b3407b8c46023463485450c4a0cf4633853518d5019e018802b000231740338c4718c21a640c140678ade00bc0d84043805615bc000802f008606b2032c35d18c5010e0758001005e00ac2b781a8807b1e3c9234031800200ac631838f18c100ae01e80eb00022e7c015803b007a194c1d58001005e3064015803d007600040c6806500ce01ec631855d0062194c6358c3100b2010c3c9807e80870054294872d0e561c9c79c8f5520163e3c62e81c90a62010c28a8c67126e16f44a0407b8062317c61892812071019e015803d0076194c39387290e0a1dd2032c00118c60e446304047805e306201ec02b008e00f2030c015237e49a201ec72b00021cb40308015237e00f2030c7270076000439480610b1a1dd2030c015005e1cb439591bf0a2a157c0d34055805e3064635825b17ed010e2968042808f00ac01d84b909661c9c39480470ee6192489c40478e4e1ca42cb8778808719342f4403d8b0e420a015c00118c9002679e8fb32125001e02c908c800300ec0178729000200ac003851f0a3203e460b87951849001e01e803b0002010c02380c9000e00ac0308009051600bc38f805500ca20e441b8f551e0e3e446ff830d00ce30ac5c88031029e20c412a824326161f4c160829702461c4c6584067805e1ca437e80670db210c47de8c1d00623312032c54b0e4e1ca40324055805600ec0008043008e0324003803d00c200242a587270e52015441c80658aee01947fb4055811201ec015803b0002010c02380c9000e00f403080090a9604ec7aa80552091022601d80010086011c0648007005600f40308009051a1c9c394894712861aa449f82bf11fa4bc4497407b8076000402180470192001c015803d00c20024146828f0a961c7c39387290cc21a8c3568579168a2d1c41b87091e0e2e3c6658af91bfe) (ReplayFast.packedGroup 6 0x172611f85c501d615a43bd813f027a1c2492d41418b8a050409e8301206d17162878501047217aa259c50f0a120ff434a820d0966136c3d18f248b5f04fc2d745b7898e0a7a2d7ce211c3634e40ea83cb11b9168e0028d37079638222cfc729062a3c922bec60d2435035e260829e80bb05bc06b821880170174045800a8af3093486945778d72093c158457384623c8a2b5c4c10cf6216c40f456986064e422b1c2f7044e4d1c39b40d5862606ec10a81790e4e0c0406a92d700f503561808727062606ec7b480d48aaf136435e876b062e1d922a9cd83023e33ea2a8c5d90a4d149617687d483370aec0cd44b1844214921f9c4b107e5077601781dc8187132c061402389a6008a2a4c38517d1148e189852282871afc0a142d98eda0b621b5c6431e590aae18b836a8023004415545458576387a0a6c2df0299075e17981d68a871c9c910453f8e46464a0cdc313033505a626b81688a4b0c2487441f582ce07d2291c23322c90a4e176829283970c540e5451f8a5a4c220a5c2bb0295146601b8cc282b30c540ac414d85ce053228ac4d905461d92286c4d72595141e3b6921889ff3f9427044f78e4e4c1227ac13d028213a2278c8c51142223c6ae84c723e21f82277c31705d113a617f8928891b1aa48f944798dea1d82052c037014a3e3a232c52b04b5100e121825e87e712d41f6845287b30c0c2668f7084db0d7c136435b84f20b02156c2b906b509ce262867908ca3efa114c3d905964bc20a1c13f02860c549814021827e04f415680210ce209cc15f82bd0e1606ac07283f31166225c114848d063e1f84781840309d224521f9c30307e509ce01085010a261a5c44b82ad00420ae4338827308f222cc114831f0fc23c0c20188c484e70ab4010827304f20ae4338813f027a133409b80e5035615bc22282ef10fd1116114831f0fc61e2c45f86ef090611f44ad43eb8906443213ac475045508a6183888e804313bc1568897117e21fc45982751c96120c1778143027a229c01088c5079a0c0c26683050c9e0c7c1f585b10fc21f8c3f382870f820d0c3d3881101f613947ae812900ae11144248228888b0c1425e887f05de1db418b8883088a06d4874849709364b3c00484288043004c0a0801b00424cfc18282cb03c64bc44444275917e120c87a88c50982361c46582750572223c10988a684eb22fc09f82c111120c541a082750d3a4c921f5c013004a041415684ef0582225c27a83eb09e213dc99f88ff12b613049a683f689ef241407f896289eb04fc09e90f5079a0c0c266864f062a04dc3bd80e50c9a06aa278c13f028204f41f58d7f1af213c499f88eb044e08840e8896711f6362c6c886450626085a278c8ff12b6258c2608f3089df225c15682bd111e13a615682bf091a22cc0128013060e491c3ef87e110e63c0c444887f048613a44418221036a041445380ff17e113a609f84e91196034c26990aa89d304fc0a08317042e0f3430788c50f2e22e2246c2ed05de234a242c723036a17e48c943f188ee08aa1f4c6eb1fce0b0a156c2ad237e021c44e42ad87e221fc1568897237e006c06f80e525d605040128115108e1424280836d0b3a04f444182211a76193471842ada37e037c072807d25d60ab444b813f05661424280836d0b3a15bc17788bf090a0fa4246842b0442220c307803a891b04fc159888e87d30fa424689171eba03ec4878d87122a12b62668e3e891b232c354848c855b4bac2b7813f02861a7425682ad060a225c45f82ef090a11fe23f831e895b1a7444b88bf05de1214246c6ed10be1e3c923888e88ff3f9c37643f1a37e4bac09f80130282009409e859707e21c1423f844501ca037c10a82d527360c5c246447fa5d6166c1f886f90b2e006c012847f022a4bac1f886f90b2e1c148df80e5027e004c0128143027a0abc16a939b062a1236446877888ff04fc159842b08fe241c487840b1c4911fe09f82b3085624421f8d2eb0b36165c8df850f0a0204f407280df07e238c487a85e91d1a3a746f68d670dae35221f8c6f301be03942878501027e050400d8025028604f41f882d50606085415785e9088a04542158d3b11a90fc623f83f307e221fa1f9c013004a22321f8c50f0a0204f42f4910707e60fc223fc50f0a021a2c2f4910710fe225c1f988b908c7089c7334445888a2344477822711f1111622288d7044a239a222c22104462492215ce2f1b3e0a4470544238be6196a20fc3f311d6239c2dd88dc881b1d5431384e287e70fcc4b385bf12a90fce2e185bd129d0fae1f5896b120a19f44b143eb87d623fc33c890287e337ac71581cf1a8d0fae33d868112bd0fa618588ca87c3043c78543dd84864bc21ecd04107ab21c43c783f6879b1c9c1818f24876b1dec79d43ab8da217f216cc5c707561d2425384b11e760b642d743ab85aa0b7c79d84ab0b5d0e8e09d8f6a86e71b34142436b8c1e1da21aecb6716550d6e0b68f668437086c092821486ab300c6788bdb17f2340a1a7c4d706be1a521a6c721098a1f621a4c1c308c50cf604080ec8667130c94f43318442219a172c4c306720f52170c46d09c10b6e2438fde85a7134411542b58cfa10aa155c01f00320802151c6cd0d8e010a14fc2f120050a76266829b8bca031480342978d7a1a0c0f38284851f110421540d583763d1411782151e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3340688419005108ae11588b4887703ec25643d585fe02ec09b434787aa4c42196c76f00810ca61af87550ea617cc34e8514864f3db42ca804b07510b2618182c9220a10ec25642358eae08d207ac52f0a5a15a206ac4db099a1c9c3b581b721ea43c48c1804b0d061a2406a81e703ea12ec3b0841d0de6006407a84ad01b603941d88268859b16f42b1422b845611dc45442c7a61e0ea41a3814a84570ca445a822b11321304166422b918e0ca445a84d3058e03ec11588a88593013c7f590090ad10b1e44c8327065222d426982c9058d0c9e1818e6c84570c9c19684bd181a08aa287c0e90cb21cec32e443b9f8e15a21f7c3ef08b90ca619488b4885b0bb433e842d063d0fb636883ed1fb10ca621d88c1065212f445440e789b23f6418a86d1060639541239053056e09e42b2820f01220eec07343298876143c463832911310fb61f6845c86530ca446684d90a6e22ec2d182c3044a089c44290351101168e1818327065a1f843f383431022139420488a31cda42dc4544537883e1db487187b9110243d4442869d0ce208841f44329865222b2287c8c11132143c454452b8eca1da4306877c88770ca421d88cd1132231c45a85370a5622b487588ba8a5710242954537915a1af4451814321d617f42d888bb110a168c11280d68a1342f41109316887710ec3b588cc894b03ec736443b919a22b4213d0f521e214d40fa432b8c0e0102167c0d31fd90b3626982c6859312f425f894a858f0cb419584e1059a208416482c709490b36196832b09fe0b3416785fe86530ca4454404b8606133402584ad009e45dc1a985370ad10e9638687130e890ca645a842709aa10c41938329097a14241d28c7718e212241cf843b17410e962138509097a13542188329074a1224645806f08762eaa1d2c4270a1212f426a8329074a10ee2708327065a0ca44108823102a0d0c21d811f08510e962d78c8b074a2e922d7c39707362eaa037c06f2746116a284c4bd09aa1c8c196832b0bfd109e21388c7119a13141968329116a13442d782d3111620844118815068610ec2848107021e23042a28890884f22d446684bd09a210c4193832d065216e487a90f10ce214d4213880b102a10ec087813f112116e625e8303099a0c9c196832b0ed608ac245882110460d0c214842701f619c409b85691f8e31e463b84a48b6f03fc2db4509864e0cb4284442d900610b22dbc67d085916be193832d20821a047d245a3861222122cfc6710ad114ae193832b05e2131c2954543858a3b42295c5bb0fba4332004c22f0011145683992648a271af47ef450f864e0cb433c84c51f4a4612284c679098a109a216c42d092a10ba280c1291a521baa27ac12f246e0412278c4db247912ce241939488eb0ae4816405b86161c8c0da82ef00b509c61388f6288cb08c40708656883f176c3b690f0808f11dc820804710de126c40883f0881b0bfc05d857280eb01d467143e596e22b3c5b7868117090e9e02283a71bcd0f6e1168846879b02f418184cd0bb24a642a8902907ce441c25a9101072e11721d1c4d314090e66510847514090cfe3f388110fbe21cc18584d30982103406b42a3862e08bc79441fb8b7616da0b2c1fb00be059206ac5350b4e010a004c00901a90a5e004851484ef00241d141e78012079a12dc009054508d6004823484b3002412c420d801209da0fac009052d03be00480ee83e7002419f40af801202ba00ac009002907a600481f483c300240f941d5801207a20e6c0090cd1072e00481e0837300242a141b7801207320ccc0090331066e00481ca832f00240dc418d801206da0c1c009033505a6004819682cf00240c641598012060a0a7c00902d1052e0048166827f00240ac413d8012053a09dc009029504e6004813a826b002409c4121801204d207cc00901f1039e00480e681c3002407040dd80120372064c009019102660048098811b002404640898012022203dc00900f5019e0048066814b0024420405580120152021c009008500a60048028804b16c490140218242367a004c00909ea008200dc78f20ad004e0da92908013143c280823f003603ac07480e3047208cc0098009041a17aa004c21f027e04f41f280a5004a253c48e88dd11ee0bbc18483210fbe1f140ea8e21001238220eac1b50b72189c102839903aa339412d8df0873334dc66b84651a9900961f2813d0b4616bc00483cb078e3532004cd751a563564761805f0011004e2808013004a0d4a19acd491d1a0f2c74e4025828608e4280850f047e17a41ed80e3046603ac00d801320ea0cd41cc8024866b143c2848f810d2900960128513069e107439383b70a024d6c25d84db079a0b5418c874505720af434b420d866a3d32052cd51000a35b475a8ee9011614ac0ea8d730149050675f8d271dc60e3468e401b81d2050420f84c91e9a401c1db80eb047e143c284801b046613c410680e307fe12cc13484db07321dec18c82bd26b513c620f81410992401c393873f1e49107e11c81410a02143c11f85e9028702f492441418472225c0a0823f083e1de43be814309e111161838fae8283038c11f81410b921dac2e280eb0a1e142409f813d0ad20f34181859f0ce2083407483fd095a45dc1ad81ad0ade41bc1af839d0a1e142428085130bf6248c47182ef088917ee5b3816b1141) (ReplayFast.packedGroup 6 0x12ac932443f844a12ca1e1c417096a104c9318367087e026464c8eab07863b52451c7270ef643c487a85350bd6142c2d48d8c908308e442048a18bb608f43b8865a913b0bbc923489b8442170c06b489985e2225e2418e32912335744e2488f84424aa2446c2270965222e1128efe911315c499b474385fa1a3c3a148818b7e2202198c2ef066114261788508910f03340e54885a53a10a2426c2f704462132441c23d0be645f47cc43d39046209c3ff878d07a618f494783b30be649944e64881844618f243fc9b913b221f624184d312191d36260874c90ef49dc346804290eb1c4c38781a890d3072c25641618c2641f40f0404982c2013402484ac909f0a247a4860907f91616933884e88b31bf4389845888ab400422b417f851205fc22a436586ca16142b648638bf233aa0bfc28902fd15b6360856c909f03d42ce483386be135c909884f1bde20ca430c76308b918862d285590c861882143c535050d217e23b8b4c84c3217c4da8a0301fe19f4130485f903e3e6433c89aa90b71ca45ff48598a5a4b52428c4d91fb10e7e1af885910a10e761ce839f2711216626b884f07fa0fec6f7845d07da1b4c419485189ae0ff46f7901d08b9213e1af8874909704442bc484987163fd20a9c1530355211e1d483af008a42ba316ce490c663b7c3168ee48c6718a43198ee0908b381c0f7484182a2476c78d483f85123f3422c480d901a265241cc9a713c2011c4f44837899603149258835a0123d32419d1170c4114e60f8853903d520c60bc811320f5207625c92650001206e26084bf151520364cf80471315094e20b8253240e010a405c395071234120fac21d05ba010435e81f48c0b00647a341f59ade07d4302480388121ed23fec3fd10ea082c30c815903c2168c37147fb875201141d747f989b2438a3fbc65d0cb615fc07c478585be06fc3c280630069113e26c845d089e12a420b81590c321b8c9d047f384b60a123f7c30b060e272a3f5c4c903c11f7626c876b219514de26c85368fb726d421289b68a57425c0f742c7890e135c1af8595058e14aa3ecc9a513a2011c4ed47d7940a26dc3eac04714451f4e23b89e08f97105c37147c988ee27fa327c3010b0a1c14371864e8f8f163c1d444ef8e5206ec27745c986be499491185c9075d154e2a98dae8f7f054403647bd8c1a40123ddcdef08b90fb626c83ec8f6f133417f81590c3215a437182350b451eb64d289db103e27623d1c113022200a23ccc995133e46144ce46b78fc2126c1a186e484b3133436086b704b11e5612382b68ba3178c2e880428f1306ec11681ea81231a2c048478787c645fc1f34785848e1b4c0fc477f8e0e1c4c141426b805e09aa1f7d0fd0a923e747524131883209341f7813121a51d8e25484191e81163e2c2858f00851bc61b386c108b11ade35b86f10ec5011e07f80468eeb12d493247638dc615a20d3c2bd034d1d8622a845d08be1a7466845738bb615ca3abc3f713651d3e87a85690bb61dea3a6c2f1272d1d2623b84fe8e8f121c194473f897a12fc4f6473994463dbc50e472193ae3dbc4ed471f8d0219e44d9470b8c1e20ba381c4d3218e19f4410882310e60d0c3a9932f218516060f581ef0a5a355a27bc69d0e9e086226fc1511e3607bc39d91da820b182432e401980320034082446588ca0ba40e3800f020911ce0dd84f501e613da232c01f01e6426206ccb67256a2dd2034c6870112052c2c0927906c2036403483f9095a0efc0e5442d8cfa1bba122c56f076104b63b885db1ec235bc341846480b704b4122805a85b311f407f842c824318348fe87b923060b6416a86b50242026499043d1897e11cc19c84df1f160f42380c2ef092d1bde1778477092d0c9e1b083268d770934014418d86061dac87a8741031a1a0c0b386bb0ec51bd626686e98ed6181215ac47d05691b9e07f81288dcb19f407f90c28dc717842e780428dbf2d9c99445f5857a1a2c8d3425f8cfa03fc12f45b38bea16cc31e46db854a3ca2335c1bb0e520c5c30782e91e522aac3b784f1054b0a9433592c08d3313f460f467b861619ea31fc6990bee151c31f46d78e520edc2fe84db1f0612ea36ac4c109c63cdc85e46c394c21aa451d464b8c96283a258c5bf09611ac63958f688d3f0c2c507422b8cc21acc40e869e801708ac00546ad84561e12351c22b0efd1a8611590488d3f08ac3ed469984561ac234bc309132d01d603a8efc8d27131434087388d231a14346814a8d130bdc8dd41d79e061c8498881d70e651266178830906361f843908faf0b7a06d47c681d78932075a33dc309153919de25e8b688ad7120c2b54203a392080a339c2f508d119b623b84e48cd30c1c4e041e98ede07a2332d1db0a2219c409792fb0e61194e23b8b6a8ca311dc5b2464b94161aa44e0460385fa16c439d8602856b03fc15a43258616089419246498ce23d7a012c4c10062009454246259d763cdc13a461b8b2a338a30bc225058518168c1825883d31ee430686b5230603e40f485890ca9180e1438145259d0cfe19f92968bff0c5436885148bf7168c02145c98a62079a0fac1f525be079a2e2c24f2295006e1859033003621f22dcc76d263e47f22d7c3150d921da22d1c41723b1158e30082d88a6f1b44155452b86be0edc931451589b614aa061c4cb076e135c1a780c30976)) (q (ReplayFast.packedGroup 6 0x288c4fc844f143919b61eb83c302ba0c2433684d30f6a138c416878f06620fdc33f923b1ede25ca33fc983136208e4339c151057e1a2c8ed84e88cdb1cbc3368623140a11dc272882d0f1e0cc439c89888cdb0c2433989b707ee1f9c408866d140919ce50e8225140a11dc272882d0f1e0cc477f89890bea272a1ebcafb07ae0c440ae90ff09c6208443987b510460d0c1e189cf13ae1d1c4e6848108aa276c3ec815d21fe273c36a811b12ed11564e883392476269407f92390ce210ba1ebc15d13b90f0e39f83c30612057422a83d70eee134c271882d0f1e0fdc41088730fb619cc31c8a1e8ce73a6c21289c905723a321ebc3c30612115426984e3105a1e3c198815d0ce6057426984e3105a1e3c1fb83d70eae26142ed867581762e5a1ebc4d309c620943c5882110e64e342f987230966120c74d821f0c9225cc4bd83d712e919262ed874f0c921962339c30909a6138c416878f07ee0cc4412878b0f4e208443987b50c7f260c50c89b109063a6c11c8151138a13a43a7824705720b7c288867101f6140222ac3c3061205742e5815d078611541848a210966225c10f822105da26244db81510bb64d022e5ca211132288a22aca21087e28721e1cafb078510ee5fd84ac8787057487f84e310463c0c4e789dd10fe0c443da8f7513ae17cc1e189db0eee1eb436a824712ee08f4728865d0cb607f42d88e1b1f3206448fd43c382ba277487f84e3104a1e9c43f89d909063dd42f990f9139e1c8c1eb89a5084e135c840869d13a2012c07f83c308aa1c0a213c107022204a40f9843a87af43e4266872709ae012c1e184bb077e21a40e5884b03e507d63b5842682bb05740fa89930612172c4fb82f1112e27d41eb90eb13e50f5e1eb8bbe8b97172c112822113e6107c4bd45cb896627d43ee89bd1dfe0f5e3f388110cda27b20fac15d03ea0f5c4cf82f10b96266c875899f05e2172c4cd899d112e0c1c927898c8b974334437881109ca0fb623b899487af0fb44ce848307ae13943b6841f105a0d044b8878f113a26321f6c7dd131a265423b84e5105a4acc3c7889313150f5e4cd84d9096641b4113882312e21f341eb82cb060e26347ec899504be1edc4c543d7933612cc113897120da20b43c788250f16087c24184d907ee0fb44c541f582ba07d41eb90eb07ae0c242e5863f05de104c44b8a1e8c7f261c44c89848b970c242e582f1112e18e4272845f0902279c1af8599010e0eba31cc2f11fc9172e11e84d9143e225c17689b502a202ec0f784e90bae172c16f825b0ed219143b244138612226a1ebc30907ae104c50d889b1305104e1848225082619cc4c3882d0f1e0cc21ebc617097e18fc33a8a1b0c720f5c7b246758612104c9c9867389ca11dc501463f8612087c1128a1b05e218e4411882d1e061e3c988873507ee16c43389187136118e63e484e48c2f0c242d982250966104c50f45b39436226450c444f844a104e2dd80d683eb05740fa8413037318342b1876d09b20a140dc93268827136420987dd1fb217cc2d982250966261419888e51101104e209876b089e460c309820c882716cc11284128b67260c50c8221096507d60ae830909b20c0420f81f50fba3f6471b84e5105a1e3c1fb861713620ae4123815102b20a020fac30909b207d42d9821f044a2864241889709ca0bb441289b10f160fb60a883ec8b6707d4209c2910fce204471b84e487db1edc2b8922709d10a462598eff138d05764c7829102ba13647ec85f3249e17fc39489cf13b6275c426897705fe1f6412382bb24ee3954902878486772b5c85e8a3882bb0a4412489cf13b6057430690eb13b2120c2728823104a3c0c3c590bd065a25da0aec29113b6273c0ae8977217a21bc40885f709c9057614889db139e275c2dd824906e61b8435e815d093a02ec3ec89d124ee11dc2728823104e1ffc781878d079e3e6419b8339067619d44e683ed06be121c30987c682bb0a4412489cf13ae0dcc35e86e113b616ec27186731046209c4d28f030f1a49dc05d8f9913a219d423b867f07da17cc30c81e7181218e40ae821f0ade0afc03643ed93ae225426c874b08621da416f83ed0b6618fc11c8e4e87db087c78d437393b616ec4ec906d10463c0c7cc867913a10cb611e84d9065a276c78187ad13b20be405d89d123a219e434e8f990ed216c47f94291931e0dcc14843d38b3e1bba1b9c4d91fb217cc92787dd139e275c4ec848320da208c413882506861e343d3888112ee274426680bb0f6e12b44d280fb0dca04a4209810707da216a148c4d9052218343b6856323fa1ee40dcc37305aa06e2148c291139e275c4bb85bf04460f4c2f98c090bef11dc4e843d387a62764227c76b00810f4e11185bf097e120c83683d31812209c412809b013e17dc3c687a7095a4a3c07d89cd02560d7c7d483fd01c638f2148c1f51372275c4ec848320da20943d3878b089e1edc16080bb0ae212b407d8129025601f411c80ed1d16331c1488e10889f20943c587a7137207d44ec848309b2113c16080bb095a03ec09481070ae21bb422e877522291bb614490011c2515c634e86cd0d8e1bac371859e889f20943c587a703ea276424184d90ae202ec3b484ad05be03ec081810120f204a4014810701a20da422741f58ed607d22b8c69d0d9a1b1c37686eb0dc615c433889cd2742) (ReplayFast.packedGroup 6 0x121c04b804b01be488a0dcc1f502c301a44fa809500d205840dc820704a5127e25e870082c30574034816104cb27cc20589de82c301a44fa809500d2081c0b081b904a71cfc4fc84d30a0a0bbc176897b04fa26a20b0c069012a081c4fa8161132627cc39f89f90bf209920b0c35f02c2214430984830606135c4c989f30e7e27b411282c30fc21f8c3f383430f1620441f8849b056a26a41298e55038e46f49ce41618906081c1af899313e627b411282c30fc21f8c3f387c106861e2c40883f10936127c25086e51352094c4bd82ef036a1e0412081608957033411a4253817615c43db84ad0ffa43e444342078612264a034c15d012a01a41038253095614f42028991080a12fc3e99199105a1e3c1988979023620e229ec40521d627aa255c09500d20574103825321d604c425f84050ee212ac4f587d3233220b43c783f714de2a148cc85f3105a1e3c1fb8331114228ba129c409080a2792103c06902ba02540388207090e0d7c043922e840f04c42048487143a134c194887b10220fc44ff4097a42620cc2b0826c80d305742028095012e01a44f38483040e094c4f48d8713d5094e9278a7513d24cfc4f04207837204c424184bf13d6134c2db91990a0a17cc41282ef0f1625e411e864880d3025c04a806904a60aa410384bf1442287c71b8fe885530c244ce42078c1a49941af84d71dfa493c3de84b5133a287c20990f9040e2612129c2530eee04c425f82a90906134c2db8d870a0a17cc1778987047a4ac2154ca23267e2812129c253060a0c24495880c84a7183487c924f06be135c77e92650f7a12d425f820704a60bbc282831f09361f841a18f03217a280c15a89b5012608fc9584253930e4cfc4be4207847a0bfc05d81371e8e117436686c704b603e48f3406980d2025404b81b9026212fc510899d1c6e4664416878f06621d5c13e898480d3025404b81b900d204c6184830b134101a604a8483012e0d7c25f84d7040e01a42db91990be6209493290f90f4e12d4213876080d312fc04b80950372081c24189a1140a012c098898905de0cc428287e10fc6126c1a187a7056a26dc03480ab00fa020c7ae842701f615e40f984ac82631c9c1af84d7047a176c3a7827d017607bc0b584ad0f6614f40268ef71c9a1b2c098844e840f120c0dc835f09ae025418c825309a6443428282ef040e25d2129c1b9063202541af84d71342272c103898905de06d419885050fbe127c25082a9048626dc03480870155081e181823d0bb61d3c13e80bb03de442491f84ad0a7a094c00c8f4708b9025e0ae8409080a279404a815d0812025c50c8409040d18fe2ff8a1b1b0e2872103c2070c0b286c99f89fe812f05742048a19012a05742048207097e120c04b8a1d09a646642828821104a0bbc17688730f4e1e2c31f42078612266a04bc0950e4e0d7c25f815d0812135c4cd83030c0a0c5442885f30c2619fc4c182ef036a088419885050fbe1f8424f84a10f8a1e041038241018e0ba41fd8097038d19fe42887b713fe26c417683f70d6e1412302c9c50c0a260c17781b504420cc428287e1093e12843e087810482090c4d8816182c20334068823581b621a20b0c04b060613341af9213041618640b082350b6a07841d6844f0c06020c7a34605938a02ec2568605019a03440e589b113fe0fdc1218f1704bd181618184cd06be484c3db82350c0a113a2c7c4c10b1d19b626085c185e213fa2c7c2f10a0b120c27f43c386120c2c54642658b6e217c542424985e21bb400e4095939e057404a84051399025604a807121fe263c4ee89d106220fc47b98746812b0994124815d012a0f0c4e790ff09f61384410882310e63c0c87f877713b6263c4ec89d113ba42f418886790eaa220c4bb4459847a45f204ac35f02ba0f0c30687bd2426499404a82650fb243e417d81cb01b604da038c4d706be121c98786bd0a2645bc839826d0832499403886130b1e1fec066802884cb09944e7444f89ae1eea132c15d080a09944e642798ee2032428284f90afe182413c814e84cb113c13287710a01099627d8459097e170487f82648b8311644ee4069a1e2171c2e990f509ae012c034426589c220943d3835f09ae263c4ec831104ca16dc886869d0be626e493290f9096a109c22e44aba4ee462c60785d3013212ac0a592888b6f120c54245b585fa02243a24501890e0d7c87a804b108e488c37980df04d911660dc844f82ba0f0e4eb8409139d09e6071865c82bb05741e1844f04f21162115c5b50b8208aa259c5bb2621116640d89a11fe2267a21dc6870d1e053a13ec0bb0e9e08f42ed843a84f3113c1e1815d1326268425f830b09a646742718825105a1e9c3c5878f07ee262c266899508ee09e493b923b0d163df4607899b20ae25c405d86e3095a0d9c07d82c30252087c08391e308b23de213cc99508ee0bf44d0830b133a12cc44b86a9043e0bbc4c68971048e02ec3a784ad0ce203ec13c827d17be1402227c3c3131d0f5e19c85b687871cfc1eb8309078619b422784d30f6a138c416878f0662134c271882d0f1e0fdc4118f03271a17cc33f86ef136a25cc9888597047a4d5a377c5970236261c4be82f10e9a11dc376c21f004919fe50d89b113064c449208151057e08e4777444f8cda0f5c1e1815d089e288c4fc84131312046c3eb444f8612))) (q (q (ReplayFast.packedGroup 6 0xf7c8868a1c82e3034c0b890f121ea14d43438169029d0f3e4e2822712e90eae17f81bb017614e2196c1bb09d105c63f784bf0b66172c2598578816b20b43c788231e0605ec03484bf003a08dc05a870b0fde0fdc06986110cc200ec2cb817106a203242d89311144626d44f484d3023610140f6c1ed1aba21e492341ed92ea1b544e440b5905a1e3c4118f03016a136418b82ab0ff2183c36386cd0eda1bbc35b80d3125619841fe82c1146e111c9238e83080a26ea05ac237105a1e3c41088730fde0fdc12482fb01a6135c30890b900761e0c87c83bf0c6a072c09b80b501ca07b4055827f030e1972124c5c5136d05ee00e817b04921b94124817b003a1c2c87f83f113a109260bd806913720074410882310e61ffc1a182491e0a277487f830f0eaa274400e85f30cc2273419c82a721fe275c20484bf065a0d944bb85bf07a20f3c04d84a3074742dc2564365860602ec1178f23095a16c407d8884865b00742f98661054e034c87f89d708121f64350927705f606ec05d822f0a72053a124c8230f9a26e4311824913b61c8491d923912ee27444d286710cfd092611b88231e0612fc85e897705fe02ec79185b10e6e0bd408d89a482f701a400e89d9090605ec124826113ad092600e806902f626e44ec8483097e443427289dd080a183c1b2417b9372276441088731d362774412878b104605ec4eb85fd0c3e198434e8889139905ee78184bf0ff2183c3b6832d016f05ec4ed4069803a01a405b82491e0a0e6632483a309a611dc50e826188121392124c6c5097e14dc09d84050c66466422f80d304da1f4a09dc4e509c612042698632816f02dc03484bf003a04ec20483ab049104ee00e813b001212fc29b8249080a18cc71b9198827704ec1ef863e827712fc29b840d027609242028633061646642b985708493139427184d3073104ee4c393bb1b0e262205bc069003a04ec3728069097e17dc05b413b80d212fc00e89d9090604ec05b8008827712fc09d89d70efa10241a090ff09b904ee25f80b7803a14dc87f84e080d3007437980b700d2208c78184bf0966102431187cd003a00241308a1f111a261a034c0b7105a1e3c4118f03003a01a409d84730fba0924177842525c62872212c23708e909264c189892476109a09dc13b03920bbc290853725c6158209dc425130604ec12444258a6e10344c384250ac1103611b831305fe06ec05d8f230a721ac407c80e1241501a605b882d0f1e20943d388231e061f3400e840d08aa0024177853700d2182c18f82cb25c626dc351c25f140901a671b80688c171d5c1858a2088ab11cc4c193bb0a6e01a44c48427a5de25ca206c4bf04c2148429b856109a60c2c1eb82ef217a141450f43d7930a163c4c3426186260bfc0dd80bb045e13a47918145005e07742d88f1104824c441308a1e816f007437980b686cb19844e640b7803a02dc311800906c90dce351879086cb10241b9417ba17a25da05bc8231e060d0c25f89d7016e0f5c06489d10c1605ec1b2847708aa27321ebc9db217a25dc09d87d8816f275c41287a710463c0c1a184bf13b2120c05b8977217a276c03489a50c22274433083d7139901a618184cd0626091c0bc861d081a078404c84170d9601a2206c3130c161b4c01d8795019e109a05bc237062606ec20680b709d2077412387ac80130c4c06983ab0012228a239c3030e4e0c4c05d822f1e2211cc25646bb8196033c35d46f38d8a2ff223ac0c90ee2182c2bf865c82f31c9c1818313048e0ba40e0861d02f605e404481cb08e91bbe07c840c873702ec1cd46ed8576406a372c9d723363c1487f46dd8c3e198235bc571217a4eea359c76d0ff118d611b80d30c2218d4055818f00751a864ed882b12ed02de393831303760c041cd8009016e02b406780291ea2212a33fc24305e64c32330c0d32425192625f919b0f92138231ac0d30c2200ec0c8865c8af312fc50d89c90af2287a319c5b713d517164d18e9b136516de069861124251686069908e8af3102443e421189ae0d7c90982111dfa46f22b9c4d305ee42f42e18865006221cc22f832910a9005600a81d48ae3120c50f4561944642f44c4453d88ee120c5484521943642f44c1448d943e42f44c243df8906286213cca23136e4bb450e4249943626c402389fe82bb01dc08a4097a6fe25c204ace0d2706358a034c08923b1007604b809500d20574246853d0492377c1e189f904f21b842189199150a463c411882d0a9a3c0c3c783f70ac2007492093111aba148433085a10d66214c42186a107be088447a456195162af42fc833116ba046c52b453d812a01a424683c30492121c4fc84d3065221ec408851387e227b2250c2ef05e2295a246c15d00d20924875807104c909e62409370849302540348207012e092417889f684930c7c3f08f0313ee27d475d89ec82c3165c1244097812e09e40b043d788f60f5a051c02d014501a61e0806884f718d4319426b84f609aa009c22300250b4e23082d28817121c28943db88ce1b721cdc3010ae504863b6812080df0e6c037432b8ede0caa186c6b90b890ab60dd83da841b0c4c15640ef862603ba0fac30d091906e6064820c812f01a404a815d03720f0c04b81f5094214f420589f28a7b2c8458e85f908ee1cf2250cb2708162d7a0faca7d08162a2204bc1b902c2) (ReplayFast.packedGroup 6 0x12fc1cd84d3141a09261788469112104b602682470162046c17c84bf00120f442368cd123321a9c416878f017604b450f82bb240a09243ae88448493095412443d189a612fc1e882f108d2194409643d1897e2de420487b515360f160dd85228747134c25f839b8fce2044193d1992336194208dc04d0162002425f832708da0c2c66886a709a6170408d8a1e864f0c9c25f83a3047a0c2c269839b0fbe1f843f388731e0620443aa919907e217cc2408b671d2a2ca417883d10e6d0e8e18584d30906163c8868aec87370e6c6ae811b15d50e6e08d8b7c864f12fc193811b16cd0c9e18584d3064e163c5064327a332208c781823d0176046c0a882b91e3619945be422b81360f141d1404d81620024026822b064e12fc2369199105a1e3c185839b052a12fc2368cd10d5e26c44d184090f6a11cc4c5439b897e11b466886a706162a144d9839b1a0e0bbc4b9439b8ee217cc2ed823d0cad0c9e4d6822b8616134c25f82ed25de13fc3f3846d1022466c32884d3061612fc17684ff08ee1204236845f04562ca419380c8845712fc26982ed06162d9c27f404d816212fc004804d08da4664416878f25de26d425f812d86163fa2026c22b009a1024504404d897e01340968ac905e20e6c683412d8456101418584d3097e0bb497792bf09fe1f842f984771e0604b45068347217a16c45218595047e1962096c30b047a2da40968346809b0c2c2698777009a2b242c78ac6809b0c2c26984bf05da4bbc0b892bf0fc22df42f98f03068e1164026422b8616134c25f919d09c64e342a68823105a3c0c3c792ef12022b24178858f1aba1cdc1158734873711dc55f42a5854a085a1ccc69d041909ae357881681632774058800904d6134c25f89d70812274c23684dd13720ab6937882084d702c400484d3097e275c20489d308da137441088731262263c06982ad0d4209ac191c23302da13dc996426b81a60ab43bd90f521e214d42f581c30a45096685e8a9a82fb42f452f40b18162002488584bf13a611b4270882306863c0c0be8977217a276c91c923b04a719c44d28235a1e627420bec11b1ede1f620afc0d10107020c07640b1897e0024058910b162213844e9815f13ba12fc0048b1109c2208c781882110e63b9c4ec8977137220a485e85f313b61c9c181817d016b02d40bc81c10076033c11a417d897e138435388250f162694375867d13a1057e4108873081a4ee2078d0bd12e902c625f800922162c44270882110e627744e9898f24be2762026d0bd14c24354519401d8b2e1c72004c009003a3c1402689f9009a0f7c058826509a601341ef80f113da11dc25e84fe825b16c48aa40f1861627e2077c6c506260bec15d80ef048e49dc37688310c3a010c08881832546057c0148281038209aa058c01d001202c42ab870b105e185412c40b1803a06ec05d82ff045e07c41d5800907be013407884730b9e04b417680d3016226a493b8869008605a40be412d888e0c7c3f3881113f2134c28940f1825a06ec05d82ff045e07c42d8845101e104b60dd80bb05fe08bc0f885b1081a04b4078c447073100e617782ed146100261ef804d003a0024129839b13ea120c01c832301e20996177897a81e3111c44b826513f100e6117832d206a02ec25681c90ef61d3c1ad91771a9239dc74b80390f66124405480f106da021c3ce8db51a021e4c898439b84a60134004801d07360c8c35989f8864701341ef89f512f60c8c4de4253809a0f7c004801d04a627e48cb84d9088e08dc155860f0d3a1b1c36686ef0942109c4fa4447860e26f2213c48308fe15bc32c85b10733446c4fb425393ee13041cc4009803a109c004801d009a14dc4fc801d0a6e109c1ef804d0616094c223442787be0134224877d068227e4269830b08aa1284213847516c22d3c0b844758982163c7d78b5a88ab0074228c1bb045e0bfc05d825903e21694968444987be013400e840d0a6e12844fc84471bbe05c2223c04d13e9109e52a858f14ad0f7e02689ce87a316c44a842658dba0992191c2ef1d360c8c971439993ea0fac4de436588a2112438b432985e6090c07f92dc82ab05540d84069846e01a20bdc08701d905c6269830b0a0904ee4c28987103e25ca05ac3131f7501a63088920809b0074034817b009a04ec05a832909ca3c140b84329880a102436e89e482e31b7442a40b5862e136411b870b0556183c34e80b5080a034c876892b0cc2058c4dd8525134d02d62728481090602d209dc399097e04ec20286332332184433087d2816b16dc4f3404d82f601a400e80b502e23c14026425985fe02ec1178f230756179a026c82110e61fbc02684050812279450e848709a60ca2026c82d0f1e1fbc1fb88231e060d0c3ff882110e6013412c82950d160d9482b898904660afc2698755002217cc02e81f3083621a21b2c9c5113a260a14ac9b120ae25ca12cc82d0f1e208c781856109a607b2026c0d3097e0bfc05d822f1e4602c419683ab0b624c44124804d24ee21a40b486e302fb05f410c404d845e0cb405d84ad009a096425f89ab1c9a11dc1b2916f0672269a124c151136905c605a882d0f1e208c78188210fa221cc0bd8069003a034c0b8903504920a4477f8409138909262fe869d043e0f3c876924702c60b1414a4171897e1dec3f783f7049205c420489c51432)) (q (ReplayFast.packedGroup 6 0xb16004802501620b1419d8669141a4d5488d433b880a28344cb841312fd0b1650590350d2e283499f89fa8533266c113897084a7134423684e1104220b43c787d10612089428283f7058a26c4768811b1389042e23684d109c22084416878f10460d0c3e8830907ee042c282858f058a26d405b8ed1139102de17f80b68217042c50f424588122232095c301025504fe1838543248d04ae123839a821b286c20486168217134423684e1061218e2060c00f001a030443440b784fa280a05ac4ef0c3e1b6c2fe40b1897e002401280b701624acc588842509a2138441287a710461ffc4108815099a02d4086810b13ae10244bb85bf1372276408792f70d5603ec21e84ad09464362085c009097e009405880b725661334212810d1622134427088270f1a208440a80b5048e012c245897713b2275c4e88409082a0ae4085898f041a41fc7ea410b93ae16fc111928f0c82042c4e6410d962213442708821102a158c3b685b509f2181c13b840c8217021c12240b7816a00244e9846d097e134427088231e0602da058c0b5004a12fc21284d108da13844108823104e20943e887c106861e343d380b1027e094c4eb89d912ee269444a82f300fe263c06985fd080a08cc34e89b921da043c14c407f8b7e4304111809b013a027c94784ad01f604a4095810d021601fa129c76b04a643d209fc0b1084a0dcc4d240b1884a009400480b1060613343b68f3b0ba6048409f8119058247744dc40b1897e1094268846d09c2208c78188210fa202d4012860d01621dbc8fc91fd0f72269419d83050d3a0f82212c00913a51016069823302da43b207ec0fd1f510f4607581ac816b02d41e8800901762c0c01284bf080a274c26884e110463c0c21292b313b612fc4eb85bb0e6219c415f8840884b12fc26884e110422054206c9b913a2043c78986ab13b1101625f89d309a226e44e884e1021e208440a8f130d3a1aac8fb89d887a302d4012800913a602ec25f84d108da138441287a7134a0f441b984ad01f60f7e8f089b887a3269405d84d108da13844118f0305fe08f420f89db01620bd439b876f0b6207c416f91fc816b046c05a439ba40e091c18a82b91ef2022436781751ecd08d618a892a816b009400489d305fe02d425f84d108da13844118343134a0e6c916867104690e6e9288373897e134423684e110463c0c4eb92ed13b502d625f84d108da1384411834313b2269402689d08163134423684e110463c0c3d6407f86e601fa026c67d21e5009601280b1097e002402680b5141e134423684e1105a1e3c4c4889d1395060e23684fe816b12fc05a818304f306ec05d83d0830702ec50784d108da1384416878f1342272c77f8d5d172e089451185db143902d63f784bf016a134423684ff05da26da05acacb276602d2026c025016212fc004827907360f7c02684d108da13844108823102a3c0c123831305f618742b084cd080a288415d8183084a2ce47be4405848e0ae41068fd50d3a041c85a8a04809b29949d9804d05de1a7c18f43df84f212fc1ef84d108da1384416878f07450f7e25f8a65153a19ec9d982ef082608842828f7f17022dfc204923b16f50e6e00480b1004a09e425f839b09a211b42708823105a1f34781878f074626244db856107ee0b0c1658227143a10943518a208747262419889a0873709e45328acb0d3e4ecc1cd82ef097e0fdc28287e10fce2dfc7818811217a466c5c0842516f50e6e17784bf0cf6194c27f4279823609e213ec2470572054413f92a51ef109e613e84bf09a211b427088231e060e6c206847304f10e6e13e84bf09a211b4270882d0f1e26dc1ccc13107ed09f69d9869f016a2b2c08dc0bb04720ae40a88f1b0a2206f40e5808102e640ba05ac3f7009b1f9c40883f116d5009605884bf016a11b48cc882d0f1e208c781830b19a21abc353811b009a009413e9057217a27144e4923b138d09f625f846d19a21abc4ba4025816202d425f846d233220b43c78e63009a02c408d80b5097e11b466886a70d3a00941068970804b12fc8cc882d0f1e208443989311306009491d8984804b09f44c3830b05e24a5c10f8597004909f618584d307ad02d608d804d0162002405a827d0746398c4bf427d897e09f43ef87e10fce21cc7818811273e4664325923b12fe42f474a427d897e398c51d8d5d14c648ec36193bf19a102d602680b1001202d41d1804d01620c2c004827d08ee296482b865084fb0c2c13e8327097e0e6466840b589a612fc05a87e10fce3c0c408919907e2296485e8e952476036205ac39b016a11dc7318a58816b0bec18584bf150a17cc1ef8727247602d45138a9905de05c21efc4bf2332208c7818cd10d3a083412cc259144d0e6e198897e864f289c82b8a9684fb12fc198880314bd046e02680b1097e002408d827d064e11b466891990d5e2084439839b138a24c417c80bb131a05443c44327825a02ec193882110e62824498899703760f461178f1a84fb046c393804d016212fc004827d08da33448cc86a7104221cc1e88f1107be24c42fa899c87bf17d450c43d188da00241cdd2350916012c2ed80bb02d509f60968473064e09f4410432789a612fc193427d932e21cc4988a08825b48d413e411b8162002408d812d09a612fc1cd846d19a24664357882d0f1e09244e4439b89a6) (q (ReplayFast.packedGroup 6 0x8c203fc22705861f8c3d385bf0fc21f040ec809b095a03ec094810711621f943c687df0f8a0bbc184817d0da201fc50340f5880a16fc11382c30fca1e34947831501ea21442f9863b0ade1c9c181899913c63754258835f010e026c1d68f63095903d611382c30fca1e343f187a70fc21f0417788b11332281c238807e818f4b0c8e285eb24f2078200ac4ad0202040c063921321f2033400a40c786be17cc0ac8fdb01ea031c1d6926b073d012618184cd218a012202bc0571fa1086e083817c82770b74095c2e30496086a02ad0f52212158c8bd90e3094e015208ec5630eda04ac08e86cf02750ab6185931a84ef0c2c4cc8981044a17e417781b50a7e1f7c13b42a58bf208947344295837e4892148c31525f90a1e1f28e6a84ef415c18e8225145106e6203921081ab1dac8c180d50c2606e20acc61302b2079c135c25b0b4506f60de907884cf479418f42658ede432a131c1191b55098635f819684b30c4c0b682bd01ba4bd2129c5890bae197a124c14b0fed00ee11b82fd0e8a3cec347868701c2026432e855f0075091678b8262846b08bc79141db899a0f5408080c109b602ec180820b04621d7c30c81e10dc647240ed815f00c908c61ff83fd077e0d8c0e540d5a1ea136c23c80d4845b130c19c85b10b3e10ba103cead1da60e2c68b41719c7634fc1e48e50827f39dc6a483c91d1900f642282e3050d009601c813f045a05c4012800913de11b426892b3040e26f44e78231017627d43558235092a10f44bd881905de00f211ac30704ca13fa118c4ad01f604a44fa89ed0f4a1aac40a90b4845b05c4012800913de134423689cf088e19b44fb420d8916373209fc13f02e200e4012800902320c0c266820d0ed627bc23682071b9a0e946da420d804a05c400489ef1352273c22383f7137a27d43ef82430fa23b42103c10f137907b6260931082e305c401c8729004a00240f692b3099a04ac4f789cf0e7e27cc4fa84d1021a089c112820682571db42b185b509f204aa0f6c17100721ca4012800903da27bc4e789f71bbe27cc05b8823105a3c0c3c78797177e081e4bd8f11132507b60b88235007105c639f817082fb0c543b491ad056d05c60048025027e05c44f780b7105a1e3c4f989a9139e0fdc1618207044e11cc4bd4171923e00e209fc009004a04fc4fb89a907b627b209fcb5315fa2adc1148b4882771b2409c80990e8504ae3038276803b1dbc00e410d89060d6201cc039004a27e201cc039004a002409d89ee81e311b4269830f0d5e03c424a918e807300e4095846d004a273c185810d13e61cfc6688a850d3a17e41068992821b009439f810c8277009423684d30276125407889bc827702dc15689bc825b18a4542412b804a00244f740398e7e00e2085c56f0c9a0f4a078cee7021e09aa01cc02513f204ac012810b007248ec078846d19a21a9c4fa40f1825600e491d810b004a00245a8817105de04b4527403982160094004813b1ede00e4078813e827704ec23680b719a220b4353878f25de2aea09fc02500122d2423b8d0682772adc5a882ed02e104ae01289f902160c2c2698025001227bc23685c113ed043605b89a9105a1e3c977410b804a273a078c4d108da0c2c27f40b185da1fa204bc1cb026d024e2ad865c809b043c4dc401d8d7e390415d84890039009625f8009004a02c4026809301e2025c3f087e71e06204405b810b097e1f9c40880b7021a0354504845f04c1043625f80b71419025e00480250162013404980f1097e043426880b710463c0c04b92b30ed604ac55591df1a79025e25f8521081212cc0f69195012d043609d872f0ed62aac086413b941a357409d813f232a270209fc697064d04ee1988bbf14bd04ae1fb8294821712cc0be40f18ede12fc8fe8121236e477c18280f10fc21f9c7818811016e09644bf8413141903c625f810b016e208c78180971aba03c2085c10b05e235741908a3b044229da04bc9870662025a086c69707ee042c9598a33066229c2085ca6306622a6a049c04d0162009400481e90dea042c25f84d108da1384416878f10463c0c81a80930219042e37a84bf03d240d4085812b0fc1042e34b83f7021628345df899682172de46ae810a82573c0c50484b3141904364cd84b3133d024e25f84d108da13844118f0306860c241fb8093049227244458a1a8127024c259811b136102de26882e0812702dc4da404d8162009425f80090126013408684d108da1384410882d0fa21e3c05a812b027e0b0c1e7813b080a0a6209dc331044a260a095c98514320cc42048227133a1014148410d816a282c504824512fd02d618184cd0eda18342dc8f3b0f72198c04c855b0ace099c32e404d86061ca425f841f021a134423684e11042208c41687d106861e3c095813f0586087c129804d03760c5c05a404d931a046c4c5804d132904ae3948a19081204ac0dd831709de17f430f822d054904ae154899d0eae089414883150255043681a8a0b1412265c204843e8217271408d8ac4812702c401284bf00120b14268846d09c22084411882d0fa23c0c3c7810b091a04fc0868097155608c43be8093027508c685e840513910436184833107ad042e25f846d09a213844118f0302161df455587990612185c08684090b1e2862085c2ff08da134427088231e06042c3cc82310cd5) (ReplayFast.packedGroup 6 0xb9202bc0330016266406d90f521e21a3c343809901c2285c11b80568127002c05a81f70e960c6404a90f10b8e16c401990f50d0e1a3c11081b505fa1c9c19887e10f82076404d84ad06b6199c17481c7002e3d1c049874b258a1b645778db2812b473444787df10e60bbc509925f044206d4019800b1386281c29f85f3012a0f64071843a812b002c8e6888f0fc61e2c3f087c10fbe21cc11081b503ee0bbc01982fd0e4e497c4e189fd140e14fc0fa847d0be6090408590f905d2196410885c70c0612448de8f47107e025205ac00b016a285a06dc00b0eda285a031c0630066002c4cc8179019308dc308891a80c7018c005803321ea43c434380990057133417e823f057205d42c181a9035e43bc0154063801600cc08e9333111e1f843e080628127052c87c84ab029d018e02584cd044206d4019824705de002c39382b9012615a43478687047e03240438599075a0ec40d786590916110c2d5806281932cac2488e2681270bf490e4055847e4a1a019c00b006608dc02a80c90afe1dc4082403380aa002c064857f217e171c91c804906061334019872702420c64049813701ca143c074901e8127199c232405580aa260202bc09322f501564d7800b0066015c02a8a1313aa0bcc578831f0fc21f3407a89c280ab0c0c3b6805480af26bc005804900660b0411f805721ea43c4884806d0b32190c59584911c4e37a474881cf1a8a04bc06d8d831aca03fc0ff8a8e80af284c005876d05e6285c4ea803304ce1f7c4e18ec1133100ce01985a1001500ce005823f009200cc15e859723620322019c9d502c6002c311830b142626644c089af04420bbc19887e30f4e1e2c4fe867d01fe11f416c814707d23d7409480330a3a0e34352805682c7002c48f8a1682b30edc9b2412581a6135c092414788fa10b209fc09f1cd9049e2648727060602f473684db076e09c41f1400b93aa002c5084125876e3fb425d841702d1042617e8f7d0769039e18e886706162a8a057c043095e0c32028c2fd09b2132439383b701ce4abc06680d1015e00a480383e31eae013c2e6805102b2096c14287690e764d62073c4d909921c9c1db906b0d2a4abc1b480af1eae079c20b885a818f136c06992c8801f17342ef81388017260418184cd0e4e089c007800b1cda4ccc82b87df10e6285c04f8a0709aa3b9c86d92570ea6270c50989990d3a2ff2007c00f00161c9c26683031cda03ec8e6822705de0c6c3f187a7013e4b14503812908ce27f204fc0bd076e030c3c3400f844e0c0c3938315001639b407d80c709b21f7442886d114260b0c3f087e30f9a1e9c07389af001e04fc084809e81cf1f7450980fb01ce042694189fc801f0c0c05e84cd0e4e26bc007813f05d1031e1818e6d01f60c5411382ef021206343b592b30d7e48b44cc90f10d361d044d780190ce21a0c1848125018d042650383031cda03ec11384cd142611c416187e10fc61f343d3878b0252041c093810902021b5a084ca13062a26bc08490f7027f090412f89fc824f0c0c73680fb1426281c238822705861f8c3d38129020e1e2c3ef87c5017a13344cc8309036a049c1238e5502020eec09f84db02f904fe26687270d3a1b24375841d0ce212ec3ac90f4824f06d41848a1308e2089c16187e30f4e04a4083878b0fbe1f144d7810909b601fc127817c82131a745f989fc818f3f4c02d8241056d027e174820f056d01fe7ab8196801f0eec2d684bb038e003c3b14015843604a2005c9f100162842009c1b506621f0c967400b9302133403f801315e2089c2df82ef002a0f040058f7d20ae1f843ff8343013e285c4e182ad01a6281c02589fd013a031c4f1409d898606e423d809d094608aa063c48706be484c83e83a8813f2bc482b87df044e0bbc50b89c3090a266204ec4070519002e57882270b7e0bbc1e08049013a07dc50b90570fc21f8c3e687ff0f4e270c4d782ad01a6090c5038233009627f407f840304ba19c40a390f5013e002c14986e7024e058c711807d0e2206aa005c8b1020e04248b789e303720ce40058d60813f1bec37e8d94813b285c13b89c280bf101c199405b9e324c4a009c0c700fe4ccc18182270b7e005482b87e10f82004c123868b057603bc1408145259e06d44cc401380fe4ccc82b87e50f1a1f7c3e28873002a031c36284310516089c2df86e11162285c4d78bfd133206d425880130bf2016c102809d013e017c3a8863d0c761ab420384ec818f01fc99990570fbe21cc00a8a17140e495c26a899901a60c8a03fc0150782035200aca11130200543bd82270b7e0bbc1e0807f21e243d429a85eb0b4a284c578831d0fca1e3494787df10e6285c4e189e3055a432450386611331005650983c10b7e089c177807f239a0c743f2878d251e278c3f087cd1386133407a89af002a187c2fe80d30cc2031a00ac3c1142647344e182ef044e0c743ef87e10f9a16fc3f2878d251e278c07a89af0fc61e9c3e289990962026c25680fb13fa012c97b847d140e3d741af801500fa0eb409f81a302e103d619489fc80ff26045088a130782089c2df807f05861f943c6928f044e1dec87890f50a6a17ac2d285a7142e278c86d9265140d01fe5088981142603d412382fd0b7e089c16187e50f1a4a3c3f087c109b639544f189fd036611f40ec809b095a01fc4cc80d30c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x146028877d131e14f44cf899d132a361c17882131342189499f898d0682134434b4051804a132414d8051131e26844ce89950532134c06d405180de087c028898f133a26544cb84bd01f901be26482fd017a39b4881810100a20edc26d8f4d0f0e057c01480cd07f601bc076412185fa4862070c46b01c1047e25c929a823b009c16382a682170afc11f815700d9041e25e8a9281fb134408640f58d5609ca073c4c1097a2b0a070c6a7231d036e25e810c81b30ecc1f340c18bba495205ac7710992303a058c4d1060e0bc4260818280ff132c05e81430d3201fa04ec14d042d001e4ea89af0016285411f8007043e08e411982ed23ca0c843f08f032082296c04e82ed23ca0c843f08f0320821264547409d85da479419087e114ce2a7c0da81430b62075a04dc4cb027d02668e780958996027a038d02904c9001e11f8007043e002c0388233000e08fc10f823900162d5404a8a5116b22bfc2508a870786039c0da81d70fc102560058b55012a2852038cad115722aa456982f1098e01c48ac409585ea131c39b88710f1e039c4ea406180b60182049ca6b1b1e296a03cc07307f9001e074800680b7016c405820680b70e0c1c783911a11001e005823f00f2016c3be800703460cd44f84079800e08fc02d82390346166c03c4089862a1afc97a819680f3002c5aa8a1113e2278c2038e86800f08e4003407195a216ec56640639a2e444c1be8d0c80c34f0468a40078466002c11f8b5500b6001c030877d1d390186003823f00b60184075800b16aa3a64743839319fd01860058063010e0182031cb3b148a29fc58f850915e90186038805b047e002c5aa800700c6022418a86bf00f205cc0c080930e0e095c0718095065e393408b825100c215041304061872e002c74c8d8519fe39f4030854701f9025635f83150aee0ac416b824d012a15040cb4095872e3d8c73c4079835a0acc15787f5049a0eb403c811681271afc18a871b076214ec1308577065e0d4a044c9e3010e022424383af07620a243fa81ac81134b1408c8db080c703ac0318007047e016c8ef800b16aa0224020821d0d7a136416a8093035a1fd40a04093851215947a4800d00ee2182031c007047e002c5aa805b23be278c04389e301261fd40318f32812706b414483af00c7121c0314007847e06840ca818900162d5402d80930efa0b047748e091dea3884695828b0a9601641c98fb7000d024e11f81a1032a06240058b5500b60af404a87090e261bf412b809b13c60264049409b86da01c496281191b3a366466f8dd31b8e373c0038529209d025611f82bd0342002c5aa805b012a278c044809b1a323b7c0498381071a1c347648eaf06ca1d9c6e0811f1b11026e4f180999422101c4f84095857a01c403140939a323b7c1ca8ed481134b1408c8dc11b9e0e4c66f4063a58a04646eb406195a228d455c8a730a122aa202dc239001608fc2f6401587ca3a8a005c00b053a0052025d2c715e90056005804b045e06ec72b801480a70b7c0df82968097005400582390ce6002c00a805b009608e40a880bb095a030487890f5020213a42e7835b011201940408177205d012e0058015047202ec26f805b095a0d6c3a78101018205442748065012a018c00a800b01762e5c0a8823909d206fc26f805b095a0d6c3a780610202030403280810bc2176c16f804b00a6024c26d85848127002c3a78015017612b408080c102a208e4274809300c9014e02981ab051201dc0bb804304d6122c6cb8cdd1a5e33c46e585290a31018e00a800b01762e5c0a8823909d206fc26f805b095a0d6c3a785db0202030403282df0096018c26d80d103b6161204ac00b002a2cac049c0d103b50186083806080c70204029800b047200540a8805b039206ac144807703be01846d08cd922be364a030c00b00b6018c962405b802a046c005401593aa00540058473138626bc00580bb037608bc2748145095a03ec176824304ba1f34969403b81a605a410c401593aa26bc00a8a790016018402d800b099a1ba401d8a1680b7016c00a800b14f2018611e85db017612b42b481ef01f6018202bc05701b1016e176801514f2002c05d84ad01f62844509899913860894121805b0cfa27f2031c4d70bc2096c0318491222a115c1b387ca80c7135c1af845d096a105c0f39264802b00540058f6f13aa0054005823d0bb602ec256841f0e9e26bc0f780fb26660186338814505da091418f401593aa018400a803b8616002c05d84cd095a28444f889af133203ec17683f7064a1f8426784d50ffe0d0c50389fd009600ec4f1848706be14041d4930f0c9d01864ea8015142226bc4cc8a1305da4bbc19287e10926126c1a182b513f9005600a89d500160c0450b87dd245a27f450889f1135e266450386710986089418490f30162204a01dc09d08f608b200ac9d5001602ec50984ad142e28444d7899901f6136c11282ed061227f4161847d0cfa1f7c3f1805b07d21f143d382d104821a7400a40338086018497c400b801600cc2ec8142806726040058033247600ea02bc47123d900ee4ea80630126015c26680330016266404a80d3007502560058237239a0bbc019831f14261f7c3f087e310e61ffc3c58fad13e2270c50386a90ea2411c4fe85f3093a133c23e810b2172198487c8351077e278c2d888690136) (ReplayFast.packedGroup 6 0x9426884e110463c0c06d873682c711b426884e1105a1e3c1cc89dc8183009406080ab0182043450f816182b6280a060c02501823db4511802501823db44ed80c1004a3db423682ed0252341a0adc4d107e212f433e844121e503060608a2313b637dc50f40c1804a17642a88569066e19c40608a0513a205666fb8a00821b04340124155a1ba185414b414d8c1a136c09a85af052a19642c5819a828f0fdc78690d48183118406041418626438202bcb6700ad016e22f805a827f13f412c412d90aa2caa080c0d1020103560db80d4825708bc1d540ad845e0cb2054c02b14e5002612a8008814f02b40de40038152000c053411f823e378c0e98d34823f380c63d8e52823b13444e9410f8612267a084ca1b13fe04244d8410d8606141a084cccd05a501c60f687350b6201c438f40aba1d602aa07ec89314ee0cc451d40f1961a3d2c58940eb860e2722074c7771d2d008e16187df0fce21cc40882d3140a008c50040c1897a0b4c20a844c803b1ca418b8f0f05f213bc17c81bb045e02fc059801d03e214e4060802881b3047427d40d7846e4d5a067d1ab0135032e0128255001208cc12a800901660bec73681cb017a033c19e40b38382032c05940c1819e04aa05cc0d3069d028e1bd8eca813f02140aa404d843208542ac814c8037039481380b90035011688181e2803b08bc0dd82f902b5006e02283e2801f003c50140138e52136c200400f93fe1e5c4be4009801e0024009802a802f0bec73640138026009409480b7105a1e3c0608013002e0cc4184846d09a2261c058858f12ea261400e812c802f00944ed84c1016e208c1a1801713a21774260846d082a473c07d92592031005e4bb84c1016e208c78182f70e6e16c49c78671068611b401284d113a2105431289d905f6132c00b80a3057640b407d92591f45005e2658415086200743b78119009a30441a680bd01b1004e04f8024801f0024015800f0026005c17c8129016e208c41683430f1e006c4ff8a1b1aba09f44e2401b85f208945df8eff140609f44e4401788da009417c91cf161603ec05b89d1104620941a187a704fa0f7a009c13f001f0024015800f025203f405b8823105a3c0c3c791c113ae25dc3cb89da801f133400b800f0d1604242d882fd001200ac07e846d0036091c15d8281028a01f4009897d131212f4431898280fb275c4e880d713b9006e0158039094a03f4268846d00fa028c00d87a91dfd028e4dc80f113b901f6087804d003727144ba801b1395005e01580090862003c3bd848b16ce03f436f803901c603ac07483c1220635c469180a31aa9003e004802b2566133417e843101fa01f40718025220639b405e80eb021a091c18a8e550572047c1f385cd001e071c82980171fa50436012843109162d9c08c8141017a0f046978d5b19ba028e051836d013501f621892b301fa0bf42688b6702b2091c18a8e55004a047c73680fb00fa27644c28147140101f605e84cd021a12f44e8897d06120bbc7ae83e700fa17348de80ec821b02f407e84cd09a2043427089d1104610541a18429066e0f8a0acc43102322d9c2458da5028305048b941478612127a0a0c4d1009a043c08684bd137d04fe14e8024811b052c32d865d0afe0232083c60d0cb90026004802481571dbc1db857d0c1a136c3dc918301a20fe435a861b015502d626086768157023432a409b8996050c05e88348013002401581070136274c05a8a0d09820c2405580db053d026e004802b0136041a098c4810fa504b61848331074605844c34121a4ee1dbc35e832b0082180443b80430b121c5a04dc2c70002026a083c09113a602ac1848a0b13f612f442b809f141902ae11080c112fd027e17e81210bb24b640ac9299015602e40438ffc8123026c0a1872b103a17540a54009801228240128009013e024401540d7897a218a048c091141a274c112830901b6035a048c9d3012238b44bf93b30036283a004c009013e041c393809a8253130425e8a02820f49dc17d8e6d0286026c08385d1096e000436082da81370bec04d409f813e00aa080c4d721a1027e04f8a0913a6282c184810112fe00944fd933f053a2832080c2fb06621f843f383431e0620443cb8a0d099a00942418e6d017a27ec07d84bd04ea3d3424d9258813f040404f8129044a0c243028a18825303f400480bb043e1df44ec8b0b1e362e5c08d82df037e178c4dc829707d6277204fc77d05f604a400491031cda132c04f883718b6038c1a7412985f6002473681078996027c0a1872917062072080c2fb0e4e133409f800881fb03f41128221130503f64eb822312ed01fe300887680df132c3938303027d014604f91ce8057262c0158051004a263c03789a102620fb4269898f016a19b44cf406f804a02d44cf801d131a02c48758996803b1dbc1a0801c80a30094015806f00fe014206dc5b102850146028898f1336267c4d0899505e204c419f8477025a00c203fc091131e26844ca897102620a6426984bd0ded01be012802b05f639b40808e2d0e52440c4c7899f00de26342a28e5517de1afc03b806500fd01be26580b1013e265a028c4c1020d00ae012898f00560bec73680fb0a7a267c4ce89950f321304178867910d6189440790a88057014414e82fd0a0e4a642ec84c9017a39b41f3826f0772047c3f5802b0631)) (q (ReplayFast.packedGroup 6 0x2402540078012001a005c0090015060600483e482fb0024962417780124cca0b4c00916a9058e00491cc82c30024574415b801228a20acc0091331051e0048aa0828b00245ab414180121042098c00916c504a60048adc824f002456a411f80122d2a08ec00913f9043e0048ae6821b0024582410980122a3a080c00914b903fe0048a0681fb002458740fb8012278a078c00913e103ae00489c281cf00244d740db8012275206cc0091425035e0048a108197002457f40c580122c52060c009146902e60048ab8816f002456040b580122aa2058c00915a102be0048a6a815700244c040a5801228fa049c00914b501f60048a6880f70024207407980122a52038c00914f501be0048b6c80cf002450a406580122c62030c009142d016e0048acc80a3175c980404f80122c5a024c72b0e5a010a023c559028100e60048093146900c6030805b0062081c1c38eb680630e4c9c24015801217c400a402b851201e47a4402785fe019403d81ea80470024143400f96ee002600780cb004e00e4004802308da11dc2408abf01722ab2011c023001e032c01880e7008e28b4683802a808f032c007803101ce009c01c80bd001200942d8802b0046003c065919910463c0c0f689b48057003c065802a8063009c01c80bd001e032c00480c1009200c411b80710bb23db4027848b023e28ca018c00f019600ac018816900460bbc18584d3001e032c24b8227136100c601380390012030400780cb12e500ae01389b68047032c00789a480330edc82c400f8046003c00c82ed001204a401584d306164afc68380670be638dc0988a030b2a035c88d402b804e0142011c02309a6006497787e710220fc4007802700723db4004815902e227ea011c009004e00e40078171004e003c0388a0e801f006417680270072002401884d3257e17cc16780230062134c00c92ef0fce20441f887e11e06280c4fd80b7001d008e01884d300324bbc3f3881107e20bb495f85f3004e00e405e84cb001203041a489ff12fa27ec11380d31e9a3f2c01183fd059226fc1b0802a8063009c01c8031140a011c0378a228063009c5028031004e1f52018c019004e00e400480c1140a28749d9898901620fc200cc0a50032009c06c80388033006417a807d006216c40138143007102962fb801905ea01f401885b10032011c013803900122c1c2de80bd147a009617f823480330064013803913b601bc4e9401980fa3f2c4dc89d10862032c01380390012056c01289d90ce2276c2b483030bbe173473680dd00323f4c5b9407d80fa011c0138b0c80fb009c01c84cb017a2c6c25680fb21fe01bc7a68b13066e11b458684bd07e21104078402b9eae02ba012c0ff0189002601380091342134c015898f07321f9c40883f113290026052800900fa009405589ab134a11dc17880db006102ae2608311004a011c0a389d080fb029418884d30012009403e89b51356269425e847710c626c402780aa80fb009405e831109a602d403e806f13b6019c50140b589a612f409489d125b20bb419289fe80fb0c44269807d13f6019c4e9407d8622134c013807108da01f4431806713fd02960048027136e01440138a05097a002401389b7004a01bc0b18a0e80cf0bb43a4404f817a17642a883031eda12b494c8019009e44242758067014a0f32055c071004a02f400491cb25b228dc5b480b50e91014651180471409009e0658025018e0144012802701d602ac4d940eb804e00ac07589b501fa0c2499f89aa81fb009c4d240eb821a01460bb805081ab0c5c39484cb021d0146013802b00a20c240128009136203544da84c11f5e25cc009c4cb239e02fc00940d58012049c0124051804e00244d24027804a040405580eb004e035402384c10e5e095405b805102110356075872f004a132c05e80270202095406384db0286004c7a685b1239e3f3c0f680d5052221c435e878f01f9043e17f83d5045e06ec7a884f481d703ac0b08025099602f4080825509b6004c8e780d50d7a2832075c02705da0404268846d02c204a427f810f236a03aa062c4bd05a61054230828e816f130426882ed004a11b405b91cf018a19b4411882d01f60b2c3e68f030f1e097439b82c3028a16c410f81ee80a30b344be4027804a04040558101004e1af426c802504aa058402880d5899602f40a180131e9a39b47e7934a80a3009c01284cb0e520142013c101004e0354585811d004a095427088231e06132c05e8143002616c473682eb0e6e276a080c10102c300942648303017a39b4012825500273d3498a8012828f036c1a34101828e040402380251612031c01282a901b6446a0a3c1010ad61a74023814713a1040650f81610906095426c802509961ca41db85ff0286030c0808095255e0b0400d8491022a154a0b0c1611419051e0a383050a2905e63be834082ef031c01241178abe0aca035c06b022d05c6069850c81c3184406480d3275d030605f85e5060208d2058c227272501c606080cb134a009405e80c108da13440b884c109c2208c78180e1019602c417889a300e226aa0b8c0e1021a030406589b481c3030406580e1134a11b426080cb05e2341c4db40e18182032c4d280c1019600940708f6d1369038606080cb136e0304065830b01c205a625e89aa81c3032c07089b28183030417a84c108da) (ReplayFast.packedGroup 6 0x484299877d07823ba472885bb02d206b48c8918883170484297858d0b22002c0c0800b0efa3baa0abc58d01ad04862c680d70a6214b42938593041e03c208ac1691b8d044e0038087259903de08980f7043607fc67e41139cde33e410e8e8481ef33d409f8e7281df3d5c09240e9898a0472068c1151bea034407481cd03ce3482074cd1303163b32068cd251dda0764767403f800a2bcc01f8d04812f06dc10381b2808308e4058403380663af476e821b1a4500ce0198eb503f6342a019c04101f63472014c12d092203a2008c00b000e048417d8247057649dc077809703720344014828124a6004411a818501ee0da401982008053002c09080ef012e06e406892770d1a1a4487c814f019a00a40e5884a805349dc005812101de025c0dc80d10d1a1a440a780cd00510346003800b0ef2046c11940298576091c06883690051034636281570226034422741578576091c014d21f0051025e36284d706be45bc2438113022209b422981f3019a12a404b403383e6055c01981c520f108ce11980d681ef0bec12380f70502494c0088235030a165c0bf42358d8a41ec01a81130f4607cc83c423382d217b405b8e6682f300e40bc42318bda05a4733422d823236d20aed24502b9023e285808f239108ae11581fb008233a2115cced01f638d210fccf303f639420c7cf910455038e005877d1bc903560c7819100c5001e00580670016036c08e8007047208fc0b484c5043e08cc06a400d81e202ac2848158800f001c11f80d6800f188c00380e3099602f4005823902863d347ab822d0bd200342d48f3f012d08be06b85bd015508b63238fce82830db40a0422b86da3e52111c36d0af503ee1c580fa843b0e3407d421b870e03ea0ffc38501f507ee1c880fa83f311bc07d41e7870203ea0ecc37f01f507361be80fa837b0de407d41bb86ee03ea0dac37501f5066e1b880fa83170e5407d413f872603ea09cc31502710036068800c824300e42ff40cf847e05ea058cff901610306043819a8173002c9b7405184760142012c0bb004901fe285813e80ef08e4274400d801a033a037c04903f1017e02481cc80830e0c07d40399e0a002c033805f0082010c875805f001200e4020801301ae08945df81fb0fc202e4781806e80bf00e402086bd016a43ac06b807710a20434340904110d621b440788010026032c2dd805f01f6121c7ef826d07e6105c06f85c880ef010402dc00b009d00e606d80ab00b607b411090eb0071016e00581470082010a01cc00903ea0c743f08f0301ae002c020803900b6030201cc00b0082126401c404383fe02a2020c2bf0d7a01fc14284d90ed20b5409082dd05061c14951827f0efe0b7c0ec8041001649dc00b8077008647540a885ec80ef21441b386f100ee15b203fc12124ee48ac0f3404182421dbc020821d00fe4802090c18b090e048400581bb037a1af490981b522dd06f60c584870d7a47bc0de418b8316076610d876f032b002c8cb418b84361dbc93b84d9044607640f3819502ae08ac0c5876707a20a2466386948317055c1e8818b051205fa115c00b0375065635e822303b21864309887724ee079c10d876f01ae06548ed822d09ce02dc115422d801606ec28f422b9c4a38ac3188e2883b31af4111821b0ede49dc26c87290ed20b740ec87072736002c0ab8f79029e038c06b822b0311076607d871b1fd60762111c21b0ede136435e87290e0a088c3b482dd05be4e6c7bc800b0b0e06548ea822b812a17b2111d2770b22079a10dd2770d7a010410e82dd05aa079c9b9871880ff0cac03f421988f603ea10bc00b0eed085621c8435086636a20f5cda3087210dc7214189831218b40f5862d0c5618c47304213810a02040144123824621246db403180620ec407d42119b4a36fc3178dc8841f101c07d42078796482207ec11902fa369a031c3af00c603ea051c0b501fa028c03241b3836e35041e38d4282ff0eb40d980fa822b0d5407d409785f6025a07bd097268901de26c807702fe03dc08a420580e207fe114810883ef05440e041f585e20bdc05241ed8016019a0b3c31702ce02720ded27703cd06ee17d82471caa0d043688851006a1df42b285ad10ee065414040a39f96049a031c0630376028c0de8d0e83d7396c3138e5c8043389c0108d7a83c706ac0d882a12301078673d8dad024633da027c0b5009e04341ee812680df363c03792ed023d077e248812d1d25076e2638346825f04bc20d81ca802b1ddc00a41d983b239bc738838f1ce507660ec8e83070a3a3a0ecc38907063a120ebc253049100f617c81ef007a07aa0e7c59b223d070617c824b0d0a0a020dec1bb06f2347a0ddc06301460e3c1bb8d1081470e4c1c880a2827304e415741b9a206026a031c06322260e541bf8ec6836706cc1f78549113d06de73a8e870792351a0dac119252a106420541b387de06cc1c3836f1a2106ce684837b1d5103d607a80ea82b70c2c8cf40b7816e0294112815a835b013c1128146816f088c1138070809b064c02640b1869614aa057c00b015d016e02d80b10d1202da0d0c535050104a627c92b8821f04a423d810e8337166411f81ae832f002c3be419582ae17ea007c6d90eee003c6ed418d8efa00520c4c27b0c5a18bc31b8ef083070b5c93040d580120a7a00ec01d01a9002600491e48097))) (q (q (ReplayFast.packedGroup 6 0x168400b800f003600a40ba80db03da045c00885b10bba387407881db01cd00a606d81ed001e006c15e8011002e03e40fb80a0802f036c01480db006e07b40078061002216c408b82f1063e1f8478187332622124c0ad80170a9a131c00d82bd0b2e1b8431180071c4a38a428d85751076201c03d4029815608840ac401b801e165c000876f0115004606d800f003601543b7800103da0044050401b801e01543b780db00c203fc26a800f00aa1dbc0308597000e00fc2f981ed05e24afa00cc0071faa1aec87d400f81b6003c01b8060801f001c005874b03da1ddc007865d0cbe17cc2d8801785e20c2c18f92bf0fc2124c8f8400f8e96003c00580010b320ae4014400f814207b2000c007001600043bc80170176003c05680c9030a453a007c00100161de410b8017001e165c18c80190056006c2cb871301be03da015c007010e05fc01887130739003e05d91cb00822174007401b81be00c200cc0bb00a2472c05385970c46001c06780ed00820204109884f00321c2437e82510296053c0174019814e02ec00380ed0426472c06780410352006432281dd0f0603cc1ea4019812e03c200bc00b00021de410b85970c46001c00b801901720bec00d831900561964304810b00da052c42e808f2486033c93b802f82fa046402f84891b7e37146978ddd1b7100ae003809f0016191489a851f009200ac2f780c1035e0ef42d4808104d203340f2401b85f6165c003800b01a618441a8805d095e1e0c8a2812f245604dc0a7813b23a607ca00cc1ed01d604240734017801600043bc82170b2e050c26580bd0c8a3d3400687f5001e006400b80070e2621d40d8828920a900660b880e0802f1fd40038017010a402200bc1ab0512018a007c007010e044c0e7914f0e260a2406a400d817a001c0dc801702f6057c4434001801a000405f81432396473c06b800f012a0b9c0178076801f001c0be81190126370c31786371bb2374431080ad033e453a000c00d0002016c18c8019000e050c05e85d50036003c051808d0372490c0bd401b8016024402740018032019400680070016035c0a18001170601c405b92e68003034c00384cb017a05ec7ab8001037204940514019801a006402d80d7023e001c62d8093099601a200cc00d076e001c005807d01ae02dc62d80930286132c04a80c30d32006c00c81070fda3602049c00702fa098a03ec00d0782188c03e817d0232003c370859700aa17546e18dd100f6202441e8223027e06f40ff8ce11b7a116c6dd407d81d607b408e83dd0122039a034c0bd01dd016e0348171001d0036075807d00b603640f680ab01e200342638069088a035a03ec1ed00b607d409380cb00fa02c406b407d83da032c02d80a50b86049c0fa80d90016001c034859700aa197408291450296042c05a824300fa043202dc09301b2001c005805b057e054417c81c1024602ec0568b970a3e2112058c0b12199024e07881ed01b2024c00384c7024201a42cb8055020a16c4096834701cd04b615f87be82430bc409080d68247001c0eb40d98246035c04981ed01e2131c06d806101b203ac35481ed05e2001c18f80b10fbe1cdc43985b108461d42091c0f101b6024c0f682f102433c7c099411f844e02aa007c00b02fa0464007411782ee0c241838159217603aa084c3dd0239041e10f8e5881eb037408b859c81bb001479340b190e21e3c92380da815306fc06e8034812705dc06d407d8d021a4c43587cf261901d60a382050151017e10c81f9026100de01b807d03da1cbc0498515062a02c201bc1ed0e5e00dc07a80930c1a136c003807d00be0bec03a8107007d01d630684db24ce166410180e1021201d41054107820e39542d085a90213071c8de8e04820f4b0c8e285ef076e0824265819880bf07b439780370126136c003807d062a1d6c96191c5011637ec2f7855b076e132c02f40f583da031606d80a1823a08a407340938ede165c045c007020d00de0f4807d012605f42458057023236bc16081511b2e40d412a8007039202ec6978b971e360b7c01b81490f5e1e7c050808b1ab647f427880df0c9a078a058c11d01b6036407a80fe81270c548fe80bb000e01f43b7848b029a472c09a80b1025a05ac078407d83da493c09080c501b6048c01c807d012604242848091023d048e33a85b10bba03c4263931100124cf2062c03909b240d415581f50d3a048c0868e650189048e090903503ea14dc01c8163063e1f84781807d012642f4063811e80fb058c0fa933f063e01f43f08f03217a02440a241218e5e00e40c085f1249e0b040ef8e890862188c306835f02823a7c73f88050a9e063a07dc21503d500fe32c818901ad00ce0038e30800b00cc00281211d1900ce2c8858d032d00160d6853302420694298803f000a068c0c8852d0a5e164c2c884fd0a2e048c0c580331a32345465784210f621fc40ab40338246066c07d8e191daa32bc3d58f0722463b5c1fa8d6b02ca1c9414585551db63f24019412383363aac7578d051c2e32bc0e887ab1e0e448c75883f51ad21c942aa82191d660d5c091419b83363aac68281d91d49066e0cd80fb036a3b120cdcd0d033634520abc157068906b62c981ac834714c40d181a50b2608ac0908e47035b1644248418b9a3603ec76c41578b22164c2c6818b000214b400581570346) (ReplayFast.packedGroup 5 0xb2010c00f000a069404380f48033004400781970006004400c8003001e001c00281a5010e167406e80468033003c06b80b7000e06947184011800606940118021010a166c00780d7000e004483d801905660e8405b86ff1c8a39640dd8e508023000c0118021010a166c003801102221b14014813d2659004601180210006003c003800b2162004416a83131cda08ca008c003034a008c01080850b36001400380110052037c0264029801e001c005809b0465006e35f83150072006c15940238042000c0d28001007205f411640218006069437c80230e0a1c3c04085870b36001400780d7000e002c3bc8039074205f408c802d016e059c12881f3062e0084014402d800e10ac07d816080531be4382870f001e002c34c866f074e017c90781148043000c0d286f90046003c0058779007204640be870f0102161c2cd8005004207cc0148699005e36c2014c00f01ae001c0b380b70856043c6d2402185c60b5c024800f01ae001c7a892f30042059c05b4023801e002c1598779062a00e400dc2af002f093403540038036008c1e280230176001c17f801b0006001415e80a903e240bc007800b01121de43108029002e01c2014c1ed001e002c3bc80d7000e010c15280608047006c0038003034e0af4007800b004600a40bc86bf17de0acc19790de8053003c003800b0ef208cc05e84cb001a1fd47a640238036001c001800500fe00ea001c00f0036035c0018029016e001c00781971c62002c15c80228053006c1898003001e001c0058005015600a4094836b0d320272014c00f01ae07b42de8197000e118c06d400380360f1400d811b001e002c06b80750006089406d400381760bfc0e4800f032e006c14580070016383c6798e311a7e0164016819d01c616041e080030f361e8478387b109e6419200dc00f0052065c00d817d0232015c106401b8052003c0cb801b0002035c003800b006e02dc1198e31001a0b0201bc729000e0bfc05d885900a601dc0f88099001e002c2258151033a005c03a4029800200e400d817d023200742cd8029006300c438887151b9900c66da870f1b5d00a600780d7009607e41128078803b04640be800701261c446cf401b8002007401480250a5a006a012c001007204640be800f001600940a18168805f001c6da8d9f1a5a1c3c0e98daf0b3607e408040259bae1c446d8401d801e002c012801d054604ac2254029801e065c000802f000a00a2017c00f032e00040be8119012636d4002819d0036366c6eb822f03a202ba015c17d00530c5c0aa401b801e001c00581290d32059a00bc0071d4238c40fe8e1480231ae497a400f8036)) (q (ReplayFast.packedGroup 4 0x35c0058001002a005c01c801d016e05bc18b80250bda17a405981c30089005e00181870022064417d815d002a0004002800f01ae001c0cb8e311b6a00ac05b40158006157c0088001206a3d240398187032200140078007017601dc0c1808305be01bc0fb859c8027336c0ec803080230044001816d001e035c00a8013023602da00ac011048e000c0c38191001e065c3828f008027000c0c880328023000c0b6800f01ae004405b8007002606447184013800605b400780d7002202dc0b981930322001c00581970e1e1de42cd81791a664cd47e981e119ce07647134011800605cc2af80050092061c0c8800f000e002c17f80bb00ee060c2c081ef05be39b42e880951fa615dc15886c90029000e00181a5002e006400d803902320044007819f010a0204003800b01ca0bfc0138581003e07540094019802e000c0cf81a5000a004400080a900ed005e001819f010e0694008800f01ba005c000803500ed005e002800f0006021c2ce85590a060694014848f06ba006401080170271006600780d7000e05f408c82108023000c00780d70016004400c8005034a021c2ce80dd0a0615642ae812900460004014817d0232123c1ae8dc70c523722011c00f01ae001c005802300521dcc7338e690c4e3942014c00f032e1fca011c119091e) (q (ReplayFast.packedGroup 3 0x1400182f90002003c003800b0176054415c82bf172e00f442285b10206072c04081530512057c000849101a10046006800305f2003c003800b03de060c0d088448013029c001400584f2000e06d8003001202ac0f6800f01ae03a47d740038006002c0079195001e001400880ab0006035c003800b00ce16f407e80c70bd90046001800f03290016007811f01ad000e00780d7023e003c0058779000e08c4007800b0ef202f426580070002003c72f80d70016050c7a68e511f9e18ac7344001800a000c0c8800f0016063400880010006064c0c8859b007234cc0be8119002636b2002c0110006157c0028049001e) (ReplayFast.packedGroup 0 0x3da031400280030002001c0a891a101ca0042002c00d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31982 : (runProg 6 (evenMask 217) (s31982,get4 s31982 0) p31982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h78 h80 h84 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1161,(R (R (R Z5295 u15 15) u79 79) u106 106),Z1161,Z1161⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6232 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2815,(R (R Z7545 u64 64) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z4195 u15 15) u79 79),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1355,Z5548,Z1355,Z1355⟩,⟨(R u12 Z2260 12),Z6556,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2965,(R (R Z7704 u28 28) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z491 78),Z4445,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1535 93),(R Z5723 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3087⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5217 u15 15) u79 79) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1828,Z5862,Z1828,Z1828⟩,⟨Z2660,(R Z7237 u64 64),Z2660,Z2660⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1203,(R (R Z5311 u15 15) u79 79),Z1203,Z1203⟩,⟨Z2150,Z6376,Z2150,Z2150⟩,⟨Z2835,(R Z7626 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4218 u15 15) u79 79),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1395,(R Z5579 u112 112),Z1395,Z1395⟩,⟨(R u45 Z2305 45),(R Z6616 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3002,(R (R Z7729 u28 28) u64 64),Z3002,Z3002⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4528 u96 96) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5757,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6864,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z1032 84),(R (R Z5234 u15 15) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1854,Z5989,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z7333,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z5464,Z1254,Z1254⟩,⟨Z2219,Z6440,Z2219,Z2219⟩,⟨(R Z2866 u64 64),Z7654,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4243 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z5633 u106 106) u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 Z2332 45),Z6680,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,Z7761,Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4582,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5785,Z1735,Z1735⟩,⟨Z2574,(R Z6982 u28 28),Z2574,Z2574⟩,Z3205⟩,⟨⟨(R u93 Z1082 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z6060 u28 28),Z1924,Z1924⟩,⟨Z2751,(R Z7372 u104 104),Z2751,Z2751⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1331 u28 28),Z5496,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2243,(R (R Z6504 u28 28) u104 104),Z2243,Z2243⟩,⟨(R u49 Z2895 49),Z7678,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4344 u106 106),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1492 93),Z5669,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6778 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3052,(R Z7804 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z934,(R Z4664 u106 106),Z934,Z934⟩,⟨(R u103 Z1797 103),Z5814,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),Z7108,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3258⟩,⟨⟨Z1133,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1133,Z1133⟩,⟨(R Z1971 u104 104),(R Z6140 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,(R Z7504 u104 104),Z2778,Z2778⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1177,(R (R Z5299 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2044,Z6260,Z2044,Z2044⟩,⟨(R u103 Z2819 103),(R Z7560 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z194,(R (R Z4202 u15 15) u79 79),Z194,Z194⟩,⟨Z1359,Z5555,Z1359,Z1359⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6572 u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2983,(R (R Z7709 u28 28) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z515 12),Z4475,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1555 29),(R (R Z5735 u96 96) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6842,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3091⟩,⟨⟨(R u84 Z1020 84),(R (R Z5221 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1832,Z5874,Z1832,Z1832⟩,⟨Z2665,(R Z7267 u104 104),Z2665,Z2665⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5426 u112 112),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2158,Z6392,Z2158,Z2158⟩,⟨Z2844,(R Z7637 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R (R Z4227 u15 15) u79 79) u106 106),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1404,(R (R Z5603 u96 96) u112 112),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z6632,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3006,Z7735,Z3006,Z3006⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4544 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5768 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6876,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z1037 84),(R (R Z5238 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1865 u104 104),(R Z6000 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),Z7341,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z5470,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z6456,Z2224,Z2224⟩,⟨Z2871,(R Z7661 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4248 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1472 29),Z5641,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2363 109),(R Z6688 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3038,(R Z7771 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z904 u20 20),Z4588,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1751,(R Z5796 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R (R Z6991 u28 28) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3209⟩,⟨⟨Z1095,(R (R Z5256 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1937,Z6076,Z1937,Z1937⟩,⟨Z2763,Z7379,Z2763,Z2763⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1337,(R Z5500 u112 112),Z1337,Z1337⟩,⟨Z2247,(R Z6520 u28 28),Z2247,Z2247⟩,⟨(R u113 Z2933 113),(R Z7684 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4356,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5693 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2490 49),Z6819,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3066,(R (R Z7811 u64 64) u104 104),Z3066,Z3066⟩⟩,⟨⟨(R Z959 u20 20),Z4716,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1809 103),(R Z5841 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z7129 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3263⟩,⟨⟨Z1140,(R (R Z5275 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1975,Z6164,Z1975,Z1975⟩,⟨Z2782,(R Z7515 u28 28),Z2782,Z2782⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1190,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1190,Z1190⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6289 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z7580 u28 28) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4207 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R Z5569 u106 106),Z1380,Z1380⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6588,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z2993 u106 106),(R Z7714 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z554,Z4498,Z554,Z554⟩,⟨(R u29 Z1568 29),(R Z5740 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z6850,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3096⟩,⟨⟨(R u84 Z1024 84),(R (R Z5225 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1836,Z5946,Z1836,Z1836⟩,⟨(R u84 Z2669 84),(R Z7291 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1231,Z5434,Z1231,Z1231⟩,⟨Z2189,(R Z6408 u28 28),Z2189,Z2189⟩,⟨Z2852,(R (R Z7642 u28 28) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z281 78),(R (R (R Z4233 u15 15) u79 79) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1409,(R Z5612 u112 112),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6648,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3020,(R Z7744 u104 104),Z3020,Z3020⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4564 u106 106),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5772 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6931 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1041 84),(R (R Z5243 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1870 u104 104),Z6012,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,(R Z7348 u28 28),Z2734,Z2734⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1299 93),(R Z5476 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,Z6472,Z2235,Z2235⟩,⟨Z2881,(R (R Z7666 u64 64) u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4314,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1477 29),(R Z5645 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6704,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3044,Z7789,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z920 84),Z4608,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1762 u106 106),Z5804,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2588 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3233 u64 64)⟩,⟨⟨Z1108,(R (R (R (R Z5261 u15 15) u79 79) u96 96) u106 106),Z1108,Z1108⟩,⟨Z1947,Z6092,Z1947,Z1947⟩,⟨Z2770,(R Z7387 u64 64),Z2770,Z2770⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,Z5515,Z1345,Z1345⟩,⟨(R u12 Z2252 12),Z6533,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2946,(R Z7690 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4380 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),(R Z5701 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2495 49),Z6823,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3079,Z7833,Z3079,Z3079⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5208 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1820,(R (R Z5845 u106 106) u112 112),Z1820,Z1820⟩,⟨Z2645,(R Z7157 u64 64),Z2645,Z2645⟩,Z3301⟩,⟨⟨Z1145,(R (R (R Z5280 u15 15) u79 79) u112 112),Z1145,Z1145⟩,⟨(R u103 Z2019 103),Z6185,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,(R Z7530 u64 64),Z2786,Z2786⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1197,(R (R Z5307 u15 15) u79 79),Z1197,Z1197⟩,⟨(R u109 Z2122 109),(R Z6360 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),(R Z7605 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4211 u15 15) u79 79) u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1384 u28 28),Z5574,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2301 45),(R Z6601 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2997 u106 106),(R Z7718 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4512,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5746 u96 96) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2523 49),(R Z6858 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3100⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1847,Z5976,Z1847,Z1847⟩,⟨(R u84 Z2673 84),Z7315,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z5443 u96 96),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z2209,Z6424,Z2209,Z2209⟩,⟨(R Z2861 u64 64),Z7646,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4238 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u84 Z1441 84),(R Z5620 u112 112),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),Z6664,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,Z7749,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4575,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5780 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z6970 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3183⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),(R Z6028 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2747,Z7355,Z2747,Z2747⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,(R Z5488 u106 106),Z1316,Z1316⟩,⟨Z2239,Z6488,Z2239,Z2239⟩,⟨(R Z2889 u104 104),(R Z7672 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u72 Z380 72),Z4330,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1486 93),(R Z5665 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z6767,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3048,(R Z7800 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z925 84),(R Z4652 u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1788 u39 39),(R Z5809 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R Z7030 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3243⟩,⟨⟨Z1119,(R (R (R Z5265 u15 15) u79 79) u96 96),Z1119,Z1119⟩,⟨Z1956,Z6124,Z1956,Z1956⟩,⟨Z2774,(R Z7394 u64 64),Z2774,Z2774⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,(R Z5527 u112 112),Z1349,Z1349⟩,⟨Z2256,Z6543,Z2256,Z2256⟩,⟨Z2958,(R (R Z7697 u28 28) u104 104),Z2958,Z2958⟩⟩,⟨⟨(R Z455 u77 77),Z4406,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1531 93),(R Z5716 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3083,Z7846,Z3083,Z3083⟩⟩,⟨⟨Z979,(R (R Z5212 u15 15) u79 79),Z979,Z979⟩,⟨Z1824,Z5858,Z1824,Z1824⟩,⟨(R Z2652 u20 20),Z7212,(R Z2652 u20 20),(R Z2652 u20 20)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z1149,(R (R Z5284 u15 15) u79 79),Z1149,Z1149⟩,⟨(R (R u103 Z2024 103) u104 104),Z6200,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2796,(R Z7541 u104 104),Z2796,Z2796⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1167,Z1167⟩,⟨(R u103 Z2029 103),Z6244,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2816 103),Z7547,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4198 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1356,Z5550,Z1356,Z1356⟩,⟨(R u12 Z2261 12),Z6560,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2973,(R (R Z7705 u28 28) u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u78 Z502 78),Z4458,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5732 u96 96) u106 106),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3088⟩,⟨⟨(R u84 Z1017 84),(R (R Z5218 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1829,(R Z5864 u112 112),Z1829,Z1829⟩,⟨(R u84 Z2661 84),(R Z7241 u28 28),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1205,(R (R Z5312 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨Z2840,(R Z7633 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4219 u15 15) u79 79),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1396,(R Z5580 u112 112),Z1396,Z1396⟩,⟨(R u45 Z2306 45),(R Z6620 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3003,(R (R Z7731 u28 28) u64 64),Z3003,Z3003⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4534 u96 96) u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5758,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6868 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u84 Z1033 84),(R (R Z5235 u15 15) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1858,Z5992,Z1858,Z1858⟩,⟨Z2705,Z7334,Z2705,Z2705⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z5467,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2220,Z6444,Z2220,Z2220⟩,⟨Z2867,Z7658,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4244 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1468 29),(R Z5636 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6681,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R Z7762 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4583,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5786,Z1736,Z1736⟩,⟨Z2575,(R (R Z6984 u28 28) u104 104),Z2575,Z2575⟩,Z3206⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z6064,Z1930,Z1930⟩,⟨Z2754,(R (R Z7376 u64 64) u104 104),Z2754,Z2754⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1333 u28 28),Z5497,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2244,(R Z6508 u28 28),Z2244,Z2244⟩,⟨(R u113 Z2921 113),Z7679,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4350 u112 112),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1493 93),Z5670,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6798 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3054,(R (R Z7807 u64 64) u104 104),Z3054,Z3054⟩⟩,⟨⟨Z936,(R Z4666 u106 106),Z936,Z936⟩,⟨(R u103 Z1798 103),(R (R Z5838 u106 106) u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),Z7111,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3259⟩,⟨⟨Z1134,(R (R (R Z5272 u15 15) u79 79) u112 112),Z1134,Z1134⟩,⟨(R Z1972 u104 104),Z6148,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,Z7505,Z2779,Z2779⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R (R Z5300 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2047,Z6272,Z2047,Z2047⟩,⟨Z2820,(R Z7567 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4203 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5557,Z1360,Z1360⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6573,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2985,(R (R Z7710 u28 28) u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z516 12),Z4476,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1557 29),(R (R Z5736 u96 96) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3093⟩,⟨⟨(R u84 Z1021 84),(R (R Z5222 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1833,Z5930,Z1833,Z1833⟩,⟨Z2666,Z7284,Z2666,Z2666⟩,Z3333⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R (R Z1227 u8 8) u20 20),Z5427,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2159,Z6396,Z2159,Z2159⟩,⟨Z2846,(R Z7638 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1406,(R Z5606 u96 96),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6636,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3009,(R Z7741 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4548 u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5769 u106 106) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6877 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z1038 84),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1866 u104 104),Z6001,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),(R Z7342 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),Z5471,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6460,Z2225,Z2225⟩,⟨Z2875,(R Z7662 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4250 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1473 29),Z5642,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6692,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3041,Z7776,Z3041,Z3041⟩⟩,⟨⟨(R Z905 u20 20),(R Z4595 u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1759 u106 106),(R (R Z5797 u106 106) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2579 49),Z6994,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3211⟩,⟨⟨Z1096,(R (R Z5257 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1940,Z6080,Z1940,Z1940⟩,⟨Z2764,Z7380,Z2764,Z2764⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,(R Z5501 u112 112),Z1341,Z1341⟩,⟨Z2248,(R Z6524 u28 28),Z2248,Z2248⟩,⟨(R u113 Z2934 113),(R Z7686 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4362,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1500,Z5695,Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z6820,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7816 u64 64) u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4722,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1815,(R Z5842 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z7145 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3291⟩,⟨⟨Z1142,(R (R Z5276 u15 15) u79 79),Z1142,Z1142⟩,⟨(R Z1976 u104 104),(R Z6168 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,(R Z7517 u28 28),Z2783,Z2783⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R (R (R Z5304 u15 15) u79 79) u112 112),Z1193,Z1193⟩,⟨Z2083,(R Z6292 u64 64),Z2083,Z2083⟩,⟨(R u103 Z2827 103),(R Z7581 u28 28),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4208 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1381 u28 28),(R Z5570 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2297 45),Z6592,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,(R Z7715 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z558,Z4504,Z558,Z558⟩,⟨(R u93 Z1590 93),(R Z5742 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6851,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3097⟩,⟨⟨(R u84 Z1025 84),(R (R Z5226 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R u84 Z2670 84),Z7308,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5437,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z2197,Z6412,Z2197,Z2197⟩,⟨Z2853,Z7643,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z282 78),(R (R (R Z4234 u15 15) u79 79) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1410,Z5614,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z6652 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,(R Z7746 u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4568,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5773 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6951 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1042,(R (R Z5244 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨Z2737,(R Z7351 u28 28),Z2737,Z2737⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3852,Z88,Z88⟩,⟨Z1304,Z5477,Z1304,Z1304⟩,⟨Z2236,Z6476,Z2236,Z2236⟩,⟨Z2884,Z7668,Z2884,Z2884⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4318,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1483 29),(R Z5646 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),(R Z6708 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,(R Z7797 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z922 84),Z4612,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1763 u106 106),Z5805,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),Z7017,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1111,(R (R (R Z5262 u15 15) u79 79) u96 96),Z1111,Z1111⟩,⟨Z1948,Z6096,Z1948,Z1948⟩,⟨Z2771,Z7389,Z2771,Z2771⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1346,(R Z5516 u112 112),Z1346,Z1346⟩,⟨Z2253,Z6536,Z2253,Z2253⟩,⟨Z2949,(R Z7691 u28 28),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z440 65),Z4382,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1505 29),(R (R Z5710 u96 96) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),(R Z6828 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3080,Z7835,Z3080,Z3080⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z5209 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,(R Z5850 u106 106),Z1821,Z1821⟩,⟨Z2649,Z7165,Z2649,Z2649⟩,(R Z3311 u112 112)⟩,⟨⟨Z1146,(R (R Z5281 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z6187,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,(R Z7531 u104 104),Z2787,Z2787⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1198,(R (R Z5308 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u109 Z2128 109),Z6364,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,(R (R Z7611 u64 64) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z247,(R (R (R Z4212 u15 15) u79 79) u96 96),Z247,Z247⟩,⟨(R Z1385 u28 28),Z5575,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2302 45),(R Z6604 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2998 u106 106),(R Z7725 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4516 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5752 u96 96),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2524 49),(R Z6860 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3102⟩,⟨⟨(R u84 Z1029 84),(R (R Z5231 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1848,Z5980,Z1848,Z1848⟩,⟨(R u84 Z2674 84),(R Z7319 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1240 84),Z5448,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2211,Z6428,Z2211,Z2211⟩,⟨(R Z2862 u64 64),(R Z7651 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z4239 u15 15) u79 79),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1443,Z5622,Z1443,Z1443⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6668,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3030,Z7752,Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4576,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R Z5781 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2556 113),(R Z6971 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3195⟩,⟨⟨(R u93 Z1070 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z6048,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,(R Z7361 u64 64),Z2748,Z2748⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1327,(R (R Z5489 u106 106) u112 112),Z1327,Z1327⟩,⟨Z2240,(R Z6492 u64 64),Z2240,Z2240⟩,⟨(R Z2890 u104 104),Z7673,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4331,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1488 93),Z5666,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6768 u28 28),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3049,(R Z7801 u104 104),Z3049,Z3049⟩⟩,⟨⟨Z926,(R (R Z4654 u106 106) u112 112),Z926,Z926⟩,⟨Z1789,Z5811,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z7061,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3244⟩,⟨⟨Z1125,(R (R (R Z5266 u15 15) u79 79) u96 96),Z1125,Z1125⟩,⟨Z1967,(R Z6128 u28 28),Z1967,Z1967⟩,⟨Z2775,(R Z7397 u64 64),Z2775,Z2775⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1350,(R (R Z5537 u96 96) u112 112),Z1350,Z1350⟩,⟨(R u12 Z2257 12),Z6544,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2959,(R Z7698 u28 28),Z2959,Z2959⟩⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5718 u96 96) u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2507 113),(R Z6832 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3084,(R Z7847 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z980,(R (R Z5213 u15 15) u79 79),Z980,Z980⟩,⟨Z1825,Z5859,Z1825,Z1825⟩,⟨(R Z2653 u20 20),(R Z7227 u28 28),(R Z2653 u20 20),(R Z2653 u20 20)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z1154,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1154,Z1154⟩,⟨(R (R u103 Z2025 103) u104 104),Z6212,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2802,(R Z7542 u104 104),Z2802,Z2802⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1170,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1170,Z1170⟩,⟨Z2041,Z6248,Z2041,Z2041⟩,⟨Z2817,Z7552,Z2817,Z2817⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z4199 u15 15) u79 79),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1357,(R Z5552 u106 106),Z1357,Z1357⟩,⟨(R u12 Z2262 12),Z6564,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2976,(R (R Z7706 u28 28) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4462,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1553,(R (R (R Z5733 u96 96) u106 106) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6840 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3089⟩,⟨⟨(R u84 Z1018 84),(R (R Z5219 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1830,(R Z5866 u112 112),Z1830,Z1830⟩,⟨Z2662,(R Z7243 u28 28),Z2662,Z2662⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,Z5421,Z1210,Z1210⟩,⟨Z2156,Z6384,Z2156,Z2156⟩,⟨Z2841,(R (R Z7635 u28 28) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4220 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1401,Z5585,Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R Z6624 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3004,(R Z7733 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z580 12),(R Z4538 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5759,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),Z6869,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u84 Z1035 84),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1859,Z5993,Z1859,Z1859⟩,⟨(R u113 Z2708 113),Z7336,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1260 29),(R Z5468 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2222,(R Z6448 u64 64),Z2222,Z2222⟩,⟨Z2868,(R Z7659 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4246 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1469 29),Z5639,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z6683,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,(R Z7769 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z883,Z4586,Z883,Z883⟩,⟨Z1737,Z5787,Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z6985 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3207⟩,⟨⟨(R u93 Z1088 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1931,Z6068,Z1931,Z1931⟩,⟨Z2757,Z7377,Z2757,Z2757⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1335,Z5498,Z1335,Z1335⟩,⟨Z2245,(R Z6512 u28 28),Z2245,Z2245⟩,⟨(R u113 Z2927 113),Z7680,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4352 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1495 93),Z5671,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6805 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3055,(R Z7808 u104 104),Z3055,Z3055⟩⟩,⟨⟨(R Z957 u20 20),(R Z4668 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1799,(R Z5839 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z7121 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3260⟩,⟨⟨Z1137,(R (R Z5273 u15 15) u79 79),Z1137,Z1137⟩,⟨(R Z1973 u104 104),Z6152,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,(R Z7511 u64 64),Z2780,Z2780⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1183,(R (R Z5301 u15 15) u79 79),Z1183,Z1183⟩,⟨(R (R Z2053 u8 8) u39 39),Z6280,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2821 103),Z7571,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4204 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,Z5558,Z1375,Z1375⟩,⟨(R (R Z2292 u76 76) u106 106),Z6580,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2987,(R (R (R Z7711 u28 28) u64 64) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z521 12),Z4492,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1564 29),(R (R Z5737 u96 96) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z6848 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3094⟩,⟨⟨(R u84 Z1022 84),(R (R Z5223 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1834,Z5938,Z1834,Z1834⟩,⟨(R u84 Z2667 84),Z7285,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1228 84),(R Z5432 u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2160,(R Z6400 u64 64),Z2160,Z2160⟩,⟨Z2847,(R Z7640 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4231 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1407,(R Z5610 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6640,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,(R Z7742 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4554,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5770 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6921 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5241 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1867 u104 104),Z6004,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2720 113),(R Z7344 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),Z5472,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R Z6464 u104 104),Z2230,Z2230⟩,⟨Z2877,(R Z7663 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4251 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1475 29),(R Z5643 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6696,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3042,Z7777,Z3042,Z3042⟩⟩,⟨⟨(R Z906 u20 20),(R Z4596 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5799 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2586 49),(R Z7000 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3229⟩,⟨⟨Z1106,(R (R (R Z5258 u15 15) u79 79) u96 96),Z1106,Z1106⟩,⟨Z1943,Z6084,Z1943,Z1943⟩,⟨Z2768,(R Z7382 u64 64),Z2768,Z2768⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z5503,Z1342,Z1342⟩,⟨(R u12 Z2249 12),(R Z6528 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2939 113),(R Z7688 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4364,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1501 29),Z5696,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R Z6821 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7818,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4723,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,(R (R Z5843 u106 106) u112 112),Z1818,Z1818⟩,⟨Z2626,(R (R Z7151 u64 64) u104 104),Z2626,Z2626⟩,Z3292⟩,⟨⟨Z1143,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1143,Z1143⟩,⟨(R u103 Z2015 103),Z6180,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,(R (R Z7521 u28 28) u64 64),Z2784,Z2784⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1195,Z1195⟩,⟨(R u45 Z2084 45),Z6352,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R (R Z7587 u28 28) u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4209 u15 15) u79 79) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1382 u28 28),(R Z5572 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2298 45),Z6596,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2995 u106 106),(R Z7716 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4506,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),(R (R Z5744 u96 96) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z6856 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3098⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1838,Z5960,Z1838,Z1838⟩,⟨Z2671,(R Z7312 u104 104),Z2671,Z2671⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1234 84),(R Z5438 u112 112),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2198,Z6416,Z2198,Z2198⟩,⟨Z2856,(R Z7644 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1411,Z5616,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6656,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3026,(R (R Z7747 u64 64) u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u78 Z715 78),(R Z4570 u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5776,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6952,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z6020,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,(R (R Z7352 u28 28) u64 64),Z2742,Z2742⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,Z5478,Z1307,Z1307⟩,⟨Z2237,Z6480,Z2237,Z2237⟩,⟨(R Z2887 u104 104),Z7669,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u103 Z342 103),Z4322,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1484 93),(R (R Z5658 u96 96) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R Z6712 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R Z7798 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z923 84),Z4614,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,(R Z5807 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z7021 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1114,(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),Z1114,Z1114⟩,⟨Z1949,(R Z6100 u64 64),Z1949,Z1949⟩,⟨Z2772,Z7390,Z2772,Z2772⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z5522,Z1347,Z1347⟩,⟨Z2254,(R Z6540 u104 104),Z2254,Z2254⟩,⟨Z2952,(R Z7692 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z441 65),Z4385,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),(R (R Z5712 u96 96) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2501 49),(R Z6829 u28 28),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3081,(R Z7836 u64 64),Z3081,Z3081⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5210 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1822,(R Z5854 u112 112),Z1822,Z1822⟩,⟨(R Z2650 u20 20),(R Z7166 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,(R Z3312 u96 96)⟩,⟨⟨Z1147,(R (R Z5282 u15 15) u79 79),Z1147,Z1147⟩,⟨(R u103 Z2022 103),Z6188,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2791,(R Z7539 u104 104),Z2791,Z2791⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1199,(R (R Z5309 u15 15) u79 79),Z1199,Z1199⟩,⟨(R Z2133 u106 106),Z6368,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2832 103),Z7614,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z257,(R (R Z4214 u15 15) u79 79),Z257,Z257⟩,⟨Z1386,Z5576,Z1386,Z1386⟩,⟨(R u45 Z2303 45),(R Z6608 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,(R (R Z7726 u28 28) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4518 u96 96),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5754 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3103⟩,⟨⟨(R u84 Z1030 84),(R (R Z5232 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1852,Z5984,Z1852,Z1852⟩,⟨Z2675,Z7327,Z2675,Z2675⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u72 Z1243 72),(R (R Z5457 u96 96) u106 106),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2212,Z6432,Z2212,Z2212⟩,⟨(R Z2864 u64 64),(R Z7652 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4240 u15 15) u79 79),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u84 Z1448 84),Z5623,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2330 45),(R Z6672 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3031,(R Z7753 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4578,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,Z5783,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6975,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3196⟩,⟨⟨(R u93 Z1076 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6052,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,(R Z7369 u64 64),Z2749,Z2749⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1328 u28 28),(R Z5494 u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2241,(R Z6496 u28 28),Z2241,Z2241⟩,⟨(R Z2891 u104 104),Z7674,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u72 Z382 72),Z4334,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1489 93),(R Z5667 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),Z6772,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3050,(R (R Z7802 u64 64) u104 104),Z3050,Z3050⟩⟩,⟨⟨Z927,(R Z4660 u106 106),Z927,Z927⟩,⟨(R Z1791 u39 39),Z5812,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),(R Z7087 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3245⟩,⟨⟨Z1128,(R (R (R Z5267 u15 15) u79 79) u96 96),Z1128,Z1128⟩,⟨Z1968,Z6132,Z1968,Z1968⟩,⟨Z2776,(R Z7493 u104 104),Z2776,Z2776⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1353,Z5542,Z1353,Z1353⟩,⟨(R u12 Z2258 12),Z6548,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2962,(R Z7700 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R u12 Z473 12),Z4431,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1533 93),(R Z5719 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6833 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3085⟩,⟨⟨Z981,(R (R (R Z5215 u15 15) u79 79) u106 106),Z981,Z981⟩,⟨Z1826,Z5860,Z1826,Z1826⟩,⟨(R Z2654 u20 20),Z7231,(R Z2654 u20 20),(R Z2654 u20 20)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z1155,(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112),Z1155,Z1155⟩,⟨(R (R u103 Z2026 103) u104 104),Z6220,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2809,(R Z7543 u104 104),Z2809,Z2809⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1172,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1172,Z1172⟩,⟨Z2042,(R Z6252 u28 28),Z2042,Z2042⟩,⟨Z2818,Z7559,Z2818,Z2818⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z4200 u15 15) u79 79),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1358,(R Z5554 u112 112),Z1358,Z1358⟩,⟨Z2276,(R Z6568 u64 64),Z2276,Z2276⟩,⟨Z2979,(R (R Z7707 u28 28) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z512,Z4474,Z512,Z512⟩,⟨(R u29 Z1554 29),(R (R Z5734 u96 96) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6841,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3090⟩,⟨⟨(R u84 Z1019 84),(R (R Z5220 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,(R Z5867 u112 112),Z1831,Z1831⟩,⟨(R u84 Z2663 84),(R (R Z7247 u28 28) u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1216,Z5425,Z1216,Z1216⟩,⟨Z2157,Z6388,Z2157,Z2157⟩,⟨Z2843,(R Z7636 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R (R Z4226 u15 15) u79 79) u106 106),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1403,(R Z5598 u96 96),Z1403,Z1403⟩,⟨(R u109 Z2313 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3005,Z7734,Z3005,Z3005⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4543 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5760,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6873 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z1036 84),(R (R Z5237 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z7338,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),Z5469,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R Z6452 u28 28),Z2223,Z2223⟩,⟨Z2870,(R Z7660 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z300,(R (R Z4247 u15 15) u79 79),Z300,Z300⟩,⟨(R u29 Z1471 29),Z5640,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z6684,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3037,(R Z7770 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z900,Z4587,Z900,Z900⟩,⟨Z1750,Z5788,Z1750,Z1750⟩,⟨(R u49 Z2577 49),(R Z6987 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3208⟩,⟨⟨Z1091,(R (R Z5255 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1936,(R Z6072 u104 104),Z1936,Z1936⟩,⟨Z2762,Z7378,Z2762,Z2762⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1336,(R Z5499 u112 112),Z1336,Z1336⟩,⟨(R u12 Z2246 12),(R Z6516 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2928 113),(R Z7681 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z391 72),Z4354,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1497 93),(R (R Z5688 u106 106) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6818 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3060,(R Z7810 u104 104),Z3060,Z3060⟩⟩,⟨⟨(R Z958 u20 20),Z4714,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1808 103),(R Z5840 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R (R Z7127 u28 28) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3261⟩,⟨⟨Z1139,(R (R Z5274 u15 15) u79 79),Z1139,Z1139⟩,⟨(R Z1974 u104 104),Z6156,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,(R (R Z7514 u28 28) u104 104),Z2781,Z2781⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1187,(R (R Z5302 u15 15) u79 79),Z1187,Z1187⟩,⟨(R (R Z2054 u8 8) u39 39),Z6288,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2822,(R Z7577 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4206 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1378,(R (R Z5567 u106 106) u112 112),Z1378,Z1378⟩,⟨(R (R Z2293 u76 76) u112 112),Z6584,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2990,(R Z7712 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z522 12),(R Z4494 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1566 29),(R (R Z5738 u96 96) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6849,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3095⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1835,Z5942,Z1835,Z1835⟩,⟨Z2668,(R Z7286 u64 64),Z2668,Z2668⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z1230 72),Z5433,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2162,Z6404,Z2162,Z2162⟩,⟨Z2850,(R Z7641 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4232 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1408,Z5611,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6644,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,(R Z7743 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4563 u106 106),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5771 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6925,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3158⟩,⟨⟨(R u84 Z1040 84),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1869 u104 104),Z6008,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,(R Z7346 u28 28),Z2731,Z2731⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),Z5475,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2233,Z6468,Z2233,Z2233⟩,⟨Z2879,(R Z7665 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4252 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1476 29),(R Z5644 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R Z6700 u64 64),Z2382,Z2382⟩,⟨Z3043,Z7782,Z3043,Z3043⟩⟩,⟨⟨(R Z907 u20 20),Z4606,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1761,(R Z5800 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R Z7009 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1107,(R (R (R Z5259 u15 15) u79 79) u96 96),Z1107,Z1107⟩,⟨Z1945,Z6088,Z1945,Z1945⟩,⟨Z2769,Z7383,Z2769,Z2769⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,Z5511,Z1343,Z1343⟩,⟨(R u12 Z2251 12),(R (R Z6532 u28 28) u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2942,(R (R Z7689 u28 28) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),(R Z4378 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R Z5699 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6822,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7825,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u84 Z968 84),Z4727,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1819,(R (R Z5844 u106 106) u112 112),Z1819,Z1819⟩,⟨Z2628,Z7154,Z2628,Z2628⟩,Z3295⟩,⟨⟨Z1144,(R (R Z5279 u15 15) u79 79),Z1144,Z1144⟩,⟨(R u103 Z2016 103),Z6184,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,(R Z7523 u104 104),Z2785,Z2785⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1196,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1196,Z1196⟩,⟨(R u109 Z2121 109),Z6356,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),(R Z7589 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4210 u15 15) u79 79) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1383 u28 28),Z5573,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),(R Z6600 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u106 106),(R (R Z7717 u28 28) u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4510,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R Z6857 u104 104),Z2522,Z2522⟩,Z3099⟩,⟨⟨(R u84 Z1027 84),(R (R Z5229 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1846,Z5968,Z1846,Z1846⟩,⟨(R u84 Z2672 84),Z7313,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z1237 72),Z5441,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2199,(R Z6420 u104 104),Z2199,Z2199⟩,⟨Z2859,Z7645,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1412,Z5619,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6660,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3028,Z7748,Z3028,Z3028⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4574,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6958 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u29 Z1051 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6024,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,(R Z7354 u104 104),Z2743,Z2743⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1315,Z5479,Z1315,Z1315⟩,⟨Z2238,Z6484,Z2238,Z2238⟩,⟨Z2888,Z7671,Z2888,Z2888⟩⟩,⟨⟨(R u103 Z345 103),(R Z4326 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1485 93),(R Z5661 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6730 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3047,(R Z7799 u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z924 84),Z4616,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1786 u39 39),(R Z5808 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z7029,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3242⟩,⟨⟨Z1117,(R (R (R Z5264 u15 15) u79 79) u96 96),Z1117,Z1117⟩,⟨Z1950,Z6120,Z1950,Z1950⟩,⟨Z2773,(R Z7391 u64 64),Z2773,Z2773⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,Z5526,Z1348,Z1348⟩,⟨(R u12 Z2255 12),Z6541,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2953,(R (R Z7696 u28 28) u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z447 65),Z4386,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),(R Z5713 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z6830 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3082,Z7844,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z972 84),(R (R (R Z5211 u15 15) u79 79) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1823,(R Z5856 u112 112),Z1823,Z1823⟩,⟨(R Z2651 u20 20),(R Z7207 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z1148,(R (R Z5283 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u103 Z2023 103),(R Z6192 u28 28),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2794,(R Z7540 u104 104),Z2794,Z2794⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1201,(R (R Z5310 u15 15) u79 79),Z1201,Z1201⟩,⟨Z2147,(R Z6372 u104 104),Z2147,Z2147⟩,⟨(R u103 Z2833 103),Z7625,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z266,(R (R Z4216 u15 15) u79 79),Z266,Z266⟩,⟨Z1394,(R Z5577 u112 112),Z1394,Z1394⟩,⟨(R u45 Z2304 45),(R Z6612 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3000,(R Z7727 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u12 Z567 12),(R Z4520 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5756 u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z6863,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3105⟩,⟨⟨(R u84 Z1031 84),(R (R Z5233 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,(R Z5988 u28 28),Z1853,Z1853⟩,⟨Z2681,(R Z7332 u28 28),Z2681,Z2681⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R u72 Z1246 72) 84),(R (R Z5459 u96 96) u112 112),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨Z2217,Z6436,Z2217,Z2217⟩,⟨(R Z2865 u64 64),Z7653,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4242 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u84 Z1454 84),(R Z5632 u106 106),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,(R Z7758 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4579,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z5784,Z1734,Z1734⟩,⟨(R u113 Z2558 113),(R Z6981 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3199⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6056,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R Z7370 u104 104),Z2750,Z2750⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1330 u28 28),Z5495,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2242,(R Z6500 u28 28),Z2242,Z2242⟩,⟨(R Z2892 u104 104),(R Z7677 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4336,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1490 93),Z5668,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),Z6774,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3051,(R Z7803 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z929,(R Z4662 u106 106),Z929,Z929⟩,⟨(R u103 Z1796 103),Z5813,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),Z7100,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3246⟩,⟨⟨Z1131,(R (R Z5268 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1969,Z6136,Z1969,Z1969⟩,⟨Z2777,(R Z7501 u28 28),Z2777,Z2777⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4194 u15 15) u79 79),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1354,(R Z5546 u112 112),Z1354,Z1354⟩,⟨Z2259,Z6552,Z2259,Z2259⟩,⟨Z2963,(R Z7702 u28 28),Z2963,Z2963⟩⟩,⟨⟨(R u12 Z475 12),(R Z4442 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5720 u96 96) u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2509 113),(R Z6834 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3086⟩,⟨⟨Z988,(R (R Z5216 u15 15) u79 79),Z988,Z988⟩,⟨Z1827,Z5861,Z1827,Z1827⟩,⟨Z2659,Z7235,Z2659,Z2659⟩,Z3317⟩,⟨⟨Z1158,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1158,Z1158⟩,⟨(R (R u103 Z2027 103) u104 104),Z6228,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z7544 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31982 ok31982)
