import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s36028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 7305793433487435923464) (lf 57349)) (node (lf 8486285992611741450374) (lf 1144024269602144328) (lf 972878680488017976) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 963870387090407478) (lf 14430036103) (lf 14430036103)) (node (lf 1974473) (lf 1135017065582329928) (lf 1974473) (lf 1974473))) (node (node (lf 1188989884648439812) (lf 864780749122306076) (lf 6125057700878335901710) (lf 1188989884648439812)) (node (lf 167129056133164) (lf 1080950782456741916) (lf 167129056133164) (lf 167129056133164)) (node (lf 184724396580940) (lf 7527136367765052981292) (lf 184724396580940) (lf 184724396580940)) (node (lf 16577896691) (lf 972862740790706184) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557007381) (lf 112163273637964) (lf 972858889278717972) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 9298059818845317169180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 7896125293534955274286) (lf 778315) (lf 778315)) (node (lf 1139548161054572732) (lf 1130504671606538262) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663780156267462668) (lf 131953476263988) (lf 7305739405685070168100) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 7379517371482252951582) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 7896071254737473241142) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162407) (lf 1062957274601717828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3195235) (lf 9076861008551869251592) (lf 1597579)) (node (lf 7181033515) (lf 117653516222531) (lf 8707836088069808390212) (lf 7181033515)) (node (lf 110514274869385) (lf 1008916278968844360) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944442740780) (lf 1144026463994544204) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 42334217805837) (lf 131954482839580) (lf 891790796914212878) (lf 42334217805837)) (node (lf 64324987412517) (lf 6641602571436743295004) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 8265060173910305767468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980596) (lf 828747552983023628) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080563207) (lf 864785697394393132) (lf 7231871356900223533078) (lf 2080563207)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1135039059170656302) (lf 1728715) (lf 1728715)) (node (lf 8523620417) (lf 972867689868099620) (lf 8523620417) (lf 8523620417))) (node (node (lf 14966579351) (lf 100061195821110) (lf 1071946878650286116) (lf 14966579351)) (node (lf 12953575599) (lf 7896107270340352737310) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 963870381587464246) (lf 1990891) (lf 1990891)) (node (lf 3522869) (lf 118757658394704) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 3277175) (lf 9002749775282748817420) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 1135024764781297750) (lf 9003074076237361938520) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 1144031964371599446) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 1135030259721961556) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 864777994370547742) (lf 738671705970737172) (lf 1171471)) (node (lf 134702322458773) (lf 9297942725255005323292) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1144046258291195948) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421719) (lf 828747553117241358) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963857191810515078) (lf 810743601377476654) (lf 9076626829067826954262) (lf 963857191810515078)) (node (lf 1548459) (lf 1008898686111711262) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1080969475765305396) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 1071947981182058534) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 918839882200670272) (lf 8707745999584586399782) (lf 1351843)) (node (lf 106115624304824) (lf 9298122870339612098590) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 900825484228100160) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 666607514862911496) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 7969885229540465754124) (lf 2617368583)) (node (lf 25841409253391) (lf 139654083887171) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 7084360466799689891884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 698139315229851656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9597722761) (lf 1134996726899245086) (lf 972858889278455828) (lf 9597722761)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 7379562416274619760686) (lf 6510288983) (lf 6510288983)) (node (lf 1777849) (lf 882786895388696596) (lf 1777849) (lf 1777849))) (node (node (lf 1261056275651919880) (lf 1144009973803499566) (lf 8707836062781040951318) (lf 1261056275651919880)) (node (lf 4362575917) (lf 7379481342685233922078) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 131953475616820) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 1130511270958104632) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436549) (lf 1144019869408149568) (lf 108857020432432) (lf 125906229436549)) (node (lf 112713432342661) (lf 918829992770109486) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892519) (lf 1144019866924777536) (lf 1892519) (lf 1892519)) (node (lf 3375437) (lf 9002686722688942260232) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 90119) (lf 3359067) (lf 9002893888271801679880) (lf 90119)) (node (lf 92919941079177) (lf 963882476215304259) (lf 8707836081472738623544) (lf 92919941079177)) (node (lf 48933166964805) (lf 1144014372185554998) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080990369708572840) (lf 9298122893429356281928) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 13490266249) (lf 900827138327379996) (lf 7305649321597894688782) (lf 13490266249)) (node (lf 3691421747) (lf 783718704608559132) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1080969475228434476) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1071941932593037320) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 16107503779) (lf 9002983966861419020308) (lf 46732801187861)) (node (lf 35737953558581) (lf 8265060165114212745244) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 9371864819434403758126) (lf 679963) (lf 679963)) (node (lf 8523800687) (lf 972862741730230294) (lf 8523800687) (lf 8523800687))) (node (node (lf 103914386137229) (lf 1135014320561684532) (lf 7305793448880598712356) (lf 103914386137229)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 9371810780636921724982) (lf 843843) (lf 843843)) (node (lf 3309863) (lf 1130538759554515012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3162479) (lf 6051198665889813790732) (lf 1089541)) (node (lf 11745452171) (lf 16107462740) (lf 9076861041537218084932) (lf 11745452171)) (node (lf 119310502109321) (lf 1008918477992099916) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 9371909871923351961676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11610988683) (lf 1144003926019784732) (lf 8707836058382994440206) (lf 11610988683)) (node (lf 64324987297813) (lf 7527046286976412385308) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1008900880974118956) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 85221547048972) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5838921751) (lf 900827139401121836) (lf 882787994900496406) (lf 5838921751)) (node (lf 516157) (lf 1135039057962696732) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 7379517383576880857140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 1098968479434702884) (lf 3187075) (lf 3187075))) (node (node (lf 12953313437) (lf 1008906383028650038) (lf 9002983975657512042532) (lf 12953313437)) (node (lf 12819292319) (lf 9371846796239801221150) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1144014369366638646) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 134150821412944) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 891789696731316236) (lf 11074117765)) (node (lf 846771849111306380) (lf 1144031966183538774) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 138554572603516) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 1144052852273938516) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997189164187654) (lf 900827138461597726) (lf 738671708118220820) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 7379508363183486566428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 7527082325669036064814) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 1071941932995690510) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026205551422750854) (lf 864786796906020910) (lf 8707745990788493377558) (lf 7896026205551422750854)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 8265042163909842763828) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 107762541953072) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 107215269298240) (lf 1062940778772955174) (lf 1351717)) (node (lf 680003) (lf 1135039058096914462) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 9298059838636526469184) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 666607517010395144) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 878288799225069596) (lf 8707836057283482812428) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 1144052856904466556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681615) (lf 7896017206044386557996) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 747682759421771784) (lf 17114718443) (lf 17114718443))) (node (node (lf 9530605704) (lf 1144001175226966046) (lf 7305739396888977145876) (lf 9530605704)) (node (lf 93696104703966975552176150) (lf 9371765730346996776988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385289) (lf 8265006131814288850990) (lf 5973385289) (lf 5973385289)) (node (lf 2072827) (lf 85222083919892) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 864790095440904244) (lf 7305658340891777351716) (lf 1269787)) (node (lf 4094074909) (lf 9297942726354516951070) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 1080981570393391156) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 972878684984377400) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 129749620490288) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 1135002774884286510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 9371909865326282195008) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 747672310303211528) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8707754990291166740488) (lf 1335429)) (node (lf 11342766217) (lf 131955087138892) (lf 9076861034940148318264) (lf 11342766217)) (node (lf 48933166964745) (lf 963875884648546368) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 9371954905720602493000) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 85767544659996) (lf 9076536752677232869390) (lf 2885804043)) (node (lf 16308936883) (lf 900812294920405020) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 900814489111822380) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724904574675183108148) (lf 698139315498287116) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 85771907383428) (lf 138551552704636) (lf 738672805482364950) (lf 85771907383428)) (node (lf 1405158271937331252) (lf 963856087936303132) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810643) (lf 1135002771931168814) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 1071941933532561430) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551816850382935736334) (lf 864791194952532022) (lf 9002893903664964468772) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1080973873946099766) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 1130522267014070342) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 6051207673089068548108) (lf 4630585349)) (node (lf 26941055131685) (lf 138551552344148) (lf 8707836089169320017990) (lf 26941055131685)) (node (lf 1663051) (lf 117659019165780) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 1135039061183922252) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 774708756708950046) (lf 6789077440436839301140) (lf 13758472325)) (node (lf 93091568025198314593222676) (lf 1080958479038251036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 8265105209906579554348) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 1071941932861472780) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615985488019) (lf 94563637682220) (lf 1107967979624464406) (lf 100615985488019)) (node (lf 516147) (lf 783718704742776862) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1080963978207084596) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 1130504672680280102) (lf 3293443) (lf 3293443))) (node (node (lf 15101075615) (lf 131954483052598) (lf 972868784883105830) (lf 15101075615)) (node (lf 17114325151) (lf 9298077834343338311710) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 9371909859828724056118) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1071986464089030764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7231952416195958210572) (lf 13221798021)) (node (lf 1062952877763625100) (lf 1135030262339436640) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 6715398563727063498796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 1144046261109768278) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 86867056287774) (lf 9076536755975767752724) (lf 11745222791)) (node (lf 31339772796967) (lf 8264952078723155656732) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 9371756733043346669614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896665) (lf 1130485979774369812) (lf 16577896665) (lf 16577896665))) (node (node (lf 3825393673) (lf 918841538044854318) (lf 891795194960723990) (lf 3825393673)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 918833285667848244) (lf 8523620447) (lf 8523620447)) (node (lf 3244303) (lf 10402529328) (lf 3244303) (lf 3244303))) (node (node (lf 10773348927598900822020) (lf 1008911880586788928) (lf 972878680487821360) (lf 10773348927598900822020)) (node (lf 1728707) (lf 810742502201393196) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 8265060184905422045248) (lf 7449927751) (lf 7449927751)) (node (lf 3342661) (lf 6124994647185017716744) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 774704902311346204) (lf 6789068429939049660430) (lf 13355786375)) (node (lf 855780147877691534) (lf 6641539521041959993372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122059348295822) (lf 9371756731943835041836) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203773452463) (lf 828747552714588168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 95668787241006) (lf 9002839851673342902292) (lf 12013707411)) (node (lf 101717107859607) (lf 7896071240443822080028) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 7527172397661583638574) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 1062934734143586324) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 918833290969448500) (lf 882795691481890852) (lf 1302683)) (node (lf 8389107741) (lf 7527082316872943042590) (lf 8389107741) (lf 8389107741)) (node (lf 6510338137) (lf 9298167918430513791028) (lf 6510338137) (lf 6510338137)) (node (lf 3490079) (lf 1098979474550980664) (lf 3490079) (lf 3490079))) (node (node (lf 10847144912192639614982) (lf 963880282359513160) (lf 7305793459875714990136) (lf 10847144912192639614982)) (node (lf 12027664485213765386246) (lf 963869287578779700) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175128777) (lf 1144046259633373248) (lf 16175128777) (lf 16175128777)) (node (lf 3391829) (lf 891787497708060680) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1098953083654373384) (lf 1335431)) (node (lf 828755251310133384) (lf 1144026466477916236) (lf 9002902928456405270596) (lf 828755251310133384)) (node (lf 48933703852041) (lf 1144019869743693888) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 963882476215369804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 1008895937198424092) (lf 7305793436785970806798) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 131952670900252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 9298059827641410191404) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 1130493675819008012) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966516703364) (lf 878297596391964716) (lf 738672807629848598) (lf 98966516703364)) (node (lf 106115288719529) (lf 1144000075715477532) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 9371909855430677545006) (lf 1827027) (lf 1827027)) (node (lf 1148555359906676926) (lf 828752501791981604) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960982613777367054) (lf 900827140072210486) (lf 8707755005684329529380) (lf 10551960982613777367054)) (node (lf 4228243487) (lf 1080969474288910366) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 7896125297933001785398) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 1130534361642156102) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 7231862344203410636812) (lf 2483200005)) (node (lf 59926672416805) (lf 1008923970718318659) (lf 1098997064119550032) (lf 59926672416805)) (node (lf 1663115) (lf 139649252048980) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 131955757334612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093893) (lf 878300893987373086) (lf 7969669061156398088212) (lf 112710479093893)) (node (lf 101716973625493) (lf 7084333436405832597532) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 1080987067414741036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783927) (lf 738675560569667598) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171532423) (lf 131954482970668) (lf 7969822184643240591382) (lf 118208171532423)) (node (lf 1007667) (lf 900812295054622750) (lf 1007667) (lf 1007667)) (node (lf 6241820701) (lf 7527136372163099492404) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1130512369261789222) (lf 3514795) (lf 3514795))) (node (node (lf 1843393) (lf 1144014369366499382) (lf 7969822193439333613606) (lf 1843393)) (node (lf 4362543153) (lf 1134993975838146590) (lf 4362543153) (lf 4362543153)) (node (lf 1941733) (lf 1135039059707527222) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 1099009161364930670) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 882782498147827724) (lf 1543577607)) (node (lf 61026184060971) (lf 138554572562556) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629901) (lf 1080959579623637036) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194347) (lf 9372081019704308629600) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433743) (lf 1008893184392585246) (lf 7969741118750436147220) (lf 1433743)) (node (lf 31339772698647) (lf 7084369465202851627036) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 8264961095818015064110) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577667257) (lf 85222083657748) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972860937) (lf 1008901980485607470) (lf 9076689879462610255894) (lf 5972860937)) (node (lf 2056347) (lf 9297933719155262193694) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 9298077846437966217268) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 130852286480432) (lf 3424537) (lf 3424537))) (node (node (lf 99517145063557) (lf 131954483134528) (lf 891820483057057840) (lf 99517145063557)) (node (lf 97926090784102505085681668) (lf 1008900885806055468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 963875879145603136) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 7305586267904576503816) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 810733699330375708) (lf 6051207674188580175886) (lf 11208417415)) (node (lf 1071961176664227982) (lf 7526983236581629083676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770662473870) (lf 1080963977670213676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194349) (lf 891797947497889800) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 105564391891008) (lf 7969876226739257507860) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 1080973873409228846) (lf 761939) (lf 761939)) (node (lf 139104664527069) (lf 738675561106538518) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478020865789331144716) (lf 963869287243235380) (lf 1062939679261065252) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 1080962877219045406) (lf 16980123837) (lf 16980123837)) (node (lf 6510288977) (lf 9372080995515052818484) (lf 6510288977) (lf 6510288977)) (node (lf 3227941) (lf 107762542051396) (lf 3227941) (lf 3227941))) (node (node (lf 127005338443943) (lf 131954817695811) (lf 9002893914660080746552) (lf 127005338443943)) (node (lf 14430052551) (lf 1144013272673927220) (lf 14430052551) (lf 14430052551)) (node (lf 1974501) (lf 9371864833728054919240) (lf 1974501) (lf 1974501)) (node (lf 3539285) (lf 7305739390291907379208) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 882780299124572168) (lf 90117)) (node (lf 8486322021408760414342) (lf 112161125466188) (lf 1062950674377605176) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 1008906383364194358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974441) (lf 1144024264971288648) (lf 1974441) (lf 1974441))) (node (node (lf 13490004103) (lf 864776894858919964) (lf 738668407435853838) (lf 13490004103)) (node (lf 167130062790702) (lf 9297870667660967264284) (lf 167130062790702) (lf 167130062790702)) (node (lf 184724396580936) (lf 864785692092792876) (lf 184724396580936) (lf 184724396580936)) (node (lf 16443662547) (lf 1130522262853320712) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 117659019796566) (lf 1107966880113098772) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 9371846795140289593372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 8265060175009817395246) (lf 1007711) (lf 1007711)) (node (lf 1139548160517701820) (lf 882790749182656534) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10537312397) (lf 131954483036212) (lf 828752496758816804) (lf 10537312397)) (node (lf 16980091053) (lf 7527091324072197799966) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 8265006136212335362102) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 1130533261996294212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3309923) (lf 6051171644292049518604) (lf 1335443)) (node (lf 11745468587) (lf 117660831105108) (lf 8781623064364780814404) (lf 11745468587)) (node (lf 14564270279) (lf 131954818482248) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091627) (lf 8265105227498765598796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887797112474035109892) (lf 1134996726765027356) (lf 7969885230639977381902) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 6715389547731715719196) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 1080976072298299436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 882790748511567884) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 864785690951942188) (lf 747680006884605974) (lf 3691241495)) (node (lf 12416622761) (lf 1080987066340999196) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 1144046258425413678) (lf 1728667) (lf 1728667)) (node (lf 8389402689) (lf 1062939682415673380) (lf 8389402689) (lf 8389402689))) (node (node (lf 12819095695) (lf 107214598209590) (lf 1098968476817162276) (lf 12819095695)) (node (lf 12953575583) (lf 8265042151815214858270) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1008906378532257846) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 138003205521488) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3309943) (lf 9076536751577721241612) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 1135024762163740739) (lf 9076861052532334362712) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 131956429095008) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167116) (lf 1144037459110920276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25840603750411) (lf 878307491057238046) (lf 6789140490831622602772) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 9371729701549977747484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 9372080991117006307372) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 882790748645785614) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851410) (lf 819750800632234030) (lf 7305793441184017317910) (lf 963870386419851410)) (node (lf 1548443) (lf 131952670916638) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 9298023803242437673012) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 1107976778201088038) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 918841539252813888) (lf 891803991053746214) (lf 1368227)) (node (lf 565315) (lf 9371909846634584522782) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 7896107289032050409536) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 6789068426640514777096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3342721) (lf 8707754992490189996044) (lf 4764852231)) (node (lf 61026049810471) (lf 139654084452478) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 7379508371979579588652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 666607519896076296) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171597) (lf 1134993975838007326) (lf 1062930883168043028) (lf 1171597)) (node (lf 93694038668630720082395158) (lf 8264961085922410414108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 7527136368864564609070) (lf 5973401673) (lf 5973401673)) (node (lf 135256306548920) (lf 882790749048438804) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1261056277933637652) (lf 819754099167117364) (lf 9076861016248450646038) (lf 1261056277933637652)) (node (lf 4362575901) (lf 7527055295275178770462) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1135006070466052148) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 891813891691561016) (lf 3473693) (lf 3473693))) (node (node (lf 8412526040113757855906) (lf 1144019866924638272) (lf 972886377069330480) (lf 8412526040113757855906)) (node (lf 1026932878649893058) (lf 95668786593838) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 8265105220901695832128) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 9076473698983914684424) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 9076680864566774104072) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1008918473160097859) (lf 8781623057767711047736) (lf 11342766245)) (node (lf 40136939708425) (lf 900825489865244736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 9371909869724328706120) (lf 1925227) (lf 1925227))) (node (node (lf 900812293645844612) (lf 918820090991370268) (lf 738668409583337486) (lf 900812293645844612)) (node (lf 7717969971) (lf 810740302372831260) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 9298023798844391161900) (lf 16309215443) (lf 16309215443)) (node (lf 64329148440629) (lf 1107970729612066824) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516339626131) (lf 16107724968) (lf 9003074038853966594068) (lf 99516339626131)) (node (lf 3825655861) (lf 1080976071224557596) (lf 3825655861) (lf 3825655861)) (node (lf 1007691) (lf 963865983540953134) (lf 1007691) (lf 1007691)) (node (lf 8523800671) (lf 972859991139221526) (lf 8523800671) (lf 8523800671))) (node (node (lf 121506572181645) (lf 1144013272338382900) (lf 882795692287361060) (lf 121506572181645)) (node (lf 4362592311) (lf 1080963976730689566) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 900819986669961270) (lf 843811) (lf 843811)) (node (lf 3326247) (lf 108862053679174) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3244399) (lf 666609713886167052) (lf 872488965)) (node (lf 15772016811) (lf 16106815555) (lf 972886377069412422) (lf 15772016811)) (node (lf 13490495625) (lf 131955086917708) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639725) (lf 1080987069562224716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758472331) (lf 1144000075715338268) (lf 9076861011850404134926) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 774704903452196892) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 131952938745900) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390070) (lf 972862741059141644) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30238650327059) (lf 918828892922937388) (lf 891795194289455126) (lf 30238650327059)) (node (lf 499763) (lf 1144046257217454108) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 7527091336166825705524) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1107975678689460260) (lf 3195139) (lf 3195139))) (node (node (lf 15100797085) (lf 1008906378532118582) (lf 9076770951952484466724) (lf 15100797085)) (node (lf 17114325175) (lf 918821191039942686) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 8265105215404137693238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522871) (lf 1062968269717995608) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 76971183046668) (lf 13221601413)) (node (lf 1062952877763674276) (lf 131956429054048) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 139654084231294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1080987070233313366) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1215997190170861578) (lf 918823944785068062) (lf 7969732111551181389844) (lf 1215997190170861578)) (node (lf 9002857884217955877012) (lf 7527082315773431414812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 8264952088618760306734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 1130534357884059662) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675913) (lf 900815593925050414) (lf 8781532967083465801750) (lf 1543675913)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1080973873811882036) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 138001863180336) (lf 3293453) (lf 3293453))) (node (node (lf 29140078338053) (lf 963875884313002048) (lf 9076861025044543668262) (lf 29140078338053)) (node (lf 1614019) (lf 1144046257351671838) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 9371846814931498893376) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 7969660047360073564168) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 92369916755996) (lf 9076861010750892507148) (lf 9597689991)) (node (lf 131403384971431) (lf 756691609286066204) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 8264952087519248678956) (lf 16040648847) (lf 16040648847)) (node (lf 140203773485231) (lf 1130494775062216712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 1144021518340046878) (lf 828743700665794580) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 7379562406379015110684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 1080969475362652206) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 972862741596012564) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 864790088998453300) (lf 747687703466000420) (lf 237595)) (node (lf 8389107765) (lf 9371729702649489375262) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 9298122882434240004148) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 1062950677531951160) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 109956800512067) (lf 1062968266563715120) (lf 1368103)) (node (lf 1026932878448541828) (lf 1144009974139043886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 1080987068756918336) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 7969741112153366380552) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 9002902895471056437256) (lf 1597573)) (node (lf 12416524453) (lf 1135019267223158860) (lf 891820483728162884) (lf 12416524453)) (node (lf 48933703852101) (lf 1008911880922333248) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 1135039060915486792) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 107212853379100) (lf 828740400520232974) (lf 9597722763)) (node (lf 12282388627) (lf 918826693429919772) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369477) (lf 7896107278036934131756) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549875) (lf 666609718919331852) (lf 16980549875) (lf 16980549875))) (node (node (lf 98966516703378) (lf 139649252352126) (lf 6789140491931134230550) (lf 98966516703378)) (node (lf 106115288719541) (lf 1008892084881096732) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1144009971320127534) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 747687708499165220) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960965571011592206) (lf 864791188510081078) (lf 9076680879959936892964) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 9298059833138968330294) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 1062958374113345606) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 6125057699778824273932) (lf 1409392645)) (node (lf 24741897609229) (lf 139648916504660) (lf 9076861042636729712710) (lf 24741897609229)) (node (lf 1679563) (lf 123156577386580) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 1144046260438679628) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11611119757) (lf 774706001822973982) (lf 7231799298206673846292) (lf 11611119757)) (node (lf 99517816152213) (lf 9297933718055750565916) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1080981569856520236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 1098963530625744908) (lf 16577880247) (lf 16577880247))) (node (node (lf 118208171532435) (lf 1008900885470511148) (lf 7231952421693516349462) (lf 118208171532435)) (node (lf 516139) (lf 810740302507048990) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 9297978767246163886132) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 882796796832153638) (lf 3318163) (lf 3318163))) (node (node (lf 1581213) (lf 1135007172595253302) (lf 1107976775717486630) (lf 1581213)) (node (lf 9371810785588483047582) (lf 9371864810638310735902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 1080987068085829686) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1099008061853302892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 828739302619283468) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1135030259721961539) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 7084333445201925619756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648386740300103782) (lf 9372081014206750490710) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1171591) (lf 963859941058854942) (lf 6789149498030877360148) (lf 1171591)) (node (lf 31339772796951) (lf 1080962877084827676) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 7084369475098456277038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896633) (lf 738675560972320788) (lf 16577896633) (lf 16577896633))) (node (node (lf 5972877321) (lf 95668451049518) (lf 8707754997987748134934) (lf 5972877321)) (node (lf 2056371) (lf 7895981169550786134046) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 7896125296833490157620) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 118757658394672) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414894044026257412) (lf 1008911876090257472) (lf 1062950674377408560) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 900814494748966956) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1080976073640476736) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 675614714117668872) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 783715955829489692) (lf 7231790287708884205582) (lf 10134610055)) (node (lf 1071961176664260774) (lf 6715326497336932417564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855441318030) (lf 7084369473998944649260) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 1130504670667014152) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 107214062026798) (lf 9076626827968315326484) (lf 14161191059)) (node (lf 135802102669479) (lf 8265006121918684200988) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 900815588623450158) (lf 14564384969) (lf 14564384969)) (node (lf 8389566573) (lf 1062930884175167508) (lf 8389566573) (lf 8389566573))) (node (node (lf 1269907) (lf 98966985932852) (lf 891802890870849572) (lf 1269907)) (node (lf 12953559221) (lf 810734799982854174) (lf 12953559221) (lf 12953559221)) (node (lf 6510338129) (lf 9371954894725486215220) (lf 6510338129) (lf 6510338129)) (node (lf 3522847) (lf 1107986673805738040) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120685952352403462) (lf 963880284506996808) (lf 882806687403638840) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 1008905283852566580) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175128745) (lf 9372081002112122585152) (lf 16175128745) (lf 16175128745)) (node (lf 3424597) (lf 74772159791112) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 8707836055084459556872) (lf 1597575)) (node (lf 1400875) (lf 1144026463994478659) (lf 972885277557784644) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 918844286421270600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 1008918473160163404) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 1008892084880957468) (lf 882783597659455502) (lf 42333143932939)) (node (lf 1482805) (lf 1134999475544096796) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9371846803936382615596) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 747682759690207244) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 810742501865848876) (lf 7969732112650693017622) (lf 1237015)) (node (lf 12953526455) (lf 8265105201110486532124) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1080987067548958766) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 882795697320525860) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572064459407374) (lf 918834390481076278) (lf 9002902910864219226148) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 9298023791147809767454) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 8265060179407863906358) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 1098987171132375110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3162487) (lf 7305649320498383061004) (lf 4630683653)) (node (lf 59926672416781) (lf 131955757965398) (lf 1108004263508508752) (lf 59926672416781)) (node (lf 1679437) (lf 1008923975550238806) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1135024762163740756) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 819744752982736926) (lf 8707538824106122330132) (lf 112711552835717)) (node (lf 134702591025317) (lf 783712102706954268) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 9298167914032467279916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 1130493675953225742) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 1135001675037114412) (lf 8707691947592964833302) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 918826693564137502) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 864790090139303988) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 91269867634726) (lf 3547567) (lf 3547567))) (node (node (lf 123158188507292) (lf 900825489529700416) (lf 7305793449980110340134) (lf 123158188507292)) (node (lf 11806208975238779568176) (lf 1144001175227105310) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2007269) (lf 1144046258962284598) (lf 2007269) (lf 2007269)) (node (lf 3375425) (lf 7231763262812585050120) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 7969876222341210996748) (lf 2617319431)) (node (lf 26941189316623) (lf 138554572243011) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464516) (lf 9297942734051098345516) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 1144052859924365436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222795) (lf 131952335372318) (lf 828743699055116308) (lf 11745222795)) (node (lf 65424767508519) (lf 7379517370382741323804) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 1080963977804431406) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007257) (lf 828747553519894548) (lf 2007257) (lf 2007257))) (node (node (lf 5973155861) (lf 131953073610798) (lf 972859988790345750) (lf 5973155861)) (node (lf 9224227824150015983770) (lf 9371720695450234617886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 9371864822732938641460) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 134150821412912) (lf 3490073) (lf 3490073))) (node (node (lf 125906229469349) (lf 1135012670153392192) (lf 107757508788272) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 131952939434028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958119) (lf 1008911876090396736) (lf 1958119) (lf 1958119)) (node (lf 3293511) (lf 675614716265152520) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 819744752848519196) (lf 6124994650483552600078) (lf 13355901063)) (node (lf 35737416622125) (lf 711654508668895260) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 9297978762848117375020) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175186156) (lf 1130512367248523272) (lf 16175186156) (lf 16175186156))) (node (node (lf 1220629) (lf 109962438402120) (lf 8707745989688981749780) (lf 1220629)) (node (lf 7010591510958326464662) (lf 900805693018800156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 9298059828740921819182) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 747682760361295894) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478164980977407000588) (lf 963877534721294388) (lf 1071946878650023972) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 9297969747952281223198) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 7379562420672666271798) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260709) (lf 138001863278660) (lf 3260709) (lf 3260709))) (node (node (lf 100617059360903) (lf 131954818703432) (lf 9076680890955053170744) (lf 100617059360903)) (node (lf 13490512007) (lf 864791195288076342) (lf 13490512007) (lf 13490512007)) (node (lf 16175112361) (lf 963880277192114248) (lf 16175112361) (lf 16175112361)) (node (lf 3359063) (lf 828737103596027912) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 7969876220142187741192) (lf 286725)) (node (lf 8486322024707295297670) (lf 112155823800387) (lf 1098979471933440056) (lf 8486322024707295297670)) (node (lf 1646665) (lf 131953610522678) (lf 1646665) (lf 1646665)) (node (lf 16174882985) (lf 8265105225299742343240) (lf 16174882985) (lf 16174882985))) (node (node (lf 11342520453) (lf 878307490923020316) (lf 6789140487533087719438) (lf 11342520453)) (node (lf 167130062790700) (lf 9371657643955939688476) (lf 167130062790700) (lf 167130062790700)) (node (lf 1513262256791060552) (lf 7896071249239915102252) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662515) (lf 1062934733338279944) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704425477) (lf 123156577935456) (lf 8707836061681529323540) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 918820091528314908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 1080976072432517166) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 891797948437413910) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684861589) (lf 1135006073083625524) (lf 7969822192339821985828) (lf 12684861589)) (node (lf 16980091037) (lf 819741999237611550) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1080969475899523126) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 1071964473856475204) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3244397) (lf 7969633027961332547596) (lf 1597587)) (node (lf 11611234443) (lf 123156241842260) (lf 9002983993249698086980) (lf 11611234443)) (node (lf 13490512009) (lf 1144024267790205000) (lf 13490512009) (lf 13490512009)) (node (lf 132507057873101) (lf 1080981572004003916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 1134992876326379548) (lf 972855590743834638) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 7084324429206577840156) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 9298077842039919706156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 891797947766325260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838725143) (lf 878307491996762156) (lf 8781397859094644441110) (lf 5838725143)) (node (lf 12953526441) (lf 9298167905236374257692) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 9372080992216517935150) (lf 2056395) (lf 2056395)) (node (lf 211114689265760) (lf 1130533259848810532) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 8191210140077751713934) (lf 963870381587324982) (lf 1107975676206120996) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1080973872335487006) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 131953609834550) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 129752774836304) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3342711) (lf 7969741114352389636108) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 1135024766928781398) (lf 9076870070726705397868) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 1135030262674980960) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167084) (lf 138554572243028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 900809546275553310) (lf 7231862348601457147924) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 6715425576528734748700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 7084360467899201519662) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 85221681266702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870385950048390) (lf 819750794189783086) (lf 882787995705966614) (lf 963870385950048390)) (node (lf 2056381) (lf 1134999475678314526) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 9371810779537410097204) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 101165472088112) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 105564055699520) (lf 7969885243834116915238) (lf 1400995)) (node (lf 581699) (lf 1080987066475216926) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 8265042170506912530496) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 7231790284410349322248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 734173611149213724) (lf 972854491232206860) (lf 2617434119)) (node (lf 61026049777679) (lf 1144052854756982908) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 7527082324569524437036) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 698140414741495816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171593) (lf 1135014319085289502) (lf 1071938082557001748) (lf 1171593)) (node (lf 93696104730989123407855654) (lf 1080963976596471836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 864786791604420654) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 891797948303196180) (lf 1024123) (lf 1024123))) (node (node (lf 1261056277933637640) (lf 878301994975412276) (lf 6789149506826970382372) (lf 1261056277933637640)) (node (lf 8389140541) (lf 8264925058224903012382) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 1144013269855010868) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 1130512370469748792) (lf 3490077) (lf 3490077))) (node (node (lf 8412490009117514285188) (lf 1144021520621748288) (lf 1062958370958917680) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 963865989043896366) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1080981571198697536) (lf 16040911047) (lf 16040911047)) (node (lf 3440973) (lf 738665111048454152) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 891787498379329544) (lf 1106053)) (node (lf 101716168335497) (lf 1008918479804039244) (lf 9002983986652628320312) (lf 101716168335497)) (node (lf 48933703852103) (lf 918839888374759488) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 1080987069293789256) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 918841536836894748) (lf 7969732108252646506510) (lf 1138699)) (node (lf 12282405043) (lf 819747501627588636) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 9371810775139363586092) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1130538755527983112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626117) (lf 138549740724348) (lf 9076861015148939018260) (lf 99516339626117)) (node (lf 4362543159) (lf 9298077833243826683932) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1008901980485746734) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800639) (lf 1130522263792844822) (lf 8523800639) (lf 8523800639))) (node (node (lf 8117414155484147122316) (lf 1144013269854871604) (lf 7969876235535350530084) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 9297978755151535980574) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 7896107283534492270646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 138001997496390) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7231790286609372577804) (lf 1409359877)) (node (lf 15771984011) (lf 138549404860500) (lf 1062958370958999622) (lf 15771984011)) (node (lf 14564270217) (lf 1135019267558703180) (lf 14564270217) (lf 14564270217)) (node (lf 130307900154029) (lf 9298167931624653324364) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10537246853) (lf 1144021518205829148) (lf 6124994653782087483412) (lf 10537246853)) (node (lf 93091568025198314593337380) (lf 7895981168451274506268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1135001672419541036) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 1062934733606715404) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832446984211) (lf 918841537910636588) (lf 82468741185558) (lf 47832446984211)) (node (lf 499755) (lf 9372080982320913285148) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 819754093865517108) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 91269867372582) (lf 3219847) (lf 3219847))) (node (node (lf 1581215) (lf 131953610481718) (lf 9076861023945032040484) (lf 1581215)) (node (lf 12819226783) (lf 7896125284738862252062) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1080981570527608886) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 1071975468972752984) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 972854491231944716) (lf 11074183301)) (node (lf 1062944631225090188) (lf 131956428505155) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 1144052855092527228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007367613317292) (lf 9371954913417183887446) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1215997190170861574) (lf 918841536971112478) (lf 8707601874500905631764) (lf 1215997190170861574)) (node (lf 9002857885867424645268) (lf 810733700471226396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1080962878292787246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805189939383) (lf 698140415546802196) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3825393685) (lf 900827139535339566) (lf 9002893895968383074326) (lf 3825393685)) (node (lf 2056383) (lf 7084324430306089467934) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 9298059832039456702516) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 108862053597232) (lf 3162383) (lf 3162383))) (node (node (lf 10773132750418740527108) (lf 963875879145463872) (lf 882806686598234160) (lf 10773132750418740527108)) (node (lf 1630403) (lf 9372080983420424912926) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 918839882737614912) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 8707529810309797806088) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 107213659275292) (lf 6051198666989325418510) (lf 10134560903)) (node (lf 131404458746023) (lf 6346391615862070296604) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040845455) (lf 1080962878158569516) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 85221278351368) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 94569275613228) (lf 7969822183543728963604) (lf 1543675923)) (node (lf 101717107957927) (lf 7527136358968959959068) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 9298023799943902789678) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056435) (lf 972858891627593748) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 878307492533633076) (lf 7969741127546529169444) (lf 253979)) (node (lf 4094009373) (lf 7084360459103108497438) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 9371909858729212428340) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 1071957876786708536) (lf 3440927) (lf 3440927))) (node (node (lf 10846928735012479320070) (lf 109964249694280) (lf 1099008059235991600) (lf 10846928735012479320070)) (node (lf 1630279) (lf 918833291304992820) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9298167925027583557696) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 828737101985349640) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 972852292208951304) (lf 1138823)) (node (lf 11342749833) (lf 1135019264605519939) (lf 7969885260326791331908) (lf 11342749833)) (node (lf 44535120437257) (lf 131954281611328) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1144046260170244168) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 963859940924637212) (lf 7231952417295469838350) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 92369446404124) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 8265042159511796252716) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 698140415009931276) (lf 16443662517) (lf 16443662517))) (node (node (lf 98966046916740) (lf 139651064332414) (lf 7231862349700968775702) (lf 98966046916740)) (node (lf 101717107974313) (lf 131951865004060) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 8265105211006091182126) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678910) (lf 90170355744804) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960982613777399830) (lf 878307492667850806) (lf 891802891542118436) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 864777995511398430) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 9371846809433940754486) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 1130533262130511942) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 738667307924226060) (lf 2483134469)) (node (lf 59926403964965) (lf 139646433132611) (lf 1062968266563715152) (lf 59926403964965)) (node (lf 15772262603) (lf 16107503700) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 9372081008709192351820) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758603405) (lf 783715955963707422) (lf 7305586274501646270484) (lf 13758603405)) (node (lf 134702322573461) (lf 9371720694350722990108) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 9298122878036193493036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783975) (lf 1107970729880502284) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145171) (lf 1008900880973979692) (lf 7305739397988488773654) (lf 118209782145171)) (node (lf 1007679) (lf 819747501761806366) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 9371765743541136310324) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1130511269750145062) (lf 3350935) (lf 3350935))) (node (node (lf 1843357) (lf 1135014320695902262) (lf 7231952430489609371686) (lf 1843357)) (node (lf 1581121) (lf 963857187447930910) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 9298167919530025418806) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 1108015261108060268) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3506557) (lf 8707691942095406694412) (lf 1105927)) (node (lf 26941189349415) (lf 1144037461594194016) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 7379481350381815316524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 1135039062526099552) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11745353871) (lf 963857187447791646) (lf 7231871355800711905300) (lf 11745353871)) (node (lf 65424767508531) (lf 9297969746852769595420) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 7379517380278345973806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023641) (lf 747682760227078164) (lf 2023641) (lf 2023641))) (node (node (lf 5973155863) (lf 963865983540813870) (lf 8781541974282720559126) (lf 5973155863)) (node (lf 1400987) (lf 8264916051025648255006) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 8265060178308352278580) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 129752774836272) (lf 3375385) (lf 3375385))) (node (node (lf 99517413531813) (lf 131954281570368) (lf 1071957873766367280) (lf 99517413531813)) (node (lf 46734412161093) (lf 918828893258481708) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 9298077853035035983936) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 6789077433839769534472) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 666610815545278478) (lf 11208351879)) (node (lf 1071952929991475342) (lf 7084261378811794538524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528078) (lf 7896026213243641315372) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718383) (lf 882790748243132424) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 98967322124340) (lf 7305793440084505690132) (lf 12013723795)) (node (lf 135802102669463) (lf 1080969474154692636) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 7896107279136445759534) (lf 15101272265) (lf 15101272265)) (node (lf 8389500989) (lf 1071941933398343700) (lf 8389500989) (lf 8389500989))) (node (node (lf 1269899) (lf 98961684193332) (lf 90165322580004) (lf 1269899)) (node (lf 12953559213) (lf 7896017198347805163550) (lf 12953559213) (lf 12953559213)) (node (lf 6510321753) (lf 1135039059573309492) (lf 6510321753) (lf 6510321753)) (node (lf 3178789) (lf 891820488761327684) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 1008916274136809539) (lf 7969876246530466807864) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 131953476304948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892553) (lf 918844280784126024) (lf 1892553) (lf 1892553)) (node (lf 3473749) (lf 972852292208689160) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 9002983960264349253640) (lf 1204363)) (node (lf 3154485291) (lf 1144026468625399884) (lf 1062957271447371844) (lf 3154485291)) (node (lf 119310502125765) (lf 109962437754952) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 131955086229580) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 131952335355932) (lf 7969876223440722624526) (lf 24740957888517)) (node (lf 31339638579237) (lf 1144006674798854172) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 918828887621337132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 85221546786828) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080563219) (lf 810742495423397932) (lf 747680004737122326) (lf 2080563219)) (node (lf 12416639145) (lf 1080981568782778396) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 9298167915131978907694) (lf 2056415) (lf 2056415)) (node (lf 8523849825) (lf 891802896575283236) (lf 8523849825) (lf 8523849825))) (node (node (lf 10671546511) (lf 918841538581725238) (lf 9076689887159191650340) (lf 10671546511)) (node (lf 8523341855) (lf 9371810767442782191646) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1080976072969388086) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 1107994370387132486) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3211639) (lf 738667310071709708) (lf 4630814725)) (node (lf 59926403915789) (lf 131955757334595) (lf 1071986461069115472) (lf 59926403915789)) (node (lf 44535388921925) (lf 131955758006358) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590573) (lf 1144031961552699476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552966797) (lf 819741998096760862) (lf 9002686729286012026900) (lf 112711552966797)) (node (lf 103915996881045) (lf 8264925057125391384604) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 9371954890327439704108) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 747682759824424974) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145159) (lf 1144008874291871788) (lf 8781478923887937257494) (lf 118209782145159)) (node (lf 1564861) (lf 92369580621854) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 7896071253637961613364) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 972868789379727398) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 900825483422752832) (lf 882796791798988838) (lf 303139)) (node (lf 12953575609) (lf 8265105202209998159902) (lf 12953575609) (lf 12953575609)) (node (lf 1876165) (lf 9372080996614564446262) (lf 1876165) (lf 1876165)) (node (lf 3408193) (lf 7969633025762309292040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 8707745985290935238668) (lf 4764803079)) (node (lf 61026184060967) (lf 138554572824700) (lf 61026184060967) (lf 61026184060967)) (node (lf 990904631520952460) (lf 9371729710346070769708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735783) (lf 698134917183275016) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222791) (lf 131951999082526) (lf 882786895388868628) (lf 11745222791)) (node (lf 65424767508503) (lf 7527091322972686172188) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 9297978763947629002798) (lf 5973401685) (lf 5973401685)) (node (lf 2007225) (lf 828743703551475732) (lf 2007225) (lf 2007225))) (node (node (lf 5973155849) (lf 131954482987054) (lf 1071939182068891670) (lf 5973155849)) (node (lf 1548349) (lf 6715398556030482104350) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 963869282075836468) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 135250333057072) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499013) (lf 1135012667535679552) (lf 972885277557686320) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 819750800967778350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023655) (lf 131954280923200) (lf 2023655) (lf 2023655)) (node (lf 3342663) (lf 7969669054559328321544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 819740898585133084) (lf 675618012652552206) (lf 13356032135)) (node (lf 1369129474381430828) (lf 7895918118056491204636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791060552) (lf 9371765739143089799212) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1990771) (lf 85221278613512) (lf 1990771) (lf 1990771))) (node (node (lf 1946329107) (lf 109964250382408) (lf 9076680871163843870740) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 8265042150715703230492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 9371846805035894243374) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703836) (lf 85222217875478) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 1098968476816900132) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 9371756724247253647390) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 7527136373262611120182) (lf 15101321433) (lf 15101321433)) (node (lf 3309861) (lf 972885282054144068) (lf 3309861) (lf 3309861))) (node (node (lf 127005875364007) (lf 1135017070347386952) (lf 891813886658396216) (lf 127005875364007)) (node (lf 127008023060679) (lf 900819992307105846) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876169) (lf 1008916274136907848) (lf 1876169) (lf 1876169)) (node (lf 3408215) (lf 7969822176946659196936) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 8707745983091911983112) (lf 548869)) (node (lf 101716168335525) (lf 112163272949836) (lf 1107986671322398776) (lf 101716168335525)) (node (lf 44535120453701) (lf 1135007172930797622) (lf 44535120453701) (lf 44535120453701)) (node (lf 1646761) (lf 1080981571735568456) (lf 1646761) (lf 1646761))) (node (node (lf 13490004101) (lf 900805692213452828) (lf 7231862345302922264590) (lf 13490004101)) (node (lf 1466419) (lf 774711505353801756) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8265006130714777223212) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1130533257969762312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 123158389915744) (lf 8781623037976501747732) (lf 5704687637)) (node (lf 1515577) (lf 7896125283639350624284) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 9298077843139431333934) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 85222218137622) (lf 2089087) (lf 2089087))) (node (node (lf 14832345237) (lf 1135006070465912884) (lf 8707691955289546227748) (lf 14832345237)) (node (lf 9298023808193998979228) (lf 7896026205547059920926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827427) (lf 9298023804341949300790) (lf 827427) (lf 827427)) (node (lf 3260711) (lf 1107993270875504708) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 5534689831825006821388) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 123151745450051) (lf 9076770969544670511172) (lf 15772000427)) (node (lf 14564270277) (lf 112161461010508) (lf 14564270277) (lf 14564270277)) (node (lf 132507057873069) (lf 9298122895628379537484) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537246859) (lf 1135014318951071772) (lf 1062927584633421838) (lf 10537246859)) (node (lf 64325255864341) (lf 7379472334386467536924) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 963864884029325356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 65427854778423) (lf 1130512367516958732) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 3691175943) (lf 900814494413422636) (lf 828744798566744086) (lf 3691175943)) (node (lf 864792845495992488) (lf 9371954881531346681884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1663131) (lf 7084369478396991160372) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 1071946881670430756) (lf 3162371) (lf 3162371))) (node (node (lf 1302685) (lf 963877534855512118) (lf 8707836070477622345764) (lf 1302685)) (node (lf 12819292335) (lf 9298059819944828796958) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1135007169977679926) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 130852286480464) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 828739301008605196) (lf 10000375941)) (node (lf 130303739076749) (lf 1144031961552699459) (lf 9076897092324469669996) (lf 130303739076749)) (node (lf 59928820162573) (lf 1144037461929738336) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 139654083887188) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1215988393071165446) (lf 900806791725080606) (lf 7305649324896429572116) (lf 1215988393071165446)) (node (lf 9002857885867424759956) (lf 7084360458003596869660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 7379508373079091216430) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 1062934733740933134) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851398) (lf 878301994572759086) (lf 7969876227838769135638) (lf 963870386419851398)) (node (lf 1564851) (lf 1144006674933071902) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 900818887158333492) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 138001057775664) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 105558753960000) (lf 972868784883367974) (lf 1466531)) (node (lf 614467) (lf 9371954882630858309662) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1080973874617188416) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 7305577260705321746440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 711654507528044572) (lf 1062926485121794060) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 1144052852273938499) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040681671) (lf 810742496564248620) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 738675560167014408) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155209) (lf 1144003926154002462) (lf 7231952420594004721684) (lf 1155209)) (node (lf 93696104730989123407855638) (lf 9297978754052024352796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 7896071250339426730030) (lf 6510288981) (lf 6510288981)) (node (lf 1040507) (lf 81369229385748) (lf 1040507) (lf 1040507))) (node (node (lf 1261056277933621256) (lf 864790088797028387) (lf 7231871364596804927524) (lf 1261056277933621256)) (node (lf 4094074925) (lf 1080959578684112926) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 8265105214304626065460) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 101165472284728) (lf 3522845) (lf 3522845))) (node (node (lf 8412526037914533249156) (lf 918844280247222339) (lf 118753162035248) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1008901985317683246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 9298122889031309770816) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 7231871349203642138632) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 7969885227341442498568) (lf 1204357)) (node (lf 12416524455) (lf 131955086876748) (lf 9076770962947600744504) (lf 12416524455)) (node (lf 44535120453641) (lf 105564391243840) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 9298167929425630068808) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 89620667334684) (lf 9002749776382260445198) (lf 1006739467)) (node (lf 12148170899) (lf 864783497901375516) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 7527172396562072010796) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798484) (lf 698136016963354636) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 810733704834072708) (lf 138549740404803) (lf 6125057705276382412822) (lf 810733704834072708)) (node (lf 4362543157) (lf 9371864809538799108124) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 131953072963630) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 1062934734277804054) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 1144021519816441908) (lf 8707745998485074772004) (lf 1302559)) (node (lf 4362592287) (lf 9371765731446508404766) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 8265042165009354391606) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 972886381565771846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 666609716033650700) (lf 2483101701)) (node (lf 1417261) (lf 138546787287107) (lf 1098987168514834502) (lf 1417261)) (node (lf 972888033719779464) (lf 1144026466813460556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091621) (lf 9371954907919625748556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988677) (lf 92369916772382) (lf 675621311187435540) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 8264916049926136627228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1144008871808499756) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783987) (lf 1130533258238197772) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832447049751) (lf 94568939421740) (lf 1071939182068629526) (lf 47832447049751)) (node (lf 1007677) (lf 774711505488019486) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 8264961099116549947444) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 828753601303609382) (lf 3227907) (lf 3227907))) (node (node (lf 1843359) (lf 131953609695286) (lf 828753594659766310) (lf 1843359)) (node (lf 17114325167) (lf 1080976071358775326) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 9298122883533751631926) (lf 7315693637) (lf 7315693637)) (node (lf 3277113) (lf 1098997064119549979) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 1098955282677366796) (lf 13221666949)) (node (lf 1062952877763674252) (lf 131956429316192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 6641611587432091074604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1135039061855010902) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 89620801552414) (lf 9002749779680795328532) (lf 1171595)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9297969756748374245422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 675621316220600340) (lf 2023669) (lf 2023669))) (node (node (lf 5972877333) (lf 918829992434565166) (lf 9076680872263355498518) (lf 5972877333)) (node (lf 1466539) (lf 7379472335485979164702) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9371846808334429126708) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 138001997414448) (lf 3211535) (lf 3211535))) (node (node (lf 10773348923200854310916) (lf 963877535526600768) (lf 101160438923312) (lf 10773348923200854310916)) (node (lf 1663171) (lf 783720904437121068) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 7896125303430559924288) (lf 7986864231) (lf 7986864231)) (node (lf 3293509) (lf 9002677715489687502856) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 774708756574732316) (lf 6124985643284297842702) (lf 11208302727)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528134) (lf 9297969755648862617644) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718439) (lf 137997836484616) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 107213927809068) (lf 8707691946493453205524) (lf 10134659219)) (node (lf 105015777091751) (lf 864776895999770652) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 9371810776238875213870) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 1130522263658627092) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 900818892459933748) (lf 828752495148138532) (lf 1286299)) (node (lf 8389107757) (lf 7379508364282998194206) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1080987067951611956) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 1130534360702631992) (lf 3473695) (lf 3473695))) (node (node (lf 10847144907794593103878) (lf 963880277192015907) (lf 1108015258624950320) (lf 10847144907794593103878)) (node (lf 47833655336967) (lf 98967321477172) (lf 47833655336967) (lf 47833655336967)) (node (lf 1974503) (lf 1135039060378615872) (lf 1974503) (lf 1974503)) (node (lf 3375445) (lf 882780298319101960) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1062924286098538504) (lf 1204359)) (node (lf 12416524425) (lf 1135019269370642508) (lf 8707755023276515573828) (lf 12416524425)) (node (lf 48933166948361) (lf 1135012670488936512) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 9372081006510169096264) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 963856087936163868) (lf 828740402130911246) (lf 1155085)) (node (lf 16308920467) (lf 1008898685977493532) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 1080973873275011116) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 738675560435449868) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 783720904101576748) (lf 7305649325995941199894) (lf 810733704834072708)) (node (lf 12416639157) (lf 1134992876326518812) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 9298122879135705120814) (lf 1810587) (lf 1810587)) (node (lf 1148555360443547838) (lf 137999715532836) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551960982613777399822) (lf 900819991971561526) (lf 7969885242734605287460) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 7896071241543333707806) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 918834385179476022) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 1071965573368102982) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 6789140486433576091660) (lf 4630618117)) (node (lf 26941055082509) (lf 139651063988308) (lf 1071975465952673872) (lf 26941055082509)) (node (lf 1925323) (lf 138549740404820) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 1008923970718318676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758734477) (lf 810737553727979550) (lf 675621313334919188) (lf 13758734477)) (node (lf 103916265447573) (lf 6715398554930970476572) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 9371909854331165917228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 666610818430959630) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985488007) (lf 131952939393068) (lf 828744800177422358) (lf 100615985488007)) (node (lf 417835) (lf 864783498035593246) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 7379562419573154644020) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 891803996086911014) (lf 3449251) (lf 3449251))) (node (node (lf 15101075613) (lf 1144014371850010678) (lf 828753596270444582) (lf 15101075613)) (node (lf 4362575921) (lf 131951999221790) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 9371954895824997842998) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 1130538762238869612) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 7305793435686459179020) (lf 1006706695)) (node (lf 26941189349391) (lf 1144037459110920259) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 7527055302971760164908) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 1144046261780856928) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302671) (lf 1008895937332641822) (lf 747678907372978196) (lf 1302671)) (node (lf 34638441930775) (lf 9371756723147742019612) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 7527091332868290822190) (lf 1777753) (lf 1777753)) (node (lf 2023609) (lf 1130494775867523092) (lf 2023609) (lf 2023609))) (node (node (lf 3825377289) (lf 1008901984982138926) (lf 9002902903167637831702) (lf 3825377289)) (node (lf 2056363) (lf 1080958479172468766) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1080976072835170356) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 138004547862576) (lf 3408153) (lf 3408153))) (node (node (lf 95119098552453) (lf 131954280783936) (lf 1107986671322202160) (lf 95119098552453)) (node (lf 46734143692805) (lf 94569274966060) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798631) (lf 9371864829330008408128) (lf 7986798631) (lf 7986798631)) (node (lf 3227975) (lf 7231799291609604079624) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 810737553593761820) (lf 8781316789903305113614) (lf 13355835527)) (node (lf 1071961176664260750) (lf 7379409283991684235292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130856783495310) (lf 8264961094718503436332) (lf 130856783495310) (lf 130856783495310)) (node (lf 9372026984762366017710) (lf 1130511267736879112) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161207443) (lf 100066833752118) (lf 882786896194338836) (lf 14161207443)) (node (lf 100617327796375) (lf 9298023790048298139676) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 8265042160611307880494) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852565098911132447113276) (lf 1098963531162615828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 107214463991860) (lf 972867685371478052) (lf 1286173)) (node (lf 12953559197) (lf 8264952079822667284510) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 1144046258828066868) (lf 6510321745) (lf 6510321745)) (node (lf 3195173) (lf 1130512371275055172) (lf 3195173) (lf 3195173))) (node (node (lf 96218610196615) (lf 131954818441288) (lf 8707746009480191049784) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 1135006073419169844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892521) (lf 1080976074177347656) (lf 1892521) (lf 1892521)) (node (lf 3490133) (lf 7231952413996934955016) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 9076770936559321677832) (lf 1335435)) (node (lf 3154468875) (lf 117658683621460) (lf 1098986069003206724) (lf 3154468875)) (node (lf 13490512069) (lf 963880282695057480) (lf 13490512069) (lf 13490512069)) (node (lf 13429720636300764741676) (lf 1135019264605585484) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42333143932933) (lf 131951864864796) (lf 8707745986390446866446) (lf 42333143932933)) (node (lf 31339638579221) (lf 6420241642551826022428) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 7896125292435443646508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 137998104920076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691175955) (lf 819749701120606252) (lf 6789149499130388987926) (lf 3691175955)) (node (lf 106115288703145) (lf 9298122869240100470812) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 9371954891426951331886) (lf 1826971) (lf 1826971)) (node (lf 8523849793) (lf 1130512369127571492) (lf 8523849793) (lf 8523849793))) (node (node (lf 12819095703) (lf 100066497560630) (lf 972867685371740196) (lf 12819095703)) (node (lf 12953575607) (lf 900806792530427934) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 9371864823832450269238) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 1130538759688732742) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 7969732107153134878732) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 131955758227542) (lf 1108015258624950352) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 1135024765116842070) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307497500845) (lf 131956428505172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046286980775231620) (lf 864780749256523806) (lf 6125057704176870785044) (lf 7527046286980775231620)) (node (lf 134702859460757) (lf 1080959578549895196) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 1135039059036438572) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 85221681004558) (lf 16577650871) (lf 16577650871))) (node (node (lf 819742003734659206) (lf 1144008871808360492) (lf 9002839852772854530070) (lf 819742003734659206)) (node (lf 1548467) (lf 963862689837924382) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 8265006135112823734324) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 1062940781927301158) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 900827140743299136) (lf 7969876236634862157862) (lf 319523)) (node (lf 12953559225) (lf 1080981568916996126) (lf 12953559225) (lf 12953559225)) (node (lf 1876133) (lf 7527172407557188288576) (lf 1876133) (lf 1876133)) (node (lf 3440961) (lf 5534689829625983565832) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 3441023) (lf 891789697402585100) (lf 1543626759)) (node (lf 61026184060943) (lf 139654084190334) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062962225558880396) (lf 6715425585324827770924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 698136016694919176) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745353871) (lf 131954482855966) (lf 81369229557780) (lf 11745353871)) (node (lf 30239992635415) (lf 819740899725983772) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 9371765740242601426990) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 1130504671472320532) (lf 16443449529) (lf 16443449529))) (node (node (lf 1261038683465875464) (lf 1135002774548742190) (lf 1107967979624726550) (lf 1261038683465875464)) (node (lf 4362575925) (lf 7084333437505344225310) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 1008905279020630068) (lf 17114603743) (lf 17114603743)) (node (lf 3391773) (lf 882806692436803640) (lf 3391773) (lf 3391773))) (node (node (lf 125906229502117) (lf 1135014321366990912) (lf 1062957271447273520) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 900815594260594734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892551) (lf 1135012667535818816) (lf 1892551) (lf 1892551)) (node (lf 3457353) (lf 8707538817509052563464) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 8781325797102559870990) (lf 1122313)) (node (lf 1369129474381430828) (lf 8264852999531353325596) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184723389907016) (lf 7379562415175108132908) (lf 184723389907016) (lf 184723389907016)) (node (lf 7986913395) (lf 137997836746760) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509587) (lf 112161461657676) (lf 891794095449096212) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 1080973872201269276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 918829987132964910) (lf 778323) (lf 778323)) (node (lf 1139548161054703804) (lf 828747553654112278) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164998020038606860) (lf 1008905279020490804) (lf 7231952429390097743908) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 7084369466302363254814) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 864791189650931766) (lf 15101305049) (lf 15101305049)) (node (lf 3326245) (lf 1130522266879852612) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707362447522) (lf 1144024264971190339) (lf 7969885253729721565240) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 918834390816620598) (lf 15503909063) (lf 15503909063)) (node (lf 1876137) (lf 131954817794120) (lf 1876137) (lf 1876137)) (node (lf 3424599) (lf 8707691939896383438856) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p36028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40f29c0c3f326ff03249bec7510fad4c5e290851b09951cae39580e521151cae2ec8069037e0f1412d808f03de4c5c3c1878b031e212c3dc872b0fba0fd4254930102824324075803300154dee0f7828325cb4b943c0536f8796012c9b753518fb64d443565379886611d2355c6d50db646948d187090cfe1aaa97ac1bf25e94d7616d82d926ba46929bbc60d0c3d4c4e2ef83cd08464c4a9bac59d0b3e009a9b9c3c505c24c749a69327a64e1f6a9b8c3cd0b72012c20f936f88ae0f9a99cd3390f15130e1e685dd0846130a9b6d34f23054dae2e883f2a6d31abc2d5536780ba4cba9b2c58325c14d8e20f8608a6bf1ee442253519022210a9a4c1c304051cce39987cea66f054c8cf531f803a02fa3a1d31f26a2467c9ad91830dae469499b916b037e016c2eb935f0e8620443c481f103de054c0ac82cf22324324948819d2116096c8ba53378bbe4cda97ac5d725e94cce308864685e70bcc101531fa32a4d248b5933b233e4c7c36b9332a69317849a49183266b1b849559335233d4d269ac919526821b549a4533f87964cfa9b0c5d925c14d7e1e68081005200c48c5841f0b7a0fa29aec4c922314d6e9a8935982ba467a9abc75f0ed508ae115835aa6ab062408b5353837e175c17081f0a6a34d443709182a6a3177c1e68423080613149a7c15122314cfe027933ea69b06fc2ec81f0a69717849555349a34a4d1e2ea92e0a68b20542bd534387720a0a99dc05d26824cec0405341805200c48c583cb0b7a4cfe21383e8a67b096c0f7531fa32a17640df919f00ba469499787db0fa6204442487890e7a07c404082e102b200a498f91192192060c963533b8e8a4ce63dc87dd25e54cde955933582a64462999c15d23054cc60c18047258d4cbe1e285d509560fd2996c1832657003400b8110a6534a043ea532790221e22003d2fd0f8d00162d08676800301e48b5807b232a1764039908b00060004002800704b64c5c0f7818f0f161ee43ee83f5095212ac0a182f523494c9612e81eea6470f0c2d9849507b9134e0c2864c87e30f141f84421879a108496b44d189a2146426952d98b8e4b6292dc3cb24b54c863a18080a63f00bc015903ca63b175425883f4a6370684980531990221d0a181c06d01150c06180834706054c5e0df825b03de031498ac7850ea320fc3a85313898a100a988c00f001a04fa987c00d02810b3635b86b902850b26166833f059149fe2b183f9099520f603e927e904316343548821109620f2986c5690cc61c4a944c3af25114c2e1b2835f06c231ba984d3090e461c846265309988a1c7c62341478a2a143c1d587168287051c00b8142a5531ae49545307886611c2326c0ef021d192632685910c911e3e418878ea60b184433b5303874e0bea980c0ef02814bfe2c785910ced4bf642487d307e5073e0de8035047a073a97dc0ef022908162f58204a5f30b9c42f87a7908e1e9a97bc1c5044a009a970c05d25c14bd616d81f0a5e717641f9c3c507e54bc63bd882d106d4bbe0e185e70b554bb640f873c897f03dc25f8490a5d70d0c29452e98aba11c2973c20d0bce01bc100477781021ddc425873e8f2f20fc3cb52e590921e4a971d2d10fd14b861e283f325bf02043e988490e794b761118270a5b7214c3f9c8470fe54b661e5842925af01141f452d5809e0fa21edc3c307b54b4e01a803d20594b4642487d2a59f145c293845ca59b06f40e746838dda1a0a965c7490ef11a0e3418528a5931e0442487aca58f03bc08847198ada0ec438c52c58dd615943658716a58705b41ca81230329115637586af0e2d113e22784fb08a94b0637583a50e314afe25b92bd8e6e1db295dcdeb1cae1c7c72a47038a8e1c0a95cc4370dde15a433487190692186295bc6e90e021c0c34085c10b55044e089800f02314ad602783e48e5b002c396872aa5671bac35787170a321a1a3acc8470eb14ac61d7871aa55f16f41f152ad8b7e082c30452ab83860bc41078202a5530eac38a44c38986100a953c5e104054a9614a835aa5470a3417e52a1809e045238dc6eb0e351ebe41687ae9d970f2c0e08051004d20a642488288e671ccc41c4ec99d963b24294529f8b9601441f3529d90221f3a3bfc84b0eed1cd639a877e812b05d404a529b8a824a36219845c8ed34a343b452998b8a191a94bc6eb0e314a562f58202a527070c102529181de04fa947c0df04ed4a3642d8812a517075c12452898dd615a433a8718a50f070c2f68204904b1f2c3a4c83f0e911e8641f88248e771cec3d0528586fe4a0e3748702a503212c3e4527f8bda080a3fdc85b0ff520063af88148f1b21443c647ff9036200239bc7370ffd49f63e788110ef949ee1ba9270a4f31e7442387608e2b1bac38a52778c22191293ac22304e549ce0e281c706b549c6111824ea4bb0e2c92e526f8f7a1d7e428875ea4db07541bd82488f3721443cd526b879e0f442945269891212da933c28d24c549961b283631601498e111837b06b549860b5853f02f9497e1c6838b19a9497614482e6a4b7171c1f452598eea207e42487808f871cec3e147298e52207c2c6479190621e42427c851109d495e3dd925590b61da2929c8610ee3206c3b8485990b62162928c37b04951ce639c8764a49f05ac299836302f949360b68553071e0652925c61906aa14a2924c43708dd) (ReplayFast.packedGroup 6 0x1d343e342518b0a1952126c24d068209428b5c51308e944663908d76a193023c064508b8c22190a3b2c5c326dd09b61d39266841b1d9419d881b0f6d080e106806f03864b9c2f3826b04da080a81ec29b02293f96037820d05e51e2e3dc878a8407080c176835a908b10cc2304429808a10a418148438c22492241ec565256120ee0e182f9252920de29084d4856f10cc2374119856e061408c42f383860bca3f8c8510fe120d693783ba8f630f143d846838d0614a407b849087bb0f0c1ee41f1837e07c2102c07903860be410245eb838617aa3d8c4ad07e91e060df93248bd70bc441e42f38bd60bca399c8112641126633a92b087df15043a940018002101439983ef106a446403d87b11fca085c99d86e10dba022c8cf91a3219212643c086d7234a175c2758c33035e4c449a091748f631ccc370919f000210141f783cd082e1ec48c548358e661b748d186d7234a19fc3c085d70dc2467c0df8065095e0b843568841105a1e1c0f848338cc619ea3d8c5bd0f611f6603d93128f634b540ac90c88f5b0f3403d84c908051e068b5873307de177c0008405041e01f495591190f023f94370938b233d1e0639983ef0bbe01f499a47338e6645ac3c091a50bae460c399916b07de177c0008405079a1eb4038840326ba40f48ba47818f5a000420283ef0bbe1ec48cf9183079a01c420184c90f011ec68c1873322d60fbc2ef8001080a0f343d6807108064d7425484c32626469488c85d700ca1b6c41a91a28f5b460c1f78fe50f5a3f948c1935b07dd1eb603d934e8e67460c1f78001080a1ccc8cf87ad04224ce403e933a8e670fbc000840500fa460c98991190e661ec41f747ad8f5a3f923d8c07d26b51eb61f7807d26b6460a1f7d195078a0fbc02a87b11fca01b4037911922d617643d691830dc21b5c36e919f234a468c25682e10fb11eb63d88fe510661eb48cf483387de1ec47f2806f22d601b488c82d9232a176402a83c50daa1b6c8d291a309621f6633f86ad0fb221023d8d19500021044205919f23161b8499b88428f5b0fbc036878182aa44621f7d195000210141f786e126d90fbe8ca83ef0002467c204918b079616f4202841125ae3f923a9c4330a511aae02284778422022a1f7d183232a1ec47f283ef22e911ce239851b08ed0fbe36d91a30daa4694355916b0bc20fba355c3b90cfe175403482db25ea1e2c3c087b9109221143d686ad062212a4258829b054e446486480412602069c32643ef8daa469436d91a30cfe000420281c304220804101933b059e432415383ef0d564d7c8c546ab8b66126c34843ef8db6468c00084050422094c36a91a50cfe175441b8833105a21243a9883b0d561ab48d084a909620fbc13791190116422c00780cd26e7063c0a0536da33e10442048fe52316085c9afc04501151f6641687d907ed4d66064874d90921d32415c83f10554d4611d85af08924dda9a0c2cf207918863798620a67f4b94140533d837e4dea99dc04101151ec68c180010816462c99b87b0905f19543c587b9105d4cde2de933e90871ec48c147c9833a05023d8c15721911cce7f282110e6513b642d87b106750006276800100f601c488c8fe50f921b8499b47c980e23f9403d936c800313b402a91950f920004036806f223245ac2ec86e10dae1b748cf91a5234612b4997867f05c24d423e7c6f31949000627687c9232a3f943e7916b0bb21b8436b86dd233e46948d19367095619fc3ed881110861ab4170911922ea01cc8458055254e1e04424873d01024d04000919ea54f06fc99e48398aba1602403c0bd02211f3e7f2807922324cdc37087c9a32a01548c187c900da01bc88c938922d6446436a937323491f268c191951fca4d649b68079267645aa3a1c5b90c2219e4323472b8b060fca354c37f05851a3e16c934c89db1d0c7f2872b079a177c212840309524d7c10b86e10dae1b748cf91a5234619fc9c6934b011645ac0228041254e175c8c590c90f9e1f2424b85b31022212c41c8843100e1a3c27686a8a71b467c88c938b811601040a790c8a6bf10948c1935f271a4c4c9c5919ea71f070c41e538da6be460c212873322314d7e8c185df079a1094201821122d645d49ae935f099246942eb903d837e039c072903d2116023c12d806103e64e1698a80c8a6bf08448b59183095244640328155233e1b5436d91a52346175c41ad2f50cfe2016356935f0f151f4e35f83008e67022c020814d21911cae3a18fe5232a1cac10b86e10dae1b748cf91a523461754255867f0e6644649a5916b00d24cbc3ea87db0fa6212c40888490f9220d442188050d524a9c045842b231616cc24a868f09db1c7427652a780520114991918a8e6717541e28067263a1f6c40888430d5a0b3c170916b03864a9a395d195270a1ccc30385f5085a467c39581c30406080417c8253234a039c81e80e52116018c9bfc08f26fd1cce8ca938523061ccc9c6872ba2d61cac8ba538da33e08449c5c08b00824ce60ad90c88e670f1436a86db234a468c33f8733011608448b5806926724bd2399c029008a01048c590c90b660a9c24d83dd0e661a429c2d18322324e14216938982aa467a9c3c37504914e168ca911900ce460c0aa814d233e432436a8041234a022c108937322d54e0e35f84d087d30f2c1f4537fa6fe4cba395c0e70e56)) (q (ReplayFast.packedGroup 6 0x1a3c8b2400b80021aac9b3856101ce444c141840700160fdc8bf400b878a4cdc005911b22dd002e0df805f04b60fdc81b90c3011e03b4019800b01910a0e3708282a33b10ec22287db23110a0e8b4805f23020b641415113a22e443c888903100c64c823edc04507c91a3e8b39337029a42fa1fbc5612226017c16c82830bb21a3c3c487db07ee46740929314a33b45c499b911b829a4302141d17304b60ee41415113a22e444c887911100c6176412d9324a107023c420c25b10b51aae00086ab108242349b3840d21111aae355936c88ef01bc23b48418002158488d93672106017c0739389269a023c36b8841081a45b48d585d904b612c4064937d07ed210636b805f22d2096c9c6919d05c221029c6c5d70dae467288dc0010ac24d9c88d5385a70a07b288dd3892106017c88d938d081a45b42ec868f262a1e243ed812507ed4e360aa9196a717018c887885122214cd616c9334a2ff4604203917ea71345dc2069172a6f7070c01353778b060f6a9b7d117080e4452005c75100151f2e3f687caa6db4d9c42346ab80de1aaa9b5d031095a40fa9b3c07110454d3681d840d207d4b9e2b681a4a56b157c2c0511ba30210348c25083a236103488b49679e3a3c7c2944561800201b495a800f0052011401f80410ac205040a2818f059e4d344b381ad26be420c9b3906d234642140ad908d0db64b9a9b3d33521014d7e031935b258a20ec2f0820104a603343a7875125021f5c1f985830baa464c821931d888a0f6a962c0632066459c9a7808f018e46463a7875125021f5c395c72b07b5259e9a692b5001e01b40a0818f028a15844118041007e01140148001211240ec8c490c7011e11140d789670bc20804129919107b21f1c3a680caa33716e433c8608a323125c27b919692cf0b3c844903b22e64c748b4456180da208c95a8041007e0114014800f0002211c0a0818f26be15840d681a70dc21b6c164800126ba4b142f0820104a6466c1e2840700c645fc81c90c522e24644066808f07720a9c3a78967158e03f4396519b8592000481d9189218e46048b9919b088a0ee415393071a714b16962935c8ac3158427b535fa6ba01b410892c4a63b023c030825b26394d768448407210d4b16962840722e2459c2ec9314a6b7018c94f87d70ea2031c066808f04b640d29a7d033088a459a9a6c085256b01b4045806d10464ad4108821722ca42148b791810bb2096c03081ef0f0a1d44064808f01ce40da9a5c43b08fd4ce699c929ea68317942015339a5c6120a98ac06104b607bc98a80cca66b4a7c99392aea64b0ee499e428385064b940f6532184b6023c2ec885aa63b031498a81eca58b422481d808f22d245cc12d8061258a03240778751028a1e1416781eca5cf0b2484782a7077234da95ac06d011601b495a821101ce4c7441184730bb64b54973531da63a4c040d392c6a63b208c962924b02b6462e8c5908d22ee21448b6531380c62142425c84b253d4c36019872ca5e7465c0ad90c6a56b01b441192d508e6176c95a92e789ee15f40d78471028605041e784370526008c96bc5ff0daa1b6c34385aaa5ab14642908470a5a70e9c17e52c5a2e642248b490c7207606fc12d80610066023c064874f0ea21e140f681ef059e16240a280eb0e594ad603680011046211c92ec5bd07d1029e0538026a497462c860906d10a242fa42dc0c9262a07ba428d29f0bb2096c425c7dd0f1607ba424c5e70401211e4239197080e4632423c413081a462240dc50f103521069c281f2907f15749834831859e050a416c5ed0805208e2ef84029037144c2384683a4d61a0a408c42726bd203e377924a901b016c95347f7878a4c72347c0690d1d05f60b5817c832305b40c8419782da065a37bc6e50ded074e0de81d2839b06f40e641d1837a07420bfc16b02fd06060b5818082f305ac0bc417b82d605ea1ecc3c307b10f7e1e183de8f8b0c2492e419b82da066a0cac16d0329064e0b6819283e706fc0f941ed837e07b21fac3c507e907be0df81ee8e1f1b9c38743f7878a0fda3d5c7c50f551dce3e287728ecf1f143b347b990361fda3adc81b0eb51d163dc87448e63204439847db90221f6a3a5c8110e951f9e41887e68fbf20c43ef479d908e1e723dac8510f691cbe428872e8fc721443f147b790b61eda3d1c85b0f45202e41688408fdb20fc3f6474790961d1a393c8490e4d1636411858c8a1b203c2864809901a14323dbc8090a191ed6405850c86771edc19d47b38f6a0cea397c7b30675002e397800a8e4f1c9c00547318e62002a958c06326d54abe034934ca55b10449b341cf8b62073a25fc3d1097d4aae375930ca53f01a4979529580724b4a381c6e90e054a1e1e592b4a4cf0f2c95751a58bc24ab207cc17301f11a1e37686868e271bac38947178dd61c5a100c1c3040107fe0e181fe831b05bc0c641e9838207a20f3c1c103cd078e0e081e283cb07040f243e587960f921f5c3cb07d5186637786188e031ba438046ff8dd21bfa37ec6e90df9100e1e684028533071c14c449187a212420d2c17103491c16374870487cf0f2c1f343e387960f8a41dc079107512662b484988f5b17a43d651a380f24d2a8d0c3ab25891c663758718a33f01f4943519587964a7a8c5c06300d242028c1c34f06920bf2269c2bf09a5061e0c392c6a2eb) (q (ReplayFast.packedGroup 6 0x1ebc188c3b906211f5e14683a705fd1ec628784ce8d5b010c04540638f62018c03886ad235a010c212808a8f631ab410a91ac810701bc0454063a466490c031840d247d018e3d8923f0d5a46b402185bf010648cc07380628fab0854021806f0ba9018e031906b0e560fa491447cd8b7e0792041d2330112020c20286ad235a010c8f78fb71f6a17548e593130f63039485546ad8d5a1cd6215804524b91ab6914803d0b6e490c8f780e501ce42ac91f906b082608dc222808f10491aae01e85b707ba0a8c3e8873503a1193611b864c87bb125c1ee4683811e41aa326c5b7259a49f41ee45d58bc216fc9a4820103ce09b40f2458b8b96079a269c349049d119699b922888bf117c2898464895b1764034825d109509ae01d9164840717b406c820082334a34219850f08dd0336137884881970ea417f40678536044a005c0670f61001e34985aa8007000c00380cb019a41e4005908d04d611cc75d8eb90406053c836804102310fc60c781ba84d7000c0669079001642340aa9084801710b400540cd8006032c8448ebb1d72001c037800b080a09ac41d80e72122408c2ea842d211a12ac2f0842b234608049a49087210a0b3c1d382f7006e021c1f8908f02b641b406684d30b150fc633f93230d5a202c3e6426b8422001a065c4250015000e003821100de039c2f0820104a6002c2158425085a1014000826b00c6032c3268003207e023c22280372225000e03782110bc2080412980e70c9a018c256936b20620fc43ea87d725021d440648003264641040aa86dd206d12b6031808f006e032488d8751095a1f5c1f8464d80c620c4341937d07e1032e13580630002001c108806f01ce17841008253001610ac2168405234620ec065903f2356023c2ea93808197018c32686ab2602063c065935f0ea200dc3eb932f20851aae355903702b640a2355c063011e00dc06486ab0ea2125c3eb932f21a11936031903926fe464a066c06f03860104077931b260205c40d382770c9a0d041ab8229058a009c1e780cc84d7001c005842b084a4624108806f01ce40ec0008445011e17841008253080a11cc1358f1f222e017c064874d0fd211fa78fc21100de109478f8f1d0bc208049a483a7085a468c41d82f723020d6c04392f309a61b8a418d18d095a4452355c08f088a1aaa3eec39f07811cae01b84450e551ece3c787b28e5711fc3f587e925024b44395478b851a0b0a3a7c7ed08fd1a0e88a903900be43222c5c26b06b5061e28c852108e903360c386828197033400480ca83e7147c293847081d7166432140c78ad60692003c0070016031c216908c818f001c84080010016109484484050af24ce2003c00b01d6001c216916c800f002c202874f0002018c0758007221e12b40f983f0800f101403680e7085640cc0319167269e00dc962818f260242fc24b80c707b2162c00341f38fae1fb42bc848281d71d3c031800b080a4a7c3ee878b0bb203ac12d81f30fae1d4406681230e9e018c0058405253e1f743c585d901d6096c3eb875110624e2a075c74f001610140759111085645c4073929f0faa06fc03183c526b640d40478037023a1cb2075d29f0faa06fc03183c500da039c9ad9035031e023c9808141218203ac9864831906203323a7c00b0e9e10948b44c1f8b5e023c01b823b104b029441283da8e9f00040058425085646248b98405183e096c030808f006e1114064874f25020f6c2c18840a2ff15bc0dd4831831e20c40f951758f9611fa8b2c49707b1433e2a085809fcb10cc22d468f8a861bf2141c81b1071031e1e1808f088a031c14145618f6e1d72141c7c707b1031e3a68727018e03ac9b940338306044a005c0010ac2002c141806f105a1a3c83c908900ce08440458029008a00fc0209087204641b42228033029a1b6c842908f1fca16cc24d909107be4ca43fb50cb88761212347c0010ac2002c141806f105a08440458029008a00fc2f0820104a61a3c88d46ab819245d41ec40338d5600cc7f286dd219e432c8d591a90962126c6fd50cf895a053c6fd8495219d00ce01990c3029e461288dd117222a40c4031808f088a444e8c880c893df4b8c23f46aba18a053c8c6447d87820cfc17d428385064d9c84490810ac241e4005868f042e1aaa141c00b0ac200044f782830d1e443a141c28300c600041e28561001606fc2ec929f0faa1f5c3ee87ed0f1611f4073935b024604740f9825b018640d4396803722e24d2c3ed50c78b660f7223ed29f0fae1d44031911104b6032404780e720610a0e9b3916922e6096c2b0911700be0004005828301ce465c81d808f233a03243a687e90af211f24f7c217218e0f14031938b222645940739033011e05340aa924b23164cdc8b3934f006e4b1423f811d024a1fac4f7872ca227018c428933522dd431e9b3911722d245cc12d805f042e460416c81ed0f0a1d44064808f183f039c81d4ba1983e2e840918d8c983f04a40928b80967307c499383f48d574cd4842468f8d1e0fdc60f812516711a3e60f812917f90fde2b580ed87520692019c14d02aa432a005c6ab0dc2002c00086ab0ac241e49b3935d266e41b40a6908480171aac2b08001001601bc416821101164cec022936f0dc245fc0198407029a4312019c14d218d002e35586e100021aac9b3856101ce444c14184070016) (ReplayFast.packedGroup 6 0x48a41ed843b017e062c935852901e6009a3c3c607014513063bb87ae88cb160c0f7419d819200cc031902100ba0672051c033019211ac91980c90066019c8e585d91022018c81080a320690bbe2af8716814700cc06480632042028c23587872465028e06480330146067623592328147018c81080a3221a00b4064803300ce4d848e540cd8936431a051c0c9014600cc03391cb009a421406680ef0bb2018c810805b006606743e4929109520b3c59c40cd819200cc03391cb22c64cd490840a3806601cc8b1800d0b7e20ec0f3406780ea0332019c06705de018c81090ab00ae00cc914803101021cfc9408063204200c437086dd24864c8c9234067a422019c1778063204242ac02b8033245200c4040873f0e8e13040bb818320d6023c0518445247d019e1778063204242ac02b8033245200c4040873f0efe1304232804d235a16dc03381d088cb018c81084c102a24b1c8b142ef8066410c9144033898200cc99b92428067130491f846500663aec83584c1009e018c81090ab00ae02040a9815d005e458c90882ef235900ce39e92d10982013c01991cb0b7a48fc232929f101a48ca75dc063204200ac260803323964cdc9218ebb2466176420892e09d7713042de804f101913060319021221a130486843dd805a105c1ee477b85460732260cebb221910a62e584c08067018c810877b2422468c8b184290ef648448d1903d235a00cc78f9228a07b01348424f1fa2c6018c8109337222d00ce3bd9211222a018c81090ab00ae00cc3be9319207a0202019c77b24221b7492385b5222a47bc3d781d120d60a6c019477b80c640848448063204247bc78f91ad005e42ac02b877b0e7e1dfc0ae81572486443499b9229266216dc3d7906a9e3f018c8108fb71f6a082c8c28f1f009a42328c2c063211240828c0c04901d11a163428298a2e315a438b5169808e4d528b3c04d0b920b040f351658532164c0f3511782a6490a889c569207142260a89162a0730eac38b5033805620c602b80808fd300ac04044c180a20fa225ec4c1097a14a2177c18301de0ae615c810e81930bbc91987e9248a0bbc91991ef019212b48e540c9906248a492282ef24661744031902101923edc7da8075206640d68d6802f25c140ce02885d4a063013c92d4831a48a0bbc91985d100c6408401892e085df018c81082ef00b2016c8b1903323950bbe81a923f00c6408423282ef005200bc01891ad245216fc406c41f07d11196031902108321054232924285df48fc031902101021cfc3a092810fda2034177906a901b2034026804f235a423c914480d901a11fa2eac20b0ba9203621d8445245216f441847818ba61e02177c0e3019347bc9228063204242ac02b825f2062484488a9117103e4b443a6880d2396178410780c9011a023c8359113246601f49c7820105de09dc11190390306011c05f843b247e422488dc08108fe1fb43a05039a15640c49088063204249148f79117103e20348e591a32071445e8189211222a018c81080570e7a2044040511580c64084014802f005a46b48869085842616fc15c81e6a063018c8109085006200b4914910d266e40c2889c7e9256120362e9880ca1830a948605085a3de491412f80632042015c3bd87410f2e4d0a3bdc063204202048429233247e105420c922924864cdc3ec877aa10b018c810841108164212888c43b221f16dc1ed50818ba600ac84050d182ae4842860c5b503a142fe3e887450101423e2db931ca047174401592e09023018c8108811204648449219043211e48a221ac4350c31424614682fea087018c8219020a11f4cdc846c157221942260319021080a1054914908780964972842c1572452490c99b910ca06b40d488650838ba6016c840c26520f3020497681eea0db17449705043882a48fa81ec6e1082e490a81cc42922c53aee0318ebb204140d60319021029605648b187d9248540ce031902123461f64908903182ba490a408c8112047018c8108419247d3c7e03c85d49d770564408483b80c640840a8814b24220ae48864831883e0f9a412c5ed0401204637092428fd3018c8108787881e48fa214c14b2219018e0738429247e41ac03187e90f0e10b40454787a0d647bc0228043245246b412682370f0d1fa68f7805500e201bc035923323964c848554787888a117c5ea44298852085c908477ba2c60534886468380c2420a214c06323de1dec8e584290bb2174c91992450fb211ac8b190ab00ca0b6412d81ed0f0a1d4406480e70d0510a63c384288f5f00d411b92cc8f0f018c2d68787235a16d42db88108f0f47bc3bd91cb00c6010c10a883b03ce458c14d82d9104a1fa43c34429a3de1dec8e5842922c60b6441287830f0e1dfc3d78831235a010c10a85bf03ce0a6c188483180c63aec91492d9266e491c88682a710613aee8f7803d00760744966910d053608dc019906a885347bc3bd91cb00c61f64919806901ca42ac95387830efe10a4914883b235a00ec01e910d03a20104077903c807700ec15181d0907710b40218215060510a603192d9266e10a4923910d042a0a9c8d6883180720742412c06505b207c2408d22925b2491a405c7f310111f562e481e68ef701bc03191ef1f6e3ed421682110faa178499d8811235a1b6c9a4910d245216dc01e9247059e0aa40e8877b0fd3)))) (q (q (ReplayFast.packedGroup 6 0x253243ac5170a4e118c1aa816f06963ab47d8820b04e63cfc12e8951014221d29bdc34306aa093c747817502e6145c2938ecb08c624ac9c6834306aa093c28b852702ea05cc7478ecb08c624ac0e0802701120724428834b270209cc9bd93889d1f21441a18355049e05cc1a581751d1e4e6c9bf892b271609cc0e1802707964e5c1e5938d9d5a4e447c0538ba6fe24ac0b9817512324e249bd8fb11e46097479f81c32716009a9bdc9191256149c0b9851f02ea111c7d3846f04ba0f349bd8f3aa71324640b981751d5a3ac412e8e9b0386009c1e59396a6ff4e249bf8eaca71308dc11d8f22a5fb4bf412f825b1e814bf6293851f0a2e148c75e825d1d913a3e1a18355049e149c28b8f551d1e3a72428c34306aa093c293851710a23d5474e80891d1f118478a823d1256111c7a840899d3a3d541a18355049e149c0b9851702ea0704765892d004e118c7a483cd089216bc01b8f4d1d1e27a41ed80890fa239b43a2938c9d1f102c10a8e6c90a30d0c1aa824f0a4e05cc1a5851702ea4e249c992fd04e24e640e08ecb125a009c23183cd27463a6c7478ea31d4a0184428840b042a39729d1c23b274a24629ccc34b06860d54127938925fa09c49c9852702e6145c0ba93a304764e6448c80270796118c9d2c92b08923ccc12d8ec2a7473a6c7478e9704b608e448c5399a72608ec1a18355049e4e4c97e85970a4e147c28b846108e224ac9cc9396a743147c1e68470925b05cc0ba892ca5fb4e4c1a18355049e4e24293851708c211ac0b98175274208ec4959397088e0f2c7658f3b1f16009c00085d900d2165c0e783e70eea101497e53a182e605d49d08e97047224ac9cb83cb004e165c47689370c0a0f9a9d0c46b1d4a3aa40b9817503823b2c0138ea3272e101c9cfc901142218144f4539da5da0202496c1e503821654013492b82e605d4495892d004d4e5e9cb844708863a8a9cbcea908923de29c9c34306aa093c9c4817302ea3cfc9c980270b2e4e5c7c093991f26176475681c11e4608dc47680350b2e4e6c1f3840525c20224742539b8a4e145c23053998a4e145c20f846107cd4e5e1a18355049e07047918ead046e149c28b83d308c64e44495539386860d5412793891d5a149c28b83cb08c63e049cb93931e454e5e79f83cd1f2617641e58f81006e16540f282151d0a4e5620592e0a713149c0b9851702ea070c01383cb0b2a118c9c48ead272a3c8c10581e4a72b0f2c7c09393846e24b49c8c4451f494e2e1e58f810b6e08dc01b83cd1f2623bc1088e8508164e2a9c6c05d01014e2628b85270796118c9c085170a4e0f2c2318239125a4e2475184431d514e261e59388a717017426053818b2a0f2c9c0823b125a4e2622484471ef14e060b9816f1d2e079410382091d4239740ab81111d2124660b981751232245c013537f84723a5a9bec12503254dce15d81e2a6df02840bf46258c4a18c42d5536d870a152c9a192830d261a7a30bc6ef0c2e14a29b5c1c5038609c29b3c53320854d8e0998139004d4d7e2a886e702d614cc3da42c1858207a29aec22904ed4d6e1e583cf08b51a7e31786230b551a5e34b869f0b554d562a785511bd140c60c6903108bd20de05c818c88f3158c41b8478a69f15442a98b9c9ff3101c20a8ff8a69b034c2008472a5b714dc34686f725b648fa9a1c3850e0148fe24484dd0941090e2a5923e83ef0d8413d824281a30d0419e81f701a14ce63f984a683d317240f4443d8a0e10f424f42798d6e159438b427584f20d2413a533581b2199c13b532f8d6e4aaa24cc6b709314ca603b84028487087412153278c6a116a990c1f506014c663329318a637157c98cc3af252d4c5634682ae81f3123407c531388024c1a986c3792505494e2ac839d0d4a494a979d38f08e54b8e21c8094a5b317140f252c586da2ce4346876710ae14ea002c59b00094ac611882aaa4b70bc403c9290a4a704bc38792530335492e04b8244a48f1a6c16252458d721c5a921c72f0f4a0b8a284c2af0f321e7c27687b90a12128229dc61d0a761bda91fc385250547be3c6879b23dd0ab619b8231055948ce33292a8a453199c06c8474a42303ec24f51ef84860cdc15751cb8d361c028d6c5c1266518ce21c80cf01291636398858c8c4f18cc31385aaa35718442e08642a21b0e0c8865193815e464a8cec22301b219d41d78276a32702a4013519183aa08628c5c28d058d46261e9845ca30b170c1f451638706445e2a18700a22b1e9c3b6510d8a8642aa068c0d104e143463b387f8a18f075416250c187fe16aa855c6372505423631c80b7049d422603d9290a10b0e6c1ce8b60a0d7186c1275043820205f281ac34f049540863f9849c9f6f0a842764f1f851213b275dc2a104892ce61b38535014204240c0483b8bc207fa0afc15f10231d7c3ab480d8492089c321478783ea09c2234c5bf03c506762db87ae831716fc064c04303c9028e2129366812716f49b14063807a430493e932280671e1c0319021006600a40178031235a48a42df83e88067024c064803308d648cc0319021247e103c0ce808081270324019878708d648cc0319021247e103c234846d033a028c7db8fb50e7e1cf4940877f25a24a7c1f991cb0b06070c03a820b041e47bc8d692110f5e00bc86092cd03a241ac923822f0546024c886804724b6) (ReplayFast.packedGroup 6 0x423c7d240fd882a3e92061c02900a20114027937f1e463a1477880c302b23eac014814b1e1e1f647c9805d0102103c7d240c38e7e1dfc966877b0b6a3dac36e8fb2810f02241a18355049e03f406185b1010e145c02280410a4e118c3e7823b194211246478c9d1d1e3bac2098ee89d1f05bc652c10315513286022823b1efa4e5c64784e9193916c6061834306aa093c04480fd0b621f3a417c08f014916c6740823b06860d5412785270a3e145c2308e7d088e16042bc8ca081870d0c1aa824f0112030c07e87cf0052149c28b882f08c239f407485b11cea109c93345b18476111c2d78ca5080a16c2652cc8f08d6101c73c482f8f9e149c28b804508c6011411d9397105d313e0b788759552040c64e47cf8a4e145c72e804500860104231937f0f9e4e5c36d8e911d463aac24b8c9c8f9f3a4474b8ea306860d4475982cb10e916c68ba83da81fb03f42d88ea500fe188406145b181fa02242d8840f1d5116c6014805d01021cfc940877f189e3a5c2d887ce989f00a40b981751d9601347518e910b5e0f740668eab0db63aca3e7d37f259a3a5a310c46b01d111a60818ee481fb08ec061808900520d0c1aa824f0a4e05bc28b835108d207240de85b10f5e1dd43e784610c420f1402e84c10816103c7bc8fa9009e0b2c77482a91542319404d80fd0e4d18863e785b10f5e1de43d0823b00fe03a42358f8b1f36111c31047cf8b621ebc3bc8749047600a43e780a50012130403f80e908d61b6c60fcc1f1f1610647c74c1f881e10447d047cf8b6200a422393970f9e101420f84c100ba3e2a3e7c43b24cd18360ac8fa088d308ec044834306aa093c29381730a2e05d4234860d0f9e3b2c02681d90426118c60f8c4f08923d7c0ab8ee298af05bc0808aa8989f05bc5548c6502023b8c30386db191e105c7754c1f8a2e149c231834302de1c149cb8c651552329464e868d02123bda3e7c23b00fe0d0c1aa824f0a2e086436e87051e521f3c21d84491e36181c93347cf8a4e145c3e78463009e3b4c37081591e41183611d834306aa093c29385170c1a1184000844717a9183611d834306aa093c29381730a2e05d476584630c19194624d8c9c8c1b4e5c5ea446980fe030c234806701d111a623480c30112082c30686510e8211ac3f680011e3a111c207847e8c1b11a40448eb9011e08ec01486510e7e1d1c05284490c1911a6234820b041e3c62234c0c30bb602241a18355049e05cc0ba806704024d2462b8ecb08d2313c32d91a5062e10147608f5f0892307a62bcf1923463be437081531e41313e009834306a201342df846925de313c34a82c6989f0d4429182f326e61a1a061c3550696030c06c827690eb126c1548c6690a31dfc3ca4827904e01440228e66904f39d40218f1a901f3b940ab8f628e533a8c20a8ea88c1b3c6c02782f19da605cc0b8815702963c6477c82f1027d030e044834306aa093c413937f018621443068e670e5225447894729904e21443068e6701124dfc4a6820f1e3219443a0867d8f2e0ee414246518052149c28f85170a461944040805d00b205744b38ef90fb23c82328c15702ba05447698f211df2013c3ec8f1b08163c72306c5b10ca221441a18355049e022441380c30c1a4dfc0e787790f42187c2238e7d0ca20d0c1aa824f0112209c061860d26fe16c40e787790f42187c22387970502097479d93970112149c28f804f08de17b41008ee9041e055c7b3465190a20d0c1aa824f0112209c061937f0a2e147c2938523101e00a474b8e5d0b624b343ba881f10ea194474d805b0f0119463068e970b6200a49668775037a0044009834306a2178410792931d42194475183c3189e1ca433e85ab0b7617ec75982c5054a31b2627c5cf0ba23ad475284c3123b057475546519d423a5c0de801100260d0c1a8804f0b7a3a4416185ab054619f448e8c4f0e52173c3288eb50d8631c24aece9102963a5243ac34306aa093c43a895c90a30d0c1aa824f0112209c061937f10a23a5c2d880450c1a00a462b92cc90a3145c2938089008a118c1a18355049e209c061860d26fe21442d881cf18af1de43d093970c3d21460228f1b089220be0428bd481874dfc79385b11d6200a42938517039e1de43be8749253a20bc022804f1d123bd42308fa7088e149c0b9851f0a2e148c0b88c5716a202940618ec902b2052c7d68f1108de13143e4482f9d6200a4293816f0a2e118c7c2844915520f6c1ef882f1d1201040818ef4905f10547d3482781120d0c1aa824f0a4e05cc0b7851702ea3b2c0268463104e3e147588ef5089208ec5548bd503b2040463248278a2e149c0ba81731d96118c044804300520d0c1aa824f0c1a21444138e5d105e25764a68e9a904f08ec4ae84490b5e4d4462b882704ba4a741ed894d1cd2105479d495d847621d4799894d8bc2080243ac25d179d2146026804302ea05cc765802903b2214411d88751cea3b8c4a68f3312a309742e9805b05024b940f7494d82ea05cc765820702ae3d7a43ac23b02de11242d7935118ae2aa4632882704ba4a741ef810904163b52428c60d00863974417820b1d3520be12e85d300b620bc0f7408986860d54127852702e60d2c28b817510a23a3c0e081c91d9624b4044802708c60f349bd887504764e047588ea31d4a3a6c139825d12ba08543028e5d0816)) (q (ReplayFast.packedGroup 6 0x120613583cd0bbe195431080870b7212047d384191f5a4cdc3ec87c68903016c1a1835502ea05cc7658249080a00ac005816f069605c4327825d0ba61e0413987830f0a1dfc3f6882b267a0ed40dd856f090210ec1f1482b82ea05cc765816f000208dc0e68a9f123204040278ee88cab101400580870a4e145c22e848318ae328402d87810f0a20ac3cb85d304ba16e41a1816f0a3e145c0b8933d0caa0a041da860b045e06ec3258ca581121602650cf3b082a3cca62bcfa7082a3e12241c0870b720d540b9834302ea184433c86470c1209240eb81c1004d09ae00585df010e16e41e6852706aa0d0c28b848308ba09ac30886790c8e190c12481c10b561616349870084d700ac1e6817302ea16140e08027009a315c02d80810e7e1cf4940881f0f023e9c7c28ef5088a03341358fb90db63eb262bc58502ea05cc1e681c1004e013460dced50296056477d87d91e79161601585851e763ccc7898653833a49f484745858056016c040873f0e7a1dfc40f87811e4e06747c2448380160d540b983430a3e0d2c0ba8ecb083e0924310848300b601647a08f131df608dc3d6871b1e861c2464d448382ea05cc765802b01021cf43a088290f2e1fb460d8f3b1e823c4c11b84c109060a142c285830e42194a60dc02b01021cf440f817502e63b2c3c08f27046e13045e985b504321b747dc464d80561932511c02b00623a8a506d2cb0149265636e870091ff0d0c28b808891f700bc0158e968583013416047d180ba4b7c95647cf880a07041a1834b06a2148c3e8840b082e3e3c2ed8609234a084c36a92d71e6e3d8c17e83c10f9e3e723e8c40503820d0c1a583510a463dd420885db0c1246947be82130daa4b5c7998f5f05fa0f047c387cf85b60ee44ca47c79dea052c78840538296014c78145b18a4e147c23744ef87c2009a215c61125dd0aee0b9816f0221014e0b98171098a0502005ce9d0a4e05cc28b817500a6002c01383cb079a3d247a68f5108ba111420389e905763d4c2168e6d00ba1caa15dc4d71ea2147c28b85810af228320a4cf53079a3d341e58f490a3e148c36e86d71eb63d7426584950956288a044c6db0e01002e0058f5306860d540e082490b4a014c04385b91d3a149c28f834b0a2e3d440448f4908ba111432386791eb24a5c50c87091eba130c2374089884e0fa2005ce9d03823c5401a834306aa09242d28053010e16e40448149080a181432392cf083e10ac7a68e6d00ba002c39e8080829307041a18355049216942dc86030c8e0fa4967408989ae014c15d80870b72149c28f80891cda05247a684250c1219e40728474829305242068f508293135c0448e6d1d3a07041a183550492149c0b7851711da21ac47d80a10856117447f400b83863cb403485d902e605c440f92d100160fd477e84a902920b3c95740899d3a070478a803503863cb41a18355049205bc02d88ed10d60224050840511fe020439e92cf25a2107c94f8f4c857705cc0ba937483c71c246fc405380a63d4c0f18f491d3a0aec7368f5108c6105c0148171009a3c5484787d10e8a02040ae815300b63d1477e925b1e59118e0ac8ed88577078c7a480531ea6010476c84971d3a3d449678445010a309a029c1e31e9200a474e80530b9a177c7a693951cda10b47a892cf088a101c0428c1a80a7078c7a48029010e3a741aa834300a601040268e6d04923c541538f591ea21054811908f1e9a1f443ec87451dfa016404042a78b72149c28b86790c221174323405383c63d2401480870b723a740b78ed9054e19e43088207080a108c2168f4d1ea24b3c736805300ba1114323808103ba075c39f8bed15264a0408483d8854f078c7ac8ed91e920d0c28f834b06a21b6c36a86e11eb64a5c7ae8f45058e126c38482a71ac9078e022804f1cda3b640f186e10ca1081e00880130b720d4429181d38cf2184496b860881133d4c28f85170b023d442bc84191841021e044808703a63d240f180511d3a013c1a18355049e3c547aa823d1db20d0c28b83510db61c147ad82cb05521bcc63741e3809e3b6402282071cd9074e0438e9d1eaa02241a18355049e149c28b83d30b5e112423181d3047a3c54021804d1cda3b640f1820782b23d4a0f1c04d1db2010c736802902de0aec1ef83db0f8e207c10381e30b923d6c24d8d5102022c12103c04d1db2010c736817302e2052c0ab8efd1e8a4c440a08207059e131479692af1e990aee0218e6d009a0d0c1a882bb0dc216c416342bb83b2306c0268ed9008639b40b9816f02e2052c0ab8efd1e8a4c440a0831309de06ea0e9c5170a4e0f4c23180871d3a3d54224808906860d5412781d3008601347368ed9057619460ab8f448b63105c36d8f52857716c476c82bb18ae31922d8ced90ca23d6a0e9c5170a4e0f4c23180871d3a3d5422485af011200a41a18355049e074c7368f15089216bc0e7877d253a0f6c1efc4151ea1074e78a816f155200a40208ed9020205bc0e9877d253a32941ef40fd818207ca061c51f08e1021e043834306aa093c04480c31f0203f4742804300823bc49bf85170a4e118c7568fa5088a313a07ec0870112030c7c08ead005216c4791804d1f0203f47c08ef10f9e1cfc94080cd1f661b6c7788f811f564e4413547cf82b2052c0408fab1e1e01743ec8f928b6306743be929d01fa) (q (ReplayFast.packedGroup 6 0xf3423880ff81ca0022052c3ed00120166293851f01ca11c201bc3ed0b6100260048e7d03323e2c02e80a500163aa4293851f08de11c402c93611e7600dc306800080b306640048f8b1cfa021c1aa8173068605d460f840b01323de476582488013021c00581990b72149c1aa81730686147c0ba800908760164052846f08e2184433c874304923b2c3e7803701fe11147ba93611e6503fe75293611d3502960b9817511f63b2c5114059801210ec0cc80870a4e0d540b983430a3e05d472e84451cea3b2c12480fe8013021c0cc852702e6145c0ba80591cba39e41ec8e671d96117473a85b10e8608bc00440378416019a004c407006e11fc39587eb00121d1c05243f381b203a21ecc0590332149c28f846f06860d540e482491cba002c11b80870b7205cc0ba86110cf2176c3a18645259e161c1e582c107c224dc01342c18686145c3048995043102662dc82c080b3021c0cc85b906aa05cc1a1817500b2103c20a8c1f1eea3b2c12480991f2e0b06308867911fe191204cc5270a3e193c237405983320164752805d02e605d404c8e971d96288c75180810e7e4a049b283da81330174017911a80b3002c0cc80870a4e0d541a18517005602640e4826b0492016422e8f750e86408c7c2405980b2002c04c834306aa072412482c103320fcc495804f189e0f6477243f387960d0c1aa81c9049205cc0ba83f3004e249c302893687e70d0c1aa81c90492002c0cc816f009e0f845538c9108d20f66015805d0c190b060b9817511da2f544778bd309de4b3a04cc199010e149c1aa83430a3e145c29180990492259c02e802b0b72408c0408f270e7a184433c874325a2193204cc0590056066429381730a2e05d4765845d01320b041058f3700b6446a160c17502e607040b78bd515262404013804d03ba3b940808bec813327bc02e817502e63b2c01580810e7e4a04160820b01310b060cc80e90a4e147c94f83f30b0611bc1ed80671e65026694f83f326ee3cca02cc00b010e066411b80590e7a4b4404c82c10a4e147c28b852312ce3c6402e8621041e468c1798ef90fee3caa04cc0590e7a4b4440f873f001608dc117802b010e06642dc83d90132408c1608f270c2219e43a1864d8c8a4b3c2c38621a53e3c4a2c3c3cb0686145c2c292ee858308bc29381730a3e145c0ba8ecb08ba03fe3a1846e81334a0411b822f0a4e05cc0b7851702ea3c74765845d1eea1d0c1e183db1f2e161c2d987811f363cdc160820b1dca2a4c04c80fe87b3066402e805b1e6e3c74105892d009a0f6202cc00b046e08bc0cc87e900ba016c02c8f371e3a3c14105892d2346013440743d982ae3b9207fd2810e5a03fc1ec460da6ca1302135c4150ca506660ba8173079a09ac0e18027010e0d541a183510a4616e40cc86110cf24bbc241820b0492191c32292cf07c220b435884938d261a1a241c5b9079a184497786790bda149c28b83510a464e3c04986b308ba1a1c34986428503070c240419984d60d541a58199041e080e412820304ed066613582810332147c29384930a2e1174005834306964a5c1e0860d1cfa3a2473a8e71082611141dc8e811bae130c241460d8a3e149c23a85ed0c4217ae2f58f7d082a3e822f5c41708323de2249c7291cb906660cc842306860d2c1e085170a3e16040b781710375066629385170502117400583430696066472e8e7d1cea39c422283c1077236fa0ccc51f0a4e11d413581990416080a0ccc00b0a3e149c23a80c102e209ac4168517050211740b9835502d20d0c0b7834b0492080c2f5811b0fb21eb438d860d027e07d43bd8237154e2d3c6478c9b0a7a1b9c842855903321e4c220876b0c9a11143da84931f411e4e7af815d1ef91dee78c815d1e41183648e8ea08bd7147c293847506960d4406c919f05e31afc17f428182ea05cc1e6826b0386009c005852706aa0d0c28f83511d96107c0278249105a11d4140860d0ef617ac16187930f2a08dc178479582de2a9c63181011dd6057476d47939d22055c75045eb8a3e148c10785eb0dae133a3bdc6e10cfb17b4310c62101b24a4a306c00b04d60a0428f852708ea05d40b983cd0386009c027867d1dd218343ec814b1e0d19f60ba8173079a070c013804f083203648cf8825041e1884775865582ae3da2310c34b06a2130c3ec82fe8503147c293847502ea05cc1e681c3004e013c1e980291cba209c11b82810405120e3848e8a850339841078e710ef619f43bc426b80160d540b9834b02ea09ac72e8e69090618841398e8904ba174c32a8ecb1cce00d411b82810f2a1e4c3bf882904a24b3232ace691cfa3974293834b0a2e0d4422e8e750826111474084c30fb23a2c1828e6505c2335a241c62104d639a472e800b06aa05cc1a1834b02ea09cc744825d09063b2c20f82491cce08dc62a44839cfa3974293851708ba39d42228be119e2181468244818b720d4429186110b561b7436b868684d7002c2ef80870b720f3429383550686145c1358e9b00b6120432a845d14463a8c040873f0e7a4a0440f87811d62184433c84830c8e190c21182491d56070499185ab0d263aca32ac48104d63a6c02d800b02e605d4765862111f63ac404092ed0f0112061358ea9082a10647518eab266e1f644ae426b8bbe0f34135865509023cec20c8f3d266e1f6476a814b1df5) (ReplayFast.packedGroup 6 0x19f42ef801306aa0d2c775815d1db6080e1078281040519f62ef800d0a4e147c21182070dc219f423a4653801a00240238c1a8c1704fc26740539dc605640298f7c8b9f170c025845707d5148e0b781750a45162611780be8a4700a4018802f1e923c5422b8247017d120612981ee88430d0c28b841fa56e147c1a58716883b174c3c081ef04ca3afa1f3c07f00120ae603b80e881373b147838ea91e760ae4015808f04b6026a15cc08120660ae2135c04907cd05261a5851f02924a5c7ac91a31dfa06f42f081c30b720d442918f5d04d61b742e787091e9a13547ad8687078a12c433f85b5083905262f081c309021b840a4441d9042292430585aa84d7147c7ae91a31dfa145c29183cd00fa1b8406680091ea6133c02580471ea209ac25785790b0238da1fac6cb06090f9e2e2824703c909ae76c84971e9107c60a78f6883db05cc0ba85a30b4a009a0dfc0e7001103f60208110818b0c5c09f409b818a1cf2043cfa50136021c0738eac81373a140df809a819b05cc0ba81c300fa009a04dc0fd1e4600bc04d8ec700ae02043a087ed02ea021c75680cd009605bc1aa834304964d2c05f40cd81fa3c8c7c085b7007a145c293845b01363b1c0438ead02de05d40f68e85082a015c040812d0e7e08bc94080bf008e3bc40ab83dd019a3dac7d586df1f6507b61aa834302de05d401f824b017d04b62db803d0eee4b3207ec0871d5a05cc0ba81c1009204b479f81f101fa3b2c0138f81079a3e4c0f680e11d0a00c49b041ed810e3ab40ba80490a4e05cc07e81c12742009a07ec0871d5a07b407e80e31d8d07b602a81f1025a3cfc038807700f63a147638f0f04d63e040188f5504b6020439e881f03de07b42eb82d91f6a1b5c7b5426b80f63c3c03b8ec700e23a140f8812d1e7e0d541a5826b1eaa09c412d8bdf083a054c7d5426b83e204b47878ec71e7e0d541a58351083e084c7aa82711ed60bec12d82d919a907c60f88e85037f105420c87271f023eac7879337037d07c60f88405010e3ab402480711f26101c7c082150f9a02dc3ed41f1810e3ab402481c102e605d47658027079a3e042038f92825b149c28f812d00ea16220dfc14b1de104b60438ead0092070429381730a3e05d401383cd08e2026e04380e31d59021e04b81f11d8e026c04383e6813709ac3298e850a4e145c04b8461080a10548ca8f80810f09ac3298e8503e23b1c04b80870056016c040873d25a2207c39f81bf0a4e145c04b846102de05c403b80731f263c3c21083c50bb24abc1fa8213025e04b459d8a6b01361cb2135c1f11d8e025c13583e79e7e01d4004426b9e4609ac7c083e70a4e145c04b84610e57101493343e78ca63a1402d85bd0056149c28b809708c2020439e92d10e560f9c00680868e57107c94f8f9284d7194c742802b04d63d52329c1f11d8e025c32941f18a4e025c0f88e850a3e03042388071010d07c60608527012e147c0f880090b1301f423841f1812e07c4293851708c2101420a92671f0107c604780571e7e07c4787802b20661cf4062825b1ea907c679f802b00ae1c9c819873f0e7a4a04968929f1f261cac40f81f1059e1622395c5830bae3ed43d6841f263a3e02393c40f08323e4c3ec8faa8b131cf4968817302e24a7c7c9807b027d04ae13285d310b503160df874d103e07bc0f680c50b1204ac39347298ab2065a329c06b010d19363e583da8c433d447d387811e75183603e88248b0f1ef41dd44ef8a4e147c23a448386420f02210cf0f02a23daa0e9ce691cda3a2412e9324813b002404e80d31cbd047612e933f0f01030e2dc801900360d4429185db03a502767368009018639e403e807b069603041aa82711cd2096c04e84ef1cca39740068343023a10845e78483049113be7328e6906960d4473882fb05b22f72241c6e1207a3a040a78e60823b02747368009018639e403e8e6904b60d2c060835504e239741a1824f1d0a08ec5e7409d813a030c73c8e6d001201f4734825b00f639941a580c106aa09c472e808f00aa0d0c08e8e7104261b5c18e82491d160b84628411d84b6399416c9384813b030c73c8e6d001201f4734825b037e01ec732834b01820d541388e5d011e01540b7835102e208dc73382131ce20bec16c894516ba2adc0f6809d0f12047439840c38182030a210c22f084111fe276881288d316e43044421846e4b6473342b982e605bc01688fb05723a420ccc325078103fe1dc89be80cf0184420400b97a60f545eb4009801603fc04385270a3e0024033848308e100260048211001503fe004800b01fe149c28f846f038605cc0ba83cd010a009a07fc00b06aa0d2c10185b0814b0f342374045820e4b6a005c0ff06860d540cc82490012002c0438045014a4bf2153cf1304b63ae2052c5270a3e16e43a192cf084211c2022c00b054e0d2c1aa8271014a0d0c0cc8249001205bc0228597122e21cc11b80a11e3a253c21092ce808b0d541a181990492002404385270a2e011422e85270a3e11a2022c17302ea0f2c022802688d31d0c23a42a786aa02941a1819904920024043852702e6147c28b81751d4a0f3423a82a7004e011423442a7810e147c293800906aa0294752819908ea0d0c124859708420a9a234c45d0e850f6633382728187149c1f680c28333002429381730a3e05d40e08043004e))))) (q (q (q (ReplayFast.packedGroup 6 0x15402c80371cf2027404393710696017c1aa809904e239b472f8e6904b6026c15d8e75079a3a040b981751cc2125c4a983fb004d026e293851f041e11d204cc055005201647408e7d013a021c01b8e7926e239d420983cd019a0bcc0238e671cc21aac1018e7080bf00a402c809a80ab015402cc05900e206fa02ac0550846016202ac029013a01641e6808702e605d402f8e6703820124179826b048e084c0138e69013239c402a8e890ba6074a02fc029013a038c014808700b239b404e85270a3e397c02f809908e9017e3ec8e6500be021c3b28e75007a16dc1e6822f015e4b3406687751cd2207c95387810bae3a2474580c30985016602c8029084e027205dc0690ca5026e071809c8103039c10c402f807a16dc966402b82e605d447888f3004d00a6043802b005200bc03f809b00ea03a420280808137101400480818eca081a017c087005600a460f84050b7201fc01786790bb60a0404c860904de0022017c5b1005300a4043852706aa147c1a583cd019a00bc004807704e2014e04d8474805f038c0158405010e1d941e68029019a177c1aa851f069609c427786110cf2026c33b85eb09861c5a015c02f084e00aa017c02b01c60f3401480cd005e016c02b8ebc805f0d2c1e68029019a0d54138805302ea05cc06e8027038207b4015808726e200bc33c80811d863ccc12d895a810307040439371079a00a406680530062020439f873d2502207c05d811d0876443c1ed82a708c9047601483cd019a021c0e0834b06aa09c42ef80530b7201fc0b78175017e190c11782c1025a0a9c30388f0817705bc0ba8f130176052409640dd8056021c9b883cd00520334029835502de0d2c0ba805500f601dc138809b25fa00bc1358247042602fc21d80dd0062020439f873d2502207c41483db0b0607bc1288f4081bb3c0c0a88f5e813700642ef83cd0b720372017c02f01363de43108031273900be0b781751e4e3e14017812d010208bc39f80bf2502444204dc16f02ea026c11780bf087602ec3c0874f0f0902ee7898f33005e42fc887409b823a3c4c0968f3280570f9c0148053006e002404d82b900aa006400d80870b723a9401580810e7a207c0f980751e6e1e047cb86110cf2176c05d86428137015400d8f8b019a01ec03b8f07013605447b342b98876002403f82b906a1037630886790cee03742d543518012015401b8ea50056446a179c20b04d500de01b83ed084d02ee05d8611084100de00483ed010e00dc140c019003616e430886790bb616ac05d80dd8a3e0d2c22a40bb8a4e147c06e867680a7021c0298f4d01760a041a8841d1eb2115c00483df05e5115e02984278a4e147c20fc0e308e11076043835100a63d3405d906c87bf177400c801b1ea216e41a1851f0696145c3088679018616ac7a992b70b021b5c357857907824aea1a8c02b0a463a72140c2810daa014c7a680bb0502109c7a4803105e74d1c7ae42819ea2021c0298f4d017601742dc807f0686145c7a9842f07960a040048e9d003200ac81180810fa23d643a08f5d0c2219e42ed87ed256e15e4865864281bb03742384281810e00a40298f4d017601740b781750a46115c05f822f048e3c54040873f0efe4d9496640bb881e3d42029c0bb00a63d4c20c8f5080a702ec202805300ee3afc1e68029019a3cb402d808701863d6420e82650f0a1d4414090c91d390a069b883df1e9109be3708247043102ee02980771d7e0f3401480cd1e5a016c04380bb1ea6108c0618f592102107474e87890a461cca05dc05300f609ba029c3cd00520334043817302ea002401393711e920f7c02980ba84df054c77e41498876162205dcf530576118a029cf2d06960d4426187d908463d741828efd05c2265a014c00d0012012c0298f4907be0034004804700a63b640248f15010e00a405d86508053014c0a48f4d001a002401480871e5a083c7ac908301c63afa107c5df001a00241aa834b083e11ac1384149801a002402380531db2012478a808700ba055c7a280bb1e5a00dc2ed841f04a6194a05dc20f05e60522029c00d0012011c01483550696014c05d85e104de0a0439382770402083c407872d02ae00340048047005241b477a472da0da3db2393c00d0cab038c004426f810e02ec2f0851f0a4e0034004841f04de014c23840bb8176014c0068009010e0d541a586550bb6107c33ec0d904e11956006800900963ccc79b840b005241b47a043dd86964a5a05dc05b00a600340048029010e0a041ee85db083e094c05d86531f3a175c83c46538bb2212a05dc08700a60a041ee86790bb600442dc80130c22003400480bb0686145c95b43dd8052016c040873d103e4b443c0929f1f2d0a0600680090096081e103840b082a3e2a103cf75081e3de2029c00d0012021c293851f0bbe0a040298423040e038c23a405380b6177c0248047009600a400680870bd6014c1ee8ed3010204b439f873d045e4a0440f910f0f0210ec3a18ef487bb012c2f5805b009200a404380810e7e1cf4940881f0f02194c1ee83db1e423eb421d812d045e1d0a329c049010e160c2db81ef1e4e094c20fc011002616e41a185170c2219e433b841f0177190c05d86448503021c329867d0502080c0ac8654807716dc01d4203801a177c009808706aa0d2c1014281801a00243298087008e) (ReplayFast.packedGroup 6 0x1bf238dc3ab0e35001e2a387030e0218a431d80069e530e7c793c31907813c8e2ef85aa8f67151c31a8844853f0cfc17f423f85460a7c3d9823e853b0d9c14e4f21851208341ef4f1d84ce0d3c179479387561e4a747ce8f0ec13c6e3ae876109da1e749584f15846213b214ec75d0ec613b43c78337053a08fa788c7a309da086c15a80df023609c40f582e28eb71d6c3cf4f0f84620cea783c1fb04e10bde17b82709e0b0a4c1ad4f038b7e093277ec10926293bee29f84649d530da429c810902f9174e1ca85d28b170eb4754405180a2162a77bc7610f3a0aaa77ac12f0aae0b9c88a81949de31e743b64ee9a4f20aba42ac8550e72119242bc53f06e2215c0f647d5849e092c02487d49dcb012402382c29dc7212c76cd357084d19ae4258e568c8319ac3204ed3858e01341624ecb9cf21bfa764c559073a0652394c39d0e513b1e3b3880285e3046c1784ec58cce4de233ac4330cea11d2761c38b07753b062df85bb05913afe06f8ebe977b04a40918bbc9d7f199c13a41e1a5e609d2086c10d03c20b2275ec22925c53ae68e9916f047a411a75ac1f904e93ace352870e9d630a3434e86950b6108ae377822a9d5b19b433985aa9d5704dc09880269d53037c15a8ea900f209c2754c27704e2179c9a44ea586fe472a751d2731d393a8604c84c908e53a762a5816f04862fb430887189d37151c381862917d91e1e2a4837d0f0d3a5e219866308e93a56246852883b30df408681d89d231db4747c75902c53a2e23a8473086e4302477c3a911dd3a261d592448b930b0c2e482c69d0b01ec0a245eb851a17aa511c55709ba288a73cc2c50b8a0792738c4e907aa1274736c507089539a62e292769ccf01cc09f4e658ace0692730c6b905fd397e30187cc9cbb0ffc23748578ece215a71bc3a5078133c61cc839b178d32861d28764991f05ac1064c578cba1c52169c2d309d9315624482b98aae0ae234bc6690d2d20464088166983714e460d4c4f8a72307e1b18c1b820605f25f6c6e904a21c642b685e30fd92f86081923e97bf0e841e04bcf82360ad25aec013004a04425a7c5e70ced18862b492970e2e19a431046978cde1a5a553c37124c12a4e24586b10d2a1d02393c6270e4e16aa511c489057127be14682fa92cf4954425485790ae1bda4aec06d027d17ce2f985aa92970fe44a2c56308dd24b608882c2819b15a40e980cd252d057e1b8815f24c10ace159835a92571e8c3ae41dd86f6077408682c292330a3448c491d8d461c3a48cc6b905f9077e0ef82028eaf1fc43ab490180de4d223aac7a30ea923ee35c825091e7137493448ef8d7e04ec17f485b82460b9a425c559258521062a48844904f0a343e3826d0dda209a02cc1290d4a016241ed2f10d211c6e365871a906f198c38d482d82360652415c37f0fb520a631b8246904f0a3413683a70dde16c2196c32d0775209635c81470e01208634d83f683b71a740ed82c8901f18e4126409b8e32195c04d48078c6e090a3fbc3f9085d1fb693592b683b3076416147eb8d464aaa3f4c56926f11f6e31a87028fa30fe423947cf8ad6199c06f93788d93071c36447cb83fa49d23e4c6ef044e0d6a3e3c37b03be1a7416247958ac64de23c9c6b922e11ace05e86b285cb15a494b4263866e098c172478982e60a3c9314787821a20da3bdc1f70f1e1d8a3bbc3ab0ecb15a433192968ea301e4100410b82160434013452389e6148a3a7c047100d1d361a7834105891d1e6d5812517111d06148868683cb0b14163804d03c91cfe0fa8c428e7b1d6c3e047339496293c2d5473185221a54959472d8d6e20f2393c4370c311b2614780268d871d7492a81968d6715240c646218d921882342c38d07163362338c35b24e6089c2d540a5879e029232dc1df0499194e92b83ba8ca315a438946418ce216aa310c6c30b5510d611384348bd70ea41ad45d3825e155c0ca45b18b5616240fe82fc8b131acc35e85aa8a77196432f85aa81970a3406545278ac611d2291c3f909a113ee32d86610b5513be2a4903089871574153412b80c204aa21ec4fb08790ab61b382ac84df153c137404586d6011224bc55726f911961b4904288c70dec863445780e61f2222ac061254d109e1b683de884315749bc441d8aba433a123c37f048d07b61b881ec83a715a40e943fb8a822112049c5df01250b461b7853a856b15ac1684053856a014a01bc5c7006d0fde2a59342831708540c543e780fa20b21efc53d26dd0f6e29e883526dd0d4629b833182060dc40be42f383ea4c0a175c55f20710ba63759307086619bc03d8529098e100a168c3ad01be0692160c12324990aee09d83f685734afc0ca42a788ea144c2c042818aae04940ca426f89b249a2133c3a70f0d09462b683b10e2d091e34d86fe841f198c38c4207869e0cfc0ea824a84070dec81a82c483db14fc0bf41d38cde1ad438941898abe052635b8712823b013c8c240dd8c821c0a066c6690b55030e1d786650e29027635a936881370ec42b687190e2e19749b4409987624b9a02fc33707160eec168826680b30bac19882e880ab011c0c4931f22d1014e0788684806f013c1f54029810e149c1aa81730a3e0d2c0ba802900aa016404e8e6d1d02017c72f8e7d006e39e41e693711cea104c04c8e6904e2096c04d80c31296014c01340c38052)) (q (ReplayFast.packedGroup 6 0x1f128b0c6d50d9e1b5c2dc85fd0bf216f42ff80550c3e0b4c37991f70826480a7d7c6b90e3e312a169c2d324111e8690691f90826481202ac243048e123c37f863b0dfa150c6118a9917ea30d45ed8c2b1886139408480a107aa43e402a905a8deb0cf419f87ad07ce0bea30fc5ff0bf23122307ce150d6e381a2d6ccab0c3a387226fc5190b010f5e38e8e4685af0dcc97183c0840301bc10042d38de6483211ac5ff0b7217e42fe86cf0daa4dbc26f841d0bf217fc6218c350daa1b3c2dc85bd26de17e42ff86d70bfa137c611916126ea0f5c21d86a30e3a312c1d286b90d6e301461e82350d1a2fd41b983c0846b12242a785310dca16e42df85ad24823ebc8d4920d0dea4ddc3bc87a105ae12843f787b705a6183c11a861e85af03ec1518ec117e90b4e3fd826f05ae0b4a9bbc4890076074401784a1051208d43f787fb09da0b5c137516189ca30d226fc1b91846310c8b084df187a1adc38e8c4aa2c330ac6118c4308f61c7462591610de648e28b0c6b9180a06b41668b43024645829bad2250de648829b7c5ff0d9e16e42fc936ea6e705ec9b8c8010af54dbe62483790dfd4da6553935703294d9e2329365a6ae0a029b0c3790fb54bce1d78714a5a30da40be407580ea25320cdc39d0335408e97984729d3b0e1474e4919862e246275ec36325a1123e1c1902286ab0da49b340db81b63af214bc297091d0d0e1aa80290c360d0c12742e98ad20ba28f7c36723dd4b5e2fb92d687b70db41ed535189d6139c6e0534b872e334a0efc5bb03bd4d1e35f84caa6870e441c6838b19bd307627584e718394cfe1b6817ea67b0cf417f52d186da4b4200ac015001a02fa99bc42718e54c962a885530a9e2f0a991c51d08e14c7e2e383eaa63b0e3c140531587ce11ca981c56309994bf603d8402a5e7149c20147278b56089c39352ef8b1e100a976c36d02f94b9e6e584e51bc14b8e1a3833d05894b7e0798110a57f070495f52db8a961c1296cc51d0a4a11ba968c37119154b3e1ce8bea8bd705c42f54e5d8ac6397295fc1c504954ace297852d1b994ac6214845ea55f139c6fa52ad847208dc8335287a32a0f8c94385c705914a9e2dd85bf05894a7e08d84cca53b14c42968ddea503139c58c527d89ce13846ec520f89ce37828dcd139241e0b848dc52778a6614bc2968b04a4eb0e6466f516b8a1e45aa364c37d0d920b1c16281c10215081610284caa48b070492252699dca02fa5a6cb4d084e29d2931c0b1004d49862cb85a50c95496e29885330a5e2c32338c37b0ce10f7e1b783dea48b070c10c520b8b860f8a597cb2f166d46b61b1836106ca2aca8bbc769032927be039807513dd45d6298852f1ba945ae289846ea2d313ac67d511ba09a08f48bb5115a3a246e412e920a965f2cc413d8b2ea2233fb47fa815721c13fb68e88fed02b2436a887c54f0965432e2888686a1933aa49ab85d2a1070e640b690829d370ec474d4f3783a615a479b862925713cde0038f37067a1c5a78dc16b02123c6c75450c7877e449a860c399050142061fb91ad04853d062e086469def0db460d8d5e8cd719ac6214ef182123bdc75447a585120da4080884b1de20aaa335c66b251206b40d987a51ade2c8c5e28d1b06160e648408db28f4b35bc0d6866b0ad20e9438b86a325122c8c5e28d1b073242046d9828910b61e943af879b1e820de48605081a3423ca4725837905024d5c7a0466b864a42040d681b30cd543061b4810108ca0abc29590bf8d121c02847d2552585420e92a87a309da064413082e28cd72c8c5e28d6f1b6619ac3b5875f1d5238fa840cf29073e0cfc1bc8377035a420233ec1f50cf9420672b8b23178a35bc1ce85591e821d7492a8281032a0bc4725506d85123e123f6c16f0fd93c9e1bb8f268e8f2ef43a347ed8a961fb27c3c3951f0d410e2dc9276a07b0e948b8431986320c7c14c5039863a07d48c182669e8b3d146b841db8646076a751c3b102de1bac1c28ea2a06b0ec447d827902893f3e34681091f9d40ce2b29296a063071c011801902820c12811c63d1f731a6437f4fb5867a1c0274dc1710dd649cc74d4fb39abe13746b34ef5872a3bd214ec16b02da29fa11fc16b053a08fc0c046b387021aca759c3971d653ec63448ee89e9304047a44fad87ee2c8a7d5c6bf02813ea61bc8f43873e3d0a7d3c2891dd13e961af82ae9e230eb47884f9d809a09227cdc48b0a513e5e358848b09953e4e35886bb0c4d3e3e12a82e29f17041c91f4f878eda1e9c42d4f85843a0d9c397485b85120c2c42d42f3863a0bca3adc75b055d3e0618582ae84831e3439782a1048116161c185849efb0c243294f7987060d6a7bac31d05f917ce2fd85f29edb09842764f6b8b8a190a774c3691dd23aa25f6c3b10dd605c49398bed25053da69ab84649ecf0c2c1734bed8c562fb27b1c3751eb13d7e93c84649ebb0a241064f5b86d2040477b84649eb30e940cc4efd86d23aa493c8efc9eab143c8b5448f891e1a1a7a9c3ad01be4daa7a0c3691e823952759c5551d65098e131870e9ea3186c34486f69e9b0f542534f49820e2c4a7a2c3091b6903761c180dc9e870c6c1e04ee982123ba27a0c10124c13cfe31a86fc9e7b0e2c1c88db69e7704940b14f37813a18ee2a3863a9c9b155c7264f3387420662796c3790e0118ee31d8f2b8d32) (q (ReplayFast.packedGroup 6 0xa341d58e609edf1ba40b7854b24d53d861cf82fa9e4f0c8c0ea82c8940f040c50341938182064a48cc3ab1231187e0819372885f10bc300861e97df0f3c1e59326946f150c41c4a1d842a079a4f9ca4524a626d2217c55d005e0f341e783cb08e2039421789fa931f287452488eb115a279451b898f0a6a0e3c9b348478a864ad230fc02f0c3e06e44df461f8aba187c3a4c5450b01187e01783cd079e1574238888906c603042ae802f079a0f440d788c9071e187c3ae9255263a064494f89f28c3f00bc60d89ec8b07284430e89388903156c2664455a3ca45cc11e9048880b1c744ef427d846e09f40ce427f87424b72017c481005e2fbc13f84090826101410a88470b6e0f348f082112386039407390a108aa417a13fc4050b060f2c1e6827f17de476410891bb01ca039c84c868320ad160e1e583cd04fe2fbc8ec82112376085442384810b060f341e580e501ce426482b845584b608dc13e87ae84ff00bc5f783cb081a101410891bd0bb200bc1e5840d17de10148ed8211237a085442383cb09022fbc07280e72136416412d8455046e09fa240c02f17de0f3424084090826101410b91e1077247f2240c02f17de10141e683cb042e12041dc91d9081a476a240c3cd0796187c20691f0805f1014301802e88b3150c188c55b0b0100be3a483cb17de1014108802f237e01a410b8f77042a211c7b0845913b21204367922725ea4b2418844818796489416b82a513050c464ec802500260f2c16d831113620a6c151839f21f23c9c087445987962fbc2028749042e3ddc1dc8f60805f0f2c3a4840517de085c7bb8215108e3d842038f6f246a3dec1dc8211238e176403485a30b3a276422c802f1f5e24e43ba92371ec6207c240867688b3168c2ca822f046e191c322906508b20de47d4870113621b3c16d923a9ef7180c2024f6f8e922fbc20283cb0422101c8e38215108e3d847b780e521493dde8fa840724013dbe11c903e9ed71c8c52e4f6593860f544e4474997de0f34202874904224712428c0e720c11d261e683cb242a3d948cb8bef2456478c0738749088a418213ec85104f93d96202821517dd10165f784050036004c0454f61a3ce101c8ee4847879a0f2c42380009e9f08dc8344f4b93b21c845314f478b4616742ca85a70e663ce6531871d14b93cd62a3870097df2fbc1e683cb1e6a4014807840720293cd61e683cb1e6a103c20a92149e6b0f341e5921b081648aa796c54126b502962ae80a497df2fbc1e683cb1e591d2607380e520c21d248514f3181ce416a796cf2d200210348014f2d882610248064bef882e2fba2d9c3730b653c8e0ea824c9d1b0f341e7856b1d193a9e3b087f3093d3a3606b84709ce7198c2374e6f8dd6157c9354e6b91924b0c4cc4bef879a0f2c20c841124252a560739065000208dc8f34a8b8c22185413b44958b1e166432342d38b6a00f41698494905f041c0808a948d5b2fbc0818a8a839f08dc01a8447039e4b2c41745af8a863cb228ace471c8a1c7c6ee41e38d76132a07fcc4b01771c74624406b80d616bc7bf86ac80d73a3407f851500d607042df8f7f1eee02ec7ca844325b21bbc37685db273e16aa05dc5151efe3ddc2df8e8d01fe01ac05d86ef0dda1bac0e0826b1cd639cc7538f99088a39bc2d585dd0be2078c7cf405b80b641e2746c5151efe3e3273dc0d908e139ce37786e90cf2190a737c60113d139ae37786e91ed5242e29293228a2b01ac05d81c10b7e14541f686ef0dda23f42d586ad8bb64b6228ac5bf01761bbc37681c10c02242c28a45cba6123064609871d182d14562fa85aa88b718046e5406b880a01ac22d91950a2a172c207840b1ef5172e73f84071ced1456035840508b646547bf8e7b1eee10547c6445b880a10a407fc0bb0a4a145422e826b08b501ae07f806b0a3a3dfc292847081ff101435680bb8416084c2fb81c10b7e12b473580bb042a1bbc376834d06a616bc2d580ff1e7239bc2e586d505fa3e7c16d8e729cdf3cc47a740ff81fe102c301860713f503fe7378f891e960d141a686d50c0e0f042e580fe9cdf3c8c79a4e6b817608540e085bf0bee16bc25686ef0dda16ac7358e8d1cde1b542e54e6f9cde3cc61a2834d0c0e0f0407f4e6b9cd63c8e1a683530d460b6c17e8e738c0626c2256c6ef0dda0f3479140bb81763d842fb85ae817708547398f7f1eca102c7988f470176176c25640bb9e8e3cc405d84ad895a3dba05dc6030dde1bac33b825301753dfe37786ed03820f342df8f228c9b1c7c6ca45cb8b963a0c7c8840b1efd172e2e58e7708223dda2e5c409082e39ea2d7c6ef0dda07041e585cb0b55121622185af0c9a121281fc5d908aa49640174691847240fa2d9c32117bd125624a85b30d2147e61c7835f05120eec84187ba85ef0d3c17b51cb82063a3c60d516186fe150c8e54785874a1c5a3bec12325860c2c748474b80da4cea3a4c035046e20bc3a4874b0b061df43d7474988aa20bc3a487849f5f01a412e878104ff4b9413f47a191ee23e418488f48c3f47f420491f28c1f05448ad42d3a5e2074211ac71f1c29015636a86cf0bfa17e42dc85bd0bfe08d402a861f05a630541868faf18090b4e3d086cf0dae16e42de86d50bfa17e42ff823500aa187c6e38dff0e3e183c26e82d28f431b3c36b85bd0daa45843d051a98252) (ReplayFast.packedGroup 6 0x15a406080210c960de40d987010db600bc49489e9140223244448ed90e5100861ab89070aee008401880df0cf500c623689fa804315dc06f859d0b2a147c010867b0c11008619283cb083e147c90e8031000200f42db83cd245a016c108901723d2102c02e84c10042419a02dc41f0a3e0f2c90e8031000216dc06f923d079a48b48e4806900b647a43c087830efe1ebc070906680b70864018c0df083e147c91e83cd245a17441e5921d0416062c8f491c9202e0974205803100b5147e2bb85a30b2a191c325851f005e0de406f83cd0db645ac380451f8c0623f220fc61b01be19ec30d80df079a107c28f40e181c211ca2c1c23d046e47a22bbc5a30b2a1804323835701be0f3420f890707a23d1a20fd16b261900860718013004203a40d980be86af029406fc577120e06d42c180df06ae15dc4838f2d0c722fbc30f8ebd0a82186c0148e6f083e10bc43489df1462239460d875d24aa13c4522486987960f3c2a0845d012e10bc0f6875d24aa21a44f288eb263a13c45244869885e1c7c461839d050213c44e7461f8b06037c1ab8577120e3cb42a0861b005239bc5f78885114e1c7c456435786ae160e2bb81b9120d0d5e06f866306ae107c46189e50b0615dc483875d24aa1ca4060861e8b0722142bb890701be160c88689df154e040c4e4461f879a0f3c974441f8aee06bc48343578c3e15dc483842f079a0f3c2bf857d035e21a4436841f00360024935834506ae01ac124486d8aee241c2178b5d004a006c278814109ea037c3278013004202fc004926b0dc2180c36a86db06a60d341a282c705fe022c4c780e90e3e03044f988e490d315dc483842f0afa15fc06f801b00260084374910d24d602fc004461f8cc6037a302c489020610f43db45778aee24e42a8897b01be1c8430281ad01be25ec49c85510aee1c84302886d0e3a187c47281b3114e21a42bd92091026262492a87dd258626d230fc0df12f624e42a885770e421814436837903663d0c5ae88690c3e0c847bd8347078121a626b802f0c02139c4f6461f8af6204c40a92550ebe21a41aa861f112521a645c92c312c9187e1aa810710d21df443f460590da39cc0128013079610144e1924109ae187c410896d1392045408390f70c02181230fc885241227244b6861f10520284492486da15606cc92946059eca26fa2bbc9390e4225ec06f85770366270c23d92368aef24e438e897b01be0f34012801b079629742bb888d142e3ea45ae8a07133a18044f481ad119a04fc09190b3080e42d22bbc0df08f615dc444860510d915de52e847b13322d742bb4999835a037c30088c88aef11ec49c871d0aee1544012801b0796063c7a589ed13fa040c7d4813f133239ac091876b21661d7c222817a9e97180406f4e7b86421a6c16b4a69a04e11148594a5d8ade28fe74681ba9273037c73989389423152c08a818c8ca7194c98e47dd86e61f7248ac4e70c3d244648a891092f725ec06f8bef1222037c739897b122b1c7448a497b8c06037a49cc603122910162028a690e462792202c7210809169e18d91e48b07221449284271385147e2c18a5c81bf147c48383d101bd147e06f897b0abe0f3c1e684710036038c2bf80091cdd0bb605b929a81bf16742d1867701be237c531839d05da0f341e783cb0a3e24e42d3881b08e211742b1855d012e28fc4838a1111420db4299936502fd284617683cb079e0f342d3881b1f31169e2ce85a301b219da28fc59d0b4619dc17680d9079a0f3c1e5881b016e1172176c59d0b4619dc1e683cf05da157473d42ed85da3d1a236c47b14210bb62d1859d1ede1574483846d0a3e143c1768676863303ec04b817a85db3d2c37485a30b3a1654012801b0b4e0e841bc930d0c8e088c1ad83c104e20bb418c93489edf16742d18677079e0f3473d4f6b9e96241a4ecc06b06ae0d14125499586f20f0206fc3cd079e15ac06f847092f710bc48385a30b3a0f344ca87070e4219dc7a389d901b20de41d0897a93630f444834995885e241c1e88a6292f70f0440d8994928f055c85c43d187a20ec413c83d111f60f441d8856d004a006c0a280d703490f4673980250036251c4bd8793027e0f442b492e50aa627644d88983147e13843be810111423dbc7b552e59ce6237a96cc5332411269e18e932093470d8c8e543d1879a0f442b286b709a925ee4a38e7325b2251c4bbc56f104206ea4a3ce7311be4a243c98977072a251a4bbc5530ad21e1435183a504f24b943b687a70e6e4bc44bd812504de25dc42d89a292f7269c42d897aa5e30dcc24152e5a5860a044d352dda6e23aa296cca5d0e462762965c6d504a14b261da81ba9023306c08188108ed313843b4931c948b4c74522529f86c6139c2bd8801183549661d88278a4a714c429789df17de270a920c02f246f18044df49478732251a906c1070ef948262bd880106a91da63b4857aa40b0eac18d86b923cb0a7c7a1519587324d9a8b9c1292395434608081629ce70f341e785691ce542ae299852f1119428e33b8472a0f318d41215059870618dc37f5057870642aa5f7c54717dd412619e87649f5f3aa4527d0d10941241e4838603149d3e7e98e81251d213e6605a845c9f2b0e9413c4f91824642c27c6c549016a06327c4c38503191f7618987dc9eff151c7524f7b8d363dde1bf82c69cc3)))) (q (q (ReplayFast.packedGroup 6 0x434c00c8023027e22fc46b90b107421544170826311691e661b4810105120abc7748799138a49541d1884b119d291600c802313b60e8c09f8f9111c128fe1c4836902020a240e281c10e3e1c8451f875d0f321eec23281791f4a0eec29580970d1208dc3808249127528fe38f83b507120da4080816b05124954276884b147e1d843af879d0f7a3e941dd868904aa2914380854303760eb44ab4a4591c20eb44af4a3f86d204042328ea902f214ac29e8233145a4a0c501892f0c7228a2518c6b721e527be011892d03e200644f7813f142e0e8c93986e90dd6285c185898b130a288e0d8871d12f9285e185830d12d127be0118011125a043c0f881c3038a071c4f78a1706b60e24185830d12d20e841d183a5128222dc4c581230ab2212c856877105b62184857825d0e1d285e76b82d91da127be185892d143a21da0f8c0110032008c0b8816f125a043c4f7813f142e07c445b887702463b3450ec10312e507c6011801902e227bc09f81c3038228747978f191dfe3b6c17082a91ee63dc436881f0943b070c0e08a1d05463be416c8f12943b3b5416c8ecc942f008c4f7801102de24b4087834b10f6258c0808edb061e0f044c849ef869605c40e180190046071c4f7492d8022008c0e381c11259281e0e381c1248e258a500c16f0dd20e1493949fd8abe4c624fdc71f122527ce390871f14a127be17d89ed9f560bf24f4c985061e276a4f2c2891ecd186631189e5252e143c28d9283068218624f2c33d06924a0c28986188d8f1b1c48849df86123e9a32ac07300f6206a0bac17302ea009c32a936a939f273c7ed913702ae42da4e7c9cf1f92054487549cf829a052c7fd49c98d7e40e24e1c56307f24c1a4dfce8f154d26d62a9853309d64822283c6e50a6e1ed2226c53d020610bc1ea87630ec21f9c3f9844d0a0e127a472cd850e4636cc6c28b8b132a2b944728dad263a36944d8c76b133b1d7c62748e58abe1adc12888e493330e441c689071b7526564cc81b51b6606cc6c289ad133a336c1c687210e4626546dd8db91716209c2a5838507ee36740c686890d3214bc07d8da5117224946d6499d836a36cc0d98d8525121c846dd4999836636140da8db3016602d43918db901c61c841fb82431b7617043648646932b06d46d981b31b0a26b439087231b763a746dc498f87aa14d425349898a6a39c24c1c53507aa114a4bdc5950e2d25b600e801700251b0636386c10b1925962ae8939899e14442c04929861e23f245cd23f11720a02492c6b70d2622b448843cf8446006c1389271079e0922488c5650e25241e9448cda9203152c12183f710fe3d0247ec38f11d73a440ca48e59b4a1adc278841d0b0236742888545099e49fc57293111b22040c1f292c707aa13a487c48df8206293a466c55f0a861c5c2ca9296919314e40848fae9187049451148b98fe61db2456c66f0cd21632453cc1518961c7c62442dd85ba0b648d948a1a2620b6c88e48938e02143c28b871724e60272446d2d524fd22266218885982a1c8c62445b18d363b2a2ccc599062e0a342cd858f0b6121fe1c18585091e4a0c315858c8b2b178c94186110b290bae35c82ea90db176c8cd48698c2217942c640b987c202e422e482f8912153c25a47058aa645dc2bd46c98ad210dc33484748b9f012c2e783eb0b8e1c12009c0130d9119c600986708e4f004c393410b8026042a413c0131e6d1f960098eaa8f5f004c7c940078026001a3c4c0131d611e060098eac8c83004c320469780261a5a356c0131d1514ee009853a819b004c06646218026188204dc01301351a7e0098826813b004c04e442b802610aa313c0130c4d16c600985b089f7004c27d458980261622312c01326c5187e009936c8be7004c34f45d1802618922d5c0132325168e00992d68b3b004c97b459580264ada2c6c0130b55009e0098026829315940a445778086287228fcd7518da18746ab44c1802649142f9444780d6111c78b8e9f047a3d5a23cc06f04224cea236c5e104222402224cf850f79111e0358449088e3c92224c239046e3aba223c23b1d3110be081817a883f004c1d38223051a09b43c4817506863b9401389ef1e0d10161ff8478815b177402a86088157004c0559262814f004c05680a687bb20bc35640dfa4fa037a1e7c0130b8a10aa1abc00f261d09de13b835720ca110c82d4357888e112490d4277a46a41a42229220837b03540dd40df9bb613746f140a589ce32ba01ec1bd0b6e00f42c640318fe61f92012d2552639006e11182768027006c0528357120e39cc202801306ae006c51f4013804a004c1c2854b10420454018818c814b037c05283cf085e15fc2be83dd1cdd0f3e4d880a581be029400d8f6a879b040c9764313875a4a3a0ccc6bf134d03862af87128037006c0d688df079a037c23980c1079e11bc2b48a630e521dac3af916b036622841ab890701c23a94189402f873e0662010c3a51329006e301801b06ae241c7398595002600840f388291221008600d8375005e0f041a480df079a0084124402f8c0223f4370802e87a302cc12443cb86da306a189c35513050666189909081c30f4479c4069873a0a0202ec3790331016e06c82748037006c06f83cd07960464018c0df079a008607184728037037c2d1859d0b2a0f3400d83cf0aee11bc8b590231d1a) (ReplayFast.packedGroup 6 0x439415191d4822f00ac1d0839f074a0e8c1c48117077e24ec532898511c226cc1a2895e877f0efc01583a1073e0e941c486e50e0605b42a9886f131624f44db896106d60874439c2890e5e1dac961486f8e3a0efa381c3bf00560e941d1871d11cd0efe001802b07420e7c1d283a3071224cc52a88d71352255c1a2897c841b083459c41178d120fdc008801f00560cf43808547017e14ac011811707420e7c1d283a3071205d41df898b136e239c4b08a19115228cc1b3828902da087459c80a102121d7474984ec877f008c0088117077e22dc4b1897110ee02840b4933e877f1b9c1b383bf1196233c45d88b510ca2ce4241c289043a323a1dfc3670dce05b41df888f12a6267c501821d1e410efe0b683670dce07041df8943133621ec10e8b39014204243ae8fb720510efe0b683670dce0704144834510e6253c754810901421d748148f1520550d16144816d0dce3e14131c76b109505d6015839f074a0e8c49e891b1162247c497886f1d5205a64b3875c805700ac0ba832502d2000c37486eb121a06fe489871d120905d60158345078105a60158345090500ae00881c50032071c00f802b06f228041ad80290012186c38180be805705a401581c50032071c1df817482d300ac0b489370c0618041314169805605a40df437794b2187450742638022006404541bf838a00640e38175837e0d6a0b4c3730056098c0e181c70382039c001896f0c06181c0ba81690d9e1b6c7ba89ad06ee0dcc2d2859f0b2e004401185a913021ccc44e89f7021e040418584eb21d905d630186f314b105a60b4823d047645f20b4d0410472413a015c02b077e49144b7402b8022071400c81c706b60f040048175012e05a40b7817100220064192831b064222bc435890d11da00ac47b88f506da1b940f6821d07323d72131c02904c649ca42ad18723a608dc82a426392de0ddc1b9835d077e098c3448603130222743018a590a7e215437b426384c616942cb86030c8a260400880230382043c08090ef22160a94866496f921a0ddc435853f06e623d41df81ad037222bc48284650aa61d7492a92c312de23da4ddc3a306f249ca4bcc1c3038e4b4a4b7c1c30032008c0e3839f13da25ba44ad32f112925be0e181c71ec1231635289e48d4313748b9460b85123bf2048c71f14bd000e0da800312de000c0da888f020225ca001c1b5037206bc048888f036a06e40d78091000625cc4e281af119e28b41c781af0e3e14fc9b38a1f0032008c2ad84f10b02144451982eb0d6e182a048c00300460044087809110ee220443288a3071e14dc34688b90e3e2254454932f113902460e18019004602444b488b706c6313c1c7875d0ebe49543de86a112c604fc0918a17109642b40c883bb1316096c94489408d43000c4c282eb0e3e262a048c5970b52000c35083691d521d743af873924aa1e8c3de88c50d1a27a44ed88e1071e4c741dd8a4109e2024435f86e3063a2432048c8e1071e0da40b581c30032008c09f89b302460a243e28ecf215a064419d85d70122019a462c5970b52000c35080190046231409f90bd12f2048c4ef88be92f3000c4c889b3061e1c7c87889b711ca180c19348c58a723aa43b087f3247e1d7492a801100320bac46289db139622fc4f084f10d7e3b244ea91090dc6054c300831d01163f3a462c30f21e20c7416fc9fb1219000e51b84d709e213d416f88c50032167c201859700220fa40118115000601fc0da896f0b0d000e26b88c50032167c201859700220fa42d48023092204542a186e9038206d42be81b9035e05044b7858701ce039400180090a5210c44dd816b0a7227bc4bc8969116e12246278557024a1d7476787b693df14e41b48ea910221d8418782a50fe648fc4e549bb90ee225444088d310c925be081810710ed23164b789f1020e06e40d789bb118a234e1878f9e8f33049447e45878b0e1e6487f841521e91e66205840f21ed161e7e38fc5080e3f2216fca3709e20b7c0d788ce85bf287c4b984d70aae04940da81b9111e2714080892884c3121c24f41f182363b220d1c30712c6067c1bc8a16833f07c449682610b0e25a40cf92730dd61ba4469898a833f1e64130892d0b0e25a443b89ef0046004408783b113161b9c1d6894107160d8c0b581c3033e068c4b98103189e434c85890710eba0b7c7b648d38e3e26123ccc92d04c221dc4f780230022043c00c87988b0f24b4130887713de008c008810f03e2071400c81c70b0e0d6c1d18799827e22dc0918a1d2161161e2c386e9130a1bac511898a8b0f0064011813f116e048c780426184c221ac131c603113909860e281f1038e008c008892d021e27bc0808edf06b6070c869836902d60a2400c82630f32098409f90b1024604a417088e71462234a130c3890386434c76e83ad0762068c4b0907104c2096c39785868f331e641d183b113c11e6600c8023027e42c409188e7074a22fa131c10100460044496810f13de07140f881c71dbe0d6c1c481c321a607048618edd06d205ac1448a3f04c6291477e8aa70eba4954276884b119e070c52490d284c727bc0118011125a043c0808edd0382430c0e190d3038a07c40e38edf06b628fc1c4836902d60a243cc86890e0214ac2a184650eba495442c87a309da212c1318a4987460eb40d1894904c241c2131c3890386)) (q (ReplayFast.packedGroup 6 0x219633c904290b70dd45ef4855801e25b2216c42d08f1203e18b8e60833715640cd47ed932a2b922bbc5bf0aed10d631684348f4b0db478d424186ce090211fc36d047d0cae37487ec80bf0cac02f4789874e1e22356c5630d591c9e29d87268e070c2c3d2469f862e1a7a0efc5b903bd1bee1ca885a8deb0e0c5f6462187561882360c5650d821c5a36cc379074a1aaa369c2950d0d1aae4bd92c08d53158c762464586fa3e32277c1c320610efe1c183be890b02dc40741c7838a071c37583a506b5111e3748f7887a30e041e843f58646000a01ac035141a4b321ecc38f1efa174a1e6c30905123e921dfc637257d0ef62908467099504ae09589d4870f071c0e086a8868b0fe444642dfa2c2000a16ec1710dd226ea0d1c3630a7a05f2048c101137d00960e381c106f60b0a00fc02509e20244012855b068a00440e0801f000624b419e837b03460b7449d90cf142602fc93080a105be26cc186905507b608e481b42df8386071c35f82fc8347000c048892d067a009438f827914be180c48940918122068a16ec38f07220e2c4708a6505ba26ca0d1c0250ab600640118003062e06bc09f89388123009400183230d6e0b7a012c0250122157c1a28e89035e0e1c1de87170d46068c46d8a3b118628a21dec33d0006157c74481a30a7e004401181c703820444165868911b628ec514810311710e1e04890490006004401181c7038224b408882cb0da64aaa1bbc6d90da20b22012c02500050a8e24488c8804b2904048834505460dec08b88e106ee0e1c012875c870f284c29e8363038a07040bf809704910dde151837b038a070405b82488547024449d83771482006401182eb028a26cc186812905450dde13d8a5913fa257a151d12706462432048c09105462432048c71f14ca244c3018090868b228c44e8345035e21941c7871f1152223c95588950d46230a1a2c72311310ba62a992c2833f09ec1dd4009833e1b74004411782e2045a16ec3a90386071c09d83f4857f151c79f41a3871e0e2c45d41a184f60f6a0cfc00900560c8c18e8003034224844b4899113a20d9c14481a3117e069c440816b06aa1ce47a98949043a0e4c19d86e7033e27820d1c991051227440c7816d072a154c0dd92c30ed61db43d3885b0d460fdc4ed86e50e3a3e144ea89e1018625220d0c02b00120c8c00181a1037616942cf85970b520fdc0d187230547180c52c41a180120c8c00185a50b3e165c2d4819f0342068e301873283431c843018a5e833f1b5c128412b8e42297a08bc6eb076249ca031c3af038607141ec40138a963e22004c6070c06491401581c3038a0704072819f0012045c13883ad25c60ebc00181bb07ee27544f9809114c9002692286030c0e067c00c80e70012039401585a50b3e165c0e181c5002646bc8239093011e04ac8ea81a10c8a191c2a38701067a09c475286770006018a0d0c1c11d7224da031c5a50b2e191432383f70a8e0ba404c81ba802749143018607033e039401585a50b2e070c0e380130c8a191c1fb85470e023a9419e800304c60bec0dd8f750d7e1bd40d09306802749143018607033e00ac00880190046070400f80630346098c00981110591098e50b834483471b5492280e50c0616942cf81c3038e3dd44bc830107561f648514063a48a180c303819f01ca039c01589370c0e165c00883e90dc6181c30185a50b3e07140e381c108be018c1bb8247146e1bfc1fb81a3037623ec13388ef0dea428a0d1c2dd0345018e8f6917923be47a48f5841300c5067e07280e7005616942cb81c3002207140e381c10db61b3c131819f125a1a6c15f833d0c8a0fa413882fd08be045c151838706ee438c8bc91df23d247ac20986aa870f2484186891e854707048e88eb9239a473c2098926833f0064004802b0b4a167c2cb81c30022008c0e381c10006043c0dd82511ea6045c33b83870dd20fa40cf833d0df60bf415183bd05ba45bc8e891d31d7247348e783bf252a104c052848485bb285c16e43bf8e12475a1dec1c11236068c75c42a38046004408781c123aa0a8c0d1419f838a071c1ad83a9033e26b21c3c5a51ea600ac08b85970c8a0e1c49b8019001207140e381c11d72111c50b835b07520d164b182dd861e2642131c0e501ce00ac2d285970386071400c8023038e07040da81a704c60cf41c2837d04e20bf43228117027e0b744b1891f13220c3c75c426384c60ef41a28936877b00440118a10868b00ac2d2859703821914277837710aa260418789d484c700ac34d817593aa29643918a4a822f256c49b827b13a900ae015839f022e0cf4190817504c50b761a282dd1142449a16ec2e105ba46ba1a2d1d705ba44c2131c02b022e0e7c1d289b705360cf41908a0713661c744d481b71259045e1df802b0746045c457860311b5045e08b802b074a0e7c4db833d077a05d60d9819e822f045c01583a102ea245c1cf83a112862504373816d07460064011813f0246098c3b58ec884c70e7c1d0894306160a241b383890f361cbc15683bd224d05d6131875f00560e7c38180030ebe06cc0ba897d11323aa451241758ebe1b9c0b6802b071205d41a2906d12e50d162968345079a21da381c963133e3aa40d9887a84c71564015839f102a000c13189b31352267c4d6852d09ce4d842bd899b08f618044cb42a3a2f6) (q (ReplayFast.packedGroup 6 0x6d426b883710d3083c3c4c78910cd20f626b84f1147a06bc41b88dc904f21a444f480b8ab21eda1f2c3e507c6003497747a19016127a34bc6970e3e1e84278883d035e209a41ec6e707920f1c0b5853d084e1d740d787b70aaa23523d0c4d70f4220f4434910d035e22ca434c73314551e860da87a0907b20f444f81ab11b920f688688b3035621c234bc6e70ab21c7c34b84d7106e13c4510469782da135c1e483c70a6a1edc3f784f1106e1a5c5214031889600c424e48378aae189c95e931c904f06d443347e5835e23a23eac6a31de91f061b1830f106a11923d7c7ff0f811e863d088a4801306bc00447a18e6628ba004c0090c0223723c4c73311a11e062a185808e9f2f3c25a473387860f24393c5390e23040c7538c4e8d830a3447746ad8b521ff425a40098012150c356469f8ab20e7414084dd0e6506de14089cd189e225a004c711001213d434f81b70d82291c51088970abe0d442c0875d0a264954944895505d60e644d281230322030423a866314791b06372816d07920f1c2ab81250a9a28d4448853f0f6e1c3c3ae839505d61d3a2a6c55702da0f241e384dd0a0e1c9a0dbc6e50a8a06dc2c0854d0abe28d452389e30a6e04941c7870e80131c4427a869f0dca05b41e483c70ab21b040928a210a6e1edc3ae83510012225a360c559073a13d434f86e50d821c3a388c4f50d3e1b942ad85810a2214ac1fc930302361c441ce85590e1d1c4627a87110ab616041fc881b01821444981811b24fe151434f8a3511560d4435f875d137249541ca81908e23156c2c0859787f2206c288927f0a26252c334871101ca165c2de87f68e9f21f41a889a08e1f05b41e483c70a1a1dcc0ca469f89ea1a7c521855b0b02144428985410a8a28bc50a88a5020606e44ee838f03461d7442c894b24fe1b6432786a314ce1564387469f89ea20e42ab852b145e1374313869f0ff91cce3b687370c4d1c9e3fe86268db31adc93f46c18a5620e2356c4f510711aae1e483c5025e12d440187730ba512b62ab862710061dcc1c284ad07120a0234fc5570c4e200c3b9816d0b520cd4140469789ae0f0c1e4849d093e1a2408183f7112d190681088088c4f0f241e281250969128e25184f9094d060e0c18f9d022918962b488368c43177c239461f89e20c422f9c28d1eed174611186030fa916ae232892b13c916a61e383c90f6901de03b88228b4b31743908c528b074ab42c1459f80e2085c212933a840717dc0ea925103be080c1138695004512be1d283790a8e167a255c4af095644d22d1c1af17510ade06a82748553157415b4209841204040838afa84132b240818d4683a30aa441e81d08107082404142938b82184c011400380060a4a1a1c0030685167e00186aa8b33000c36c459780061b021e7c003079d165600188688b1b000c45645898006165229dc00310fd13ee001890089df000c49244ad8006233220fc0030b310fd6001841e814f000c05340ab800602aa1ecc00309590efe00187268217000c085432b80060caa1c3c003104d0b7e00187e485bb000c3d740078006001a131c0030f11071e0018780838b000c32041c380061a5a0e0c0030d5906fe001853a819b000c06641b18006188204dc003013505d6001869e813b000c04e412b8006189a08bc00309f50206001858880cb000c31240638006187a015c0030be500a600185d0804f000c2d540258006168a011c0030b19007e0018026803301949a940118c020fa2004c5451071000e0018011001207140e08023003209241c1860302e90066011801f000600440718603003204aa011c011038607042d483250101007e0088009038a07041e8400385be000c30180108007004400485a50b2e071401181c100060fd4928802524da1d3c3214011805223e400f8011004600ac48681af034e2284435811707060dfc47d873311ea0c9c131810f0202436a015c02911f2007c3788723111e2412014c01f00560b741ba890d022e06c40df401f803e00a447c802b077e2422014c1c70b3e071c43589051142242401483ab09dd00a600f83bf11da018c478827b06c622bc1c783b511ee00a43b592550ebe1eec92783bb01f60c1c1c340298ba600a20e3c8af003e07140e08a0107a223b40da88a1075e0eac48488f111ee208413d88f507b200a69978902803f243401488f9003e1c8c0da8904803f00a447c890d003e1c8c4824029921a07140e0802b06ea092c30d8029038e06e40df473391da23e413d8f5311e116a60e281c1270e00aa1c3c3870f41167e16f801e803300640118895037513be8d086b911f613ba1ecc35f07b104ae2d2859f0b2e16a409587329143244c3908904913b0d8c41a8c4e8ef702843bd84269133023c01a4841816a210244ad0350131223e0d5801e8fd3198c3f444bf897e14a2446c3ad088d0a4e1bc800681f30a4c07c45778aee062c2df81c10146177c212860915261c9a2eac07d0ba9042629c8109094122061c292da90f716ec2dc86fc8107010c041405180a2117a0f8c1f105fd0f3e3f282b486870e9c111827103f61ba41c183430b5605cc782434387061ba41d3822306864a941e7487787f24e0a437d0ed02963ff22c1c58320951e2618b8788877b146c1de482f89b220ba05cc549017110be29c842e85ef0d1c17b467d874e19f22eac06b0ba9) (ReplayFast.packedGroup 6 0x28e205cc549017106c60ed80090362294c2528a570e3e0a7a252c00903b61a5a0d8c00903b6226c374854b0362013c51384e913ea137451c80b982de10cc2b189c3017214a406780d3091a007a1e1c5d3135506c60d881db0012282c31388d9144e226c1e184530b52295a229c16d07920f1c373880a8787090c30d83f70d120f0c1e483c70fc21fbc22984a5012e03ec00946278012076c31347578f2626aa38dc56700ca0692365c12f0ba64af425d45758d461e120edc1db009e139c44841db809e076c2ba84eb09ce27ac32085510dce135c390854d035223441ce870f0236048c43b89a08c83139c2708a208a9b139c4e341db809e076c2738a3483b7013c0ed85a90a99173e1c28149000e018c30884fa8b5315a41fb86930d32163436787128a9b299c51784d90f110fae27384e1146a3e5451041db8e3a013c0ed84e711a206a438e85cf009e139c1078a2a83b71c8c2a986e50a6205b42d4876b0366278c27092c3139a46844c9404f809e190438e83eb0366013c32081db009e1904390854c8d3f0f0c1e4852d093d153634f80fb009e19042a886e707d6271c076816d0a991a7e365869f13ad1b2e1f5804f0c82154437383c3104241e401b8721138e25ac0838ee101d91a7e3208721009d190602783eb001206cc4e981a711b215640b686e707860f241e38a270e3e294c1fb8a4d0d1241e40d886408be31d5c0b1444b8d961c6c23384d4836f152c0db404f87d6013c22585f10d3e1fd44e68ca114791fd67ca88788d3f1a7c3c4ca43265e296a356c69714711a7e004869f0e4628e234fc0090e461a5e9978a4c8be3013c0048a5707d6112c53381b30b9f1c8c4f145c381f63e32225c44b0486170c50d863514c1170e1c2844b0b3228243ed8a3c8b330fdc2cc82428897112c12183f714c228f42ccc5c109dd112e21d800907860f241e3824307ee018c30d81b10d12170c24e87f50fce112c2cc8a39095e295a2e1ca21095e28d22ccc47b0b32074c5234599895e17c44ff44af8cba05221f5c04f112e002444d83c9078e12bc45283eb111614bc2cc88831f2a22ac3c486ad0dce154428687731f52212c43e45998012226c39088ab265e227a257c00911361c8c38e88831156328444f43eb87d6220c9b0889e87d7002444d8721070e22aa0d8c0090362289c29a8a0a836314b42978a0481db0f0c1e483c70a5a1e82027c04f024a06c4094811b01d906c60d8804f024a0faa194ca2f0e3a28d2027c1b10652013a02fc05f05cd0ca6194889107d7069c4684329878a0f242a784b510061dcc0b68837032a0cd434b852f0a623b244e38a35140a28bc2b484ae836f15a42cc404f8012226c004804f034e2362027c009106e06da01bc3850a96173c009804f006e0fac2e18880836306c4004832911b2189e0d3889a8be70c5c2f9454d834e23020d8c1b10aaa0ca41e483c50a9a1fec88784b50d4a046c31380ed034e1c8446040ed90ce21f42b580d701d9189e1da81b30d59153629683c307921fbc24e86890e421c7435683f711c606b44ee41db8e4227720d8c329036222ac1948867041e227a0d8c0090362076c3138a5711d21c8c2a646278c4e002446c872311ba32844604627895a1c8c10781a913ad12b6004820f1499076e53388e30012294c29683c307920f1412886a3221e1ff43f8849f01f6041c4c38a5b0136076c48741b1895a06c40d388e88a9b06a44f141b18a5a153c1e183c9078a0fdc1218ea30d12170424e87ef0ff612d409481b1117912b60048a571d462362194c00907920f1c0b688370aae049431388030e6e1dcc0ca8335101214b414fc89b036f06cc4e94009837200220d5c11b053d002643f8871036e273400489bd09b60f0c1e481ab110605ac29c8103093e1fbc3fc92550ece12b44f18351079605f44ee89230652150c37a8281118112b61e483c70dce15543db41ab90fe21c40db89cd001226f426d81ab11821a7c2a689e3095a277243fc1b9036e271a018c61b0d1200c2438c4f1037206dc43889e310f34cbc4eb4871836e06e41e483c70dce10744e089d7036a06bc4418789118214f42ac87b70eba109c491910d13ba0d444e3486b829e3f122b0caa70a7e15823c4c16b02da1ab644181ad10cd1a5e1e483c50d5906de0da81b70d2e1e24445873314091e2634b81b50a821e2430f883d906e2884399886a8f131a5c0d781b50f111a5e0db8697001215044f384e914091a5e34b855b09ae160234bc4d7036e002420e8696904f19ec34981168d2f279c2718a08836f06d40db800913f228ac2748826836f06dc99781b70d2e00243f2c55f0cc64aac153858122d617a499441b7835e20f43738391036e1f94468855902da0f241e381b5112214f43db870f0eba053c0d147e58fca002443c855910e213a4443487989d2231a438c36302d614d437383c9078e1edc3ae8c1a836f06dc0da8826836f20f40db88d110e206d444848718ab205b437383c9078e14f43db875d084e24c4886871f145d06de41e87e50a6a0f241e186e7078e1e240b685590f6e1fbc24e8689093e1ed43b5875d07221a5c38783b50e66048c0db810710fa21e435f83170dc520f651a87e511561ccc00484e913fd1f962a288390d2f13c434b883d148e135c41b87e490d720dc44b483d836a13c426b883d14421ccc44b483d907a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206a07cc13501f11b4e36286d2923f1bcc722491b89ce2c5248bce130e3a38520f1c5110a1e078a1ebc3d71c89244e8888fed02ba056c7e040eb8b1e03aa487c4e71bfd24361d0822306ea49ec46e8a8b0c85242635f859c901b203412649058c26149a481c1d50e9a49b2480cb4711f31c745a248f789ce13ac701871d1c0123d65b5871d16d123c6688871d1a2523be67e871d19f523b68c2928c91d3440480a814b22b5239e30b867691c7046c01748e18a22167484484ca91bb093c2e28248844f001433b8461044d236e0fd813d0fa523261b5836915ed139629984e525b922a66f988d715f214fc4548de125ce1d7c34688c9102a13fc2bd48d9851204047c048d79a8a1c746a148d59baa1c746eb48d189d61c12467c4e70b8d0f1613c834702921adc1e248cb91961c843918e5a919b19bc36348cb9be21c746f743c5891e0f1419748c795ea37741a88dee9183378457c83511be522fe2738ddc917b35fc6be83d51af522d634d88b51ef522ee33d88b78bde04aa45aced3258d22ce98892c6916318f4123465b88c2196a457d259163122b660d8d64915714cc2968aee915337846a28ea915f122966bc8e491d522cb2451cdc115d63aa469b488d84462232450c48f113f416434985ef077d226e38e8dde912f05cc74a47b18612182a16cd1c705b24802113c227049d1b0696a84d4889715942254671827a04d400f463f8e4638c22cdc2990b364d22316c3170d81167628887b088c318fc3168022823b117408e846085671f1c338406b80d60aca04ac39107364d2a032c13900ca167404a48958bea17f401144d187fe1aec268489189d6139c701488f861a0c3c69a488b89161a1a43fc52d10fd221e54981db11071aec32f8404910314b42978baa90ff14bc7104877973a1c745cd472d8cca1cb23c8cbcb0edf1c745e44115802e003408a418382de088c0c180f1088d1ad62738e38879b041c1e64269871a048c02f81910ede495435187910f7609a438946af802e100a2e8c3830c6e174482c46198cca186498c850f01861ad4357887700563caa43ec6630eca4aac0e98619067a1abc04e802b1f7121e6247809c90ef027497948718a5a14bc70c48698a960cba0e2c6af0389219e0838162907b03dc742463d8c7a18ac01148379bca1c8472842a781820a9a196c391065909a6327826880bf0e3c186812303221dbc3b692550f221e9c3dd805e807b1bb49524009801200f2405c22505bd202638f8e508feb1c7c71447e186ea3d0a3c4c101020635723abc6950d3a06fa399c4e9089909862198fe50a520f4c130470f872a1b2e09186ad82064da2355c30f17e10cb61c68d1884d30cb4134469f8e46379234bcd6906aa2c7232ec71d1641190638e87231bd1189e6f387211ca5171e09187048b2f1c7472745718ed61db439787a71f1d153630e877a8977123c066449389ce4822066c56901990fae30d82c5039209121e4cf872585033638b86af0199051607a807902890f1e3008822865f074c29d4329a5561abc0e981db8bf20efa0e1c3411e8503b606b82ba809f0e0c06e83e32416171c37f4009865e03b40048329009e0024299816b07920f1c0e186e70aa21edc3f784e70925070e076832f009e299c0e187f90ece0d420e1c32f01da299c372804f0386040c0ed41c38012013c2b8849281db070c19780ed0ec21d9c3f9854d146a00241f584ba8a9b013c004853302d60f241e386e70aa21432076c1c3009e002429980ed14564d845028427126220a4232897481db0cbc0278ea901da26341238ea50a8e286c213893f0c6e298225dc04f0012124e081869e81db0024273804f001215440b586e701d9070e19781c30012278c3738551009e00240b589c7092603b608180ec8927153400443c589de432c2c6432f865e124c0e1820f265e328495589cd11821a8c313432f8926070c02780090a6605ac1e483c5078e275c7ca8a3d0a9e165c351812909761ff43af87b514560cbc60d46278012153c1e483c50d95165e0e1903d13ad124e3c984928ac317e436980228927070c4c98ca1135d051e35c8e890a32124c0a392a90cba195c0158f2b0045124e14a84928387002439081c2895b165c38044a58dd23a94123837f0d361444287862f0c46224c04e83470d0e1c4c32e802a8387070c25281c30012013c0bb8a351456190441e8868894b28d40a486631455114e35d86b10045070e004804f09ce1cca004c04f0012070c4e98a270e6613a44fa86011499070e00481c3144d00be35f802e83b7013c0b583c9078e15820e1c04f001214e40e18a570dce076c3ae81ad11b215641ce83510e1e294c0918fa91355076e00481c314ae114c0ed41c380121d5c00481c3147212b446c8557144e1374355429f9f6a1d920e1c6b70aca002438b8911068e0cf41d283af13a625640e18009053e294c38085110a8e1a1c50586ff009e002414f8a530c361dec49a863d0b19070e0048a27009e1adc2b28717074a274c8d089ab12220a7c529868913be070c4bf43c38cae186214fc4ad0012236414f85570d590a7e004829f13a60e3c027853f0dca1c3c3c98a4d13564cbc0978a38853f013c29f86e502d600241e483c71f2a28e40d688d90aae1ed43b580091f2a28e43c983c283b706b446c41b1909e0b42027c00903b6013c51381b109ba) (ReplayFast.packedGroup 6 0x113c1b584d709d6139c6ff84ef087249fa227c52f0a5a38721b5c5530e0a15ec09188150fda26746d241a18ade06848d0838d17162edc186844f0f7a0f141b58b56889f1d7c3cd8c4f15020fdc4108689079a2de21b5c361033d047e004811f22ea0dac9a788d510ee113c273856191363782227c3990e0a15ec0918813102a206492a87f10fbe065c060844e8a2f362438e8d86889f232c2b1811b089e1c746c38ddf0d7e148c6e483d508361a2425386590cbe113446b849d820e127c24385608837046c24e84a3090e052c26a83ed0835113e46585631be636246f086bf0a46372c1ea844f094e113446b868d020e128a253c6bf0a4e061c20284370ac1113e1ea8689093a121c36d84ce86d7047c8ba800906d609e41c481492342113c09187050cc622fa227cd870cc623921b5d32f1731047e08f8553094e145c1b58dd325663734273857b1026205492a875f0e5203044298d3906aa2bb41fb80630cbe249a1b5c11f094e145c1cc844f07ee090c34486990d26186c1b588bf0c024d421b5c1770a5e154c382857b0236048c409881524aa1f8c3f8872901820dac03181bf0b331aec202436b9bba1fb44c4836b1b8d145e1cc85531bae14bc28b83f704863784344861b09ce1c142bd811b024620546c487e30fe21afc4c485231b95145e2b18af9241e154c38292090236048c6a28d8906fe1a6c752828d062e1afc288851705fe4b8c76987d30baa13522c4c56307f21f4496a858909a914162138c8c894f047c1cc91a12566129c6be88cf1b99129e1cc859904f20cf48d084a70a221c04277c69909dd129e49785530e0a15ec09188150ebe0f144a7411f80122e4c2978451269e2e645ca84e70af620543af87f1023e124e3008b9088a300240a4917f0486176c2e7444f801245fa225c4271d5224d208fcb9507aa112c5b6811f020e0fdc34484a6889720a44108b4c86d70fe40f9844a8657186c73642d38ade068633183c30aca24440d0903285174b0c6be41a18d8e0cf419581ba823f29d42328b6c8013002406b82bb24b2047c9a187210e4638d4692852f0342330c13d893b129106860049259023e1c843918e350a5e035c15d8dbd061a4d0c465847f1282250c3008d7909fe140c2828e1706be0a24724810707aa127c3f787f909da1d9c39d821b114a0aac0e483d0823f002492c89370012496446a917501ae0aec1b581a10e3a047c0d38af8823f36241c98c8d0c3a0dbc10e86e502d6109c050875d0ec61d7c42b811f09da1e3c3f3881505360a2c1228451089e1404169857a83430dac0049259034e06821b5c00922ea496446580d70576180423f88d709261c746c48dcb09d6378445480b306d5124e6f98dc90aa213ac2bd88150ebe0d540d38af6843f0ec406b821e88ff035c549844d08e60ffc0ed444d952608862fc81be843f198c7508624834337546f98af71bbe322c2a88108824f2a4c0ed40098012496409387211a12348c45085a51a26139c68980d7034e2b0c42980a10206044c226910109e633f2093d25900121c841c680d7034e0aec10f81a110fe214c089888f04420edc09390de876f0d8c41a88ac8443044c390838d076e09ec55a8c7d195e0294638816b115a040c28182890eba41d412b84ec83430e345958dbb198238cc18681a0843f069c06b838311422cac7238e3310fe139c6278103127e1d8427f87f3093e12841ea86891c2a24843804127915e041c56b40098012338c92c8cef0aa233ac4508ce518a604240d38ab8821314bc49940098012035c0d382bb24b2049c42992b30226087c0848dd71a7237342a88492843f2a9457c8ad9158e2bbc10e86e70aa20e6c1b38289020e139c773847f0af504260b589530eba1d7c40a821f0dce15441cd857b09ce320c6bf81091a75087e6468de1023e02842818914841b1b9c1cd821d0419049e6e9852f15ea3224213875f1be220542a888bf0af5047e0b58d89191a35141c98109843a0db478f4009834e035c15d92591142374c9598af51b0a05ac1c988bf12aa3504185920906aa0a2408083691eb613fc28185510eba1d842768de10fe6087c11091cb0212127c093811f0d160f540048dcb0b9a239a4aac24715263a9431e83ff1035254e213846518c1253e99b8ad892770f6c3e0830d127525063908723128625044a4c1a7165925062bd87230e4225024a1c4e71c91250640a875f189e392249dcd790c5a36f2052c0a5127632ba49fc52f127a416441486010d1222442bd88150ebe1fc449f8363115924fe58c8ad71606041c7a648ad88ca22b249ecb2b253e391a49dc57b1002313a49bcced0e3a33ba49accc51052314a499c0a1122924c60818d3a925f135c36c935090a7091c5498ea50c5e1bde0df8f5486d70dac144830b07261a34083892f055e086c10e879d191a214c1c0906b0ded24be372868d06160a240838508841b0db40b58289041924b6549869d004524ae8cf92930cbe11ca2cad2ff0b29249e34986990381092e1d0822306ea2764125916506b508168cf9303233e0812473c3f903e60fe42b187d112424b5447349258c22176c33c86768b374b0c66f44398a221c020ebc00f03ae166a032c0c702661c6c21c8064924716e478146d38ac64c0c26783ff0d8a0efa366c48b0da5112e2b1892108e611c496a84d508961b34473492187f2)) (q (ReplayFast.packedGroup 6 0x2ec2d3c60318590cae1cf86bf0b4d02ee2e3871d001202ec0d981ad1152181c36c805d068e3ea41928551065611ec57f8dff174a3644081884b0efa1dac6a5875f0d36109c2318c9686573ea42a8857b1026205492a875f0fc61fc4195884b150200c496c8b7903aa39ea454c1ad03660e6c5948bc91152181c70948a988f622944da81231aea1f746dc48a588f6234205dc5c70aa21c1c00480bb114a13cc0d681b307f2078c7d488a90af22d0c169875d115e2c5456988bba41a1fb2457c46517e922a608988a909ce30d2454c3dd2201229600480bb0b8e06b445246c78d8e22c2452c6d91f52229423d8c22914b15442bd8813102a49543af87e30fe20cac4258b4286571fb46d28d9108ca040c1ea8d31093e0cac12341f18eba13b492a828703e102ee05d85c7801206cc00488a50ed20e6c2a881ad1f52180445086031152171c23d857914ee0824564877d15b5171e4578a7115922b1427585c6915f29ac54683dd183a1df2454c16b0736154437388af043a109c1b6875d24aa13b4454847b11762dbc4258d2891770a245fe48a9884e1d7c40a857b115204242758d46915f15445e888a908f62f4a454cc1d25b11da63018768914b00240d680090736139444dc5510e3a1c1c30088f711362a0c5ac8ba7177211ec084489b8aa2226c443847b0af61c1440a81230ebe2b9c2138c7a91370e7c35f831b0fba3d0c19f82ff02363b24382876b08f61d7c5808e011d523532443cb0119323b8c6c944e58aa21c7438387e10c0223dc32f888715062e9c5bd8bb908f61392443c551110e11ec6c98d4d04121df232fca9303b722ec32f81da910f1544382857b0236048c4098ae724aa4b643948d330182221a44ac39b0dce41b2447c46518c9220e0d68bae83570c6c7a186bf035521fe0d68bb290b306cc595485383662b0a41ac427150520660d98a848fef179c3a847df956e109c628476986f21a6c123882925e20c841a38e788e771a4c011471189d6139c67946d989d6243a363c3ff0d761352361c7ed084e31e2360cae9084e31f2345c47b1c2919662738e468bab2d242138a6e86d72d6c2138a8480632d5c2138a8080130dac01880090e421c8c2ea8e308c4b13ac95745d5a65e38d22e8c30d23950026018836b00124cbc2d2c7210b2b180c61741d7801a075a101c32304050dae21d836a8b1300142ca42bd86d22362035c2bd00d515de27986d8889b0e5c226450191964aea27dc35f119112b641485d0883f0e9c20f44a7842a15da228c30923f1113609488c48897018c27d43f586f60fd21e2c5570ed100261b58031001215e43908e33078a46842779259194636741fb8baf06c20c340918b0b076f472c70e436b8a5e002423d80310ade1c84391844b089a4cbc67e8e1706d60edc09081ba876f4cbc6a7830f071a069c4508b03193609ec1db444d99f23854709838d078a46842778c971b220fdc13d830d07b62bfa225c6010062114400483fd089613cc1fc87210ae6232c5e581e3089a00dc6bb80c116561b0c1aa449d84f61f02228c4f30c02496406b844d8fa2239c2f1834488970e341c8838f16d5106e1c58998806300c420d8dd3265e235220dc009083600c423d8dc91b8e4cbc38e8dca8837180401888cb07fb158c1fc84f31f2e1adc98b894b0cd22252169c39d05a50ef60809368823f158c3604031823e0484018917e86d72a4c1238ea50c5e00ac28981bf1cb90b4e1fc856324aa21640cb81950182046c3e892d50c9e247426a420d8182046c49085888063047c018820d19c6375c1cd86e71142320410e88a11902373406b81a70576214c5768d7d1a7205ac1e5836d1eb9083608f8031001211ec45080d7034e0aec429860119c237046e58d7b15d631fc1068d36823f374c0188009023e15bc23d8dc7037600de27983f7006e1fdc36780e50689078e1238ea503c64c148b541a1834e2bd208fcdd30ace11ec6e380d707f2239c3e884710bc613cc1de4031a4b20b4c0048279067a374c23d8dc709de13cc25640098062047c3908723001234949978d208013047c3908031001211445b58d091a46154c2978d1309ce15ec40a875f189e2b0c090c5ef00c5047e018800919c62d7c08f8ced0e3a33bc9978cea823f154c297811f19de0e746758ce509ce1c142bd811b02462054669875f0fc61fc42258ab907ee090c03186890c36262467084f307fa4e0a08fd1a119a60e54091870509ce3392018c009023e1c843918031024238d45e689430e461c842a9852f11960e34382857b0246204c40a88191b7a49543f887df032e0304724811b0d7e148c70b856307aa106c34484a70cb2197c226849d1af10486018838d0e46048499791a11c6236e429781230e0a059e2738e4482434cbc5e440318e420684018812102ce18044484167834200c4090887f0aa60e34382857b0236204c92a8197018245fc4418062824338cc2978553071a391c49e84e70a960fdc12187050af63a94344861b0242205440b881d1aee1e6c3f187f10eb21f0c187835f020e26241dd84a30562059c13d812c80632ecc5e5852f1776139c1b5857b0a0213fc2d28711150a0fdc01882428b4b0f54227c60117510dae1c68815103a1d7c3e18c4f150a20844038b7d16b60c3c1af819e83430684997836a88733da4961436b84f20cf435b91a1071a) (q (ReplayFast.packedGroup 6 0x2cb456b8fa925022c649068ae88fbf154c1d092f11f2a14bc3ef84ad1f52017435d875d24aa4b0c60447df8aa60e849788f951af20d543ae9255258636f435f831b1e860cfc17e81f51899139600483a125e20834297839d09ca1f7c7d4805d115e2b1409188a50c022b22457c39d0a5e2a3409188a51136180457d489b8aa607c23efc55307424bc456a87df15ce07c458b47df8a5e1afc18d8f43067e0bfc08d88a50b8f180458044e5873a154c00483a125e213941bc84ad1f5201745ef83070fbe226c42581230ed61d7c2138c6709ce171a44dc009095a317c696810908f6180469447df86aa1d7492a872901821f7a42dc813102a49543af92c308ca109c62f44e5873a14bc44d852f073a139242cc465084e31ba429c75f0d8d1f7e33381e08e67048c1ca85c68d8f11942138b4a841b00241d08f95041a1c745e592f11aee2cac2a983550eba49549618dbb0636216c66092c51c8d0836004871d1f2a14bc1068a8509062ba40918395114a233a106c71d0b663e543638b7d041a239c5ad46c78b663e542978553041a1aec3ae925509064b0c63e8d35258a36a235dc465084e31c2345c123072a0ef22eac813102a49543af92c308ca34d2241c3a11e860d0499a420d874202ee1119334801300247ca80bb00120834684871d0aa2341c682876919fe33242738cff035a3ea45b1920d19ad083605d80090906175469181b3041a06b45b3420d957e343c2738551041a316408483cb08f61d741698cf8841b343c1068fa9199a483466d45d58012120c05d87690baa334468984e7035a3ea45b58cdf0aa648322eac00909061da405d8601114206b47d481b30e22154429785d50af611ec5b08cd504121df466345d59026205492a875f0fbe212c2ea44838176120c2cdcd2309d71c746904483817600242cd88530a5e180467e847b09d6120c0d688f48b37002405d871d0b3606cc560459b8aa21c7400480bb0a5e166c3008c5b22d223bc213847b26e1166e38e852f035a1f8447a8cdd073a048c452860111dd120e2a9857b25b2204c66892550fba166a05dc0bb001206cc93b41e383da109c66140bb80123e540f180bb090638ca26ac12311d5120e05d848303c6135400481ad1766154c3b48e21115e48346ad44d589d618046fc41e380123e5439980bb0012078c42c420d9d4a143c288832115260de445892f10d760d1c45a85df09a9078e00484830e6602ec1cc89111042078c10692810e0a046c091802f121d083632c820c83c71a2c27983f903c508361cc83790e0a046c091802f1d4a143c2888a9307321b1c10649118e66120c05d8009122224741cc89150e0a06cc94049158246245248ec68b006e2caa488cfa90873154c44884e71b5210e46b248918aa635dc6dd81010ef91cce0048f950012120c0d680bb0c0222844488bbb17522d6c23d81b3150a028439948918732154c4488fa911421da41bc8911122a048c4528d4f241a380a48acfa9121d24462a9820d2586048c3b588a50ebe0d546a7490f83662ba2106c1770aa631f43608da90eba042492a847b032e06541068d9490ff06fc33d45c7820623aa241c0bb0012171c2418f951c65120e2e380bb0012328471a81b3161e21fc1cc85530906367c961876b0ebe197a241c39f0d7e0c6c7a187dd067e120c6ad465f86a238822e3c0bb00123e542e3865f10b306b45e5465f80123e542e380bb0cbe396c1cc855302da330410e81b31656109c40c875d1aee49543ee92c31b7520661b7861d0dca109c050875d0ec6215c276878f1d75197e1cc8f951cb60dd47a185531b764b0c091876b0ebe213c32f832125e20d1c1a481b3049e2caa32fcd7708ca21622e3c5c700123e5405d865f103208744878321036606b45e68a8506d618741b780a10ec6215c3c78689048a072416b490f9f2a243c0d68bcc921f3e5440c81b3035a23de5be8a8511cf4b145dd4819835a2d6a32fcf95035a2f3432f881891b30d445dd48198fc206b47ca8b7d10322e3c144830b1dfa2eea2e3c00901760e642a98f950b8e236496181230ed622943af84270c0206cc58148d98732171c46c822f0aa63e543008d9508f613ac2bd88150ebe06cc36048d98aa63e541cf86bf06363d0c0d9833f05fe046c0ca88a50ed61d7c468c427119f180458145c787323e542e38cc30fc236f409188c5914a1b663008e168b8f0e642a98f950b8e231432f86d8849f0dc49b481ed01f6025c1638f51049d231663e8123114a220e3008c9a8db30e647ca81b30db2048c45288831606181c54e48838aa64b0c3b5875f0732048c45283550c02353a36ccd3515d218046ca862588f626d22e3cf95073e1f8435f831b1e861f740d9833f18e22ad4241c2ff0202046c9b441f189ce483205dc0bb0736154438e8009090638c470e84e70b8e328c10e81f11b3a220c70e884b241a1dac6ab875f10420f2c58541f18dce0e7c0d686bf06362ebc0d9816d16160db40f883ca8b8f38740d68fa9175e36749068d571cf607546154483817600242e3860111421da47d481ad07361b9c0d9862517562e0c5b88b5114f2041c1b3848325a1189631288a10ed23ea42a886d9118a2326565920d15b9231631288a10ed2154408188af10961df43b58c650ebe0f2a457cfa91153180c5ff46d982da32746cb8d51109622543b545c78e3a) (ReplayFast.packedGroup 6 0x1224081875d0ec2162c3db48778ede37cc2b7857b102a1d7c55380fb1e4e172a433c76f09c21a242b088c10912237a3e4c4e110164b623c4c0450ac1032e004803d035a216c9aa81a70ede1c74270852f019615ec23d87888197205420f856080d70dec0b883a9062e0a348c58ed3058a1f243e3806b0102032a42dc6411bcd1b46094809088b704a42d5403d91420024297803d08b61b440d987d11be60494429c39d114a1e263008dc88da306cc6f3445b807a00242b7845b037614bc3f086d1179a36f4092839511891b4600493250fc2070c0a184e10a5e1e245b48b8d15060e6c35281290b562dec19086d108f61f8e3008ba68da315ec8af915b102a1b443af831912011e263f0852f024a0e7445287890d4a230c3008e008f1301a43b58ae7083e369a22dc52f1bce394c5e087e1073a02ee6d78123114a1804704403d80121c7401e878903661f4422d8389073202ec677445b8e3a049429788a508b51e260d98de8807b1c74992852f0f1213843f181c30ede1f44092803d101711ec22d47e38e3a1e242b781bb09c21c74992852f0fc615ec23d880b089d02461858090901711ec3f081250f961dac3af884f119e0dd42978371115a4bc4190834706920e24127403d8e0a4b641ca8d45007a36221c0c57b0e0a0e041ca8ae88fc71f84409881524aa1d7c3e588d915091f2e961927505011e269928de916422f0c3f08db1072a1a060919369020638f214fc3850a960a7c94192ab0d0217740154315862a462a3a6c3b522fd16b62d68e448cc31e245678107162117ce29788130452495453e82e915c117ae1bd86eb0d36091c247862b1125175608d80d70131110666883551585032e40580ca83c3025c22081e08ba317ac18b861525321d322c5c7f30879154634d85f2883f1fc43af84e10a5e1224081842f26be110424f43f589c23cea18cc1d512060c641644381902a1d7c23285d516f90d666dd85d317950ade32782b68457193c7aa4229902a216c429417585fe0bf430185ef0ea100f60ba835907e9002601e80090aa2126411487210e4638d40908e3284530e0401e8009093223542a881211ba5043635f83a702de0df418b841f051a2a4c28288db0456008c09a82630b92043400f82c5045201aa2a8c03d001212642a88721161e0d8c71084e7189e1d7492a858b17660eb406a82bb1cca367c08d85d08b17154c961924d1b3e046c35f89a7185d1546004803d0702374c330917f070306b41c0803d1f2a38cc01e800907420e042a8871d25e238c45d78d571f5238740f88d9c83870e8499a81c303050e06004818300123ea43f0838083432c1427388c8827329e42328b70826711941e58d5080cb223c554403d82721f8c3e58009093215bc01e820d0af211ec1d680d5034e0aec732811b00ca07d40998721034236146e38ddd06da472c490830b1d4a3502106d2590a0104e63f187cb007a00241d6856f01aa0aec73281a702364a24280806503ea219c099c20d1be101961d680d51cca04e409982bb0446009c03283832516162a433c7210aa22bd40848ddc8fc706b401e47df8fbe32343918cc28fbf1c8438e8c8a8f9700f4004866181aa0aec0c14599832600aa17bc30b10cd04ee09d8198841b391c32c8b2b1b760d842e841d79cca04cc09c8027057605c41c184470492075c03241f599821c8464441ab8ede1c8c59641938cc23ad2031c1f526420bf408d819305ed00f600484990fbe05dc0d5852f001215bc031803d0fae14042a983f70d3208343908659123a15ea01ec7df001200f40c1c6670c06045a031c7df03560024409881524aa018c3eb85532586060c390924d132a046c293c6bf134e312a0c1c553258626542b785010486186c1fb86930d321a243f887e302ee00240c184950c8e0a4c3088527123a1662293c7290182149a2ccc8770c0e3062031c7df0356018c09087d080c7204c92a80090ade154c96187cb071e1c84391924d032e046c06088af1b7a018c3308598915f04844e485ca8f97204c92a85532586002440a87f1007a362438e8d8710420fdc6bf8d270d12139c0838601117a128a01ec03d02420e062b18667245219ec21b85f90c9509b61c08223016623720f0d2110025045e06c81e0807b0e9c0b78381044602cc93888dd007a04ac08b87ca83070e1437483a702de02cc1368183002521de6f089891b951f7e0d5917e8faf2e643908bca8fa321dc39087231799083629788bf0af611ec6e3856309e608341fc8f97038d1dbe57b871d15f1141618b87d687eb0c5c1fa44838a0a2be221cc427191a313c65740a5991a029455a41ab836606aa106c0d90fa106ae00483a1041a3e5424181ab087201745a144398ede2f320d5c3a125e206ac5948fa90871139656b920d163110e62a98ad3123622ec58a41ab87424bc47ca852f03560de47d4805d07820c1c21c8553073a12b46b08d3109ce135608184d4895b154c1aa875d24aa4b0c60241ab87423e5472d855325e235d41aa875d24aa4b0c76481ab1b71120e00483a1041a13942418a8300ba29aa241c4e500120e849788f95041a120c7d4805d168e14bc00484ad0d8e1d7459986e7001205ac1b487df1669120e0b583a125e23e545e68b7b0dce0da41aa875d09062e343efc397051213b410d933489cb00241d092f11f2a08342a984e50fbe)))) (q (q (ReplayFast.packedGroup 6 0xa643eb8bcb15021f845db8b8b0912107c09486a50ffa12da14cc0090a5e00f400d827f053237c457a80691bba107c3b54299801214bc00d827f024a093c992829916561f847238dbb06b2040c86483950ed623ac45c8d770ebe0c1c344831918950eae0808e8e853304941ce87e105322c543f6835b8d4a315214cc0690ee221843b687370ed60e74092852f083e4d9c6d28d610d4a3acc75284b90c9e0fb48b5427f849e4c9441b8bbf1ca22c743f0839d1c7236b408182e9241a048c475876b1ad20c1c3af869b063230f2127c4e10d69092e2978a81176e107c9a2401b8ade14040d98791001205fc992801b049607cc12783591db23302125c7910ade14043ee824a849f1c740348ed9197d092e09284e1049611ec48b860701fd092e297857b0e0a20541ce875f0d762caa00dc791001205fc2b78501264a1f8400d81f30ade1404978838905021dac427875f06920d1c1908375024a14bc1278e5b083e391200dc7910ade140400d83ab03e72cac38e8b2880370dd41d080d90446006c486827f1e6619b433980af271e4d2448581f3002e0d6c12582990b26190a1d5c4e10a5e2244275871d232a35d21c0c70507123d0c9788705073a0e020bfc5971ca100f601e820f02fd08a61ba8e3682ff002401e817f075608a4270854f036614bc082817b0eca4aac27283890d460fb425c88030e6e1dcc40b82810af611ec249418d82160632114c1b30eee36040d98b97024614bc1ca88a504510eae004803d02fe06cc1d58777036605ec270854f0eca4aac1c486a309ca0fb425c88030ee61eac1408b6d13ca2dfa272d2ab0cc615a492485f901390eae5cb8d3d0aa61ddc6c087eb079105fe01e856f194206ea0bdc129024a2dfa0bac5530d15041614683ab0d720c5c0618174819704a435288f2807b032c0d380cb007a00240d9817b1042216c3e8812502da13843ef93250a5e05fc2728df31b121b941b783950ba61c14452876b0eda1dc43f887590e6e060c677821d0676158424488c3105e1ed435382d5087a059408292e089cb1c741ce8d870d4a230c2b0417f9042216c3e8837d062e15840bf8df31016049427093250a5e15ec3828813102a0e241cc87fb109e33bc47982d10d461a2484892a3231607ec98042f78d4a230a0bdc0cb024205ea152c399117109163018b3682f7002401e80cb036605ec3ef87d111ae05fc6f9861d0f1105fe092852f0e3a214a0bdc6031821037e10e8508819700f4004817b035a4d540bf80df048a3a940f180ca84571fcc0f840cb81962be45778ad90d4a04a4479873710be08aa065c2a5090636246f0875d02521fec41780d701950a96270852f0dce0a9442e87fd102a15ec17b84270eba1d843f981f11afe08ae75980d704550bde6398c830d4a04a413742a58ebe107c2138c82848b037c004803d02f606b49aa82450c062a3a122c4e10a5e254c3af88150af61d843f9875d0c06303c0f886e71831037e004803d02f606b45788c85084e1d7c40a935501be11ec114c6011b85037e297856f01be15ea0bfd3550a5e1f7c3b7885b01420db4270817f0eba1d843af87f3102a15ec1228df30dca08a2122c7df09c214bc050836d02fe1d7c40a857b0ec21fcc3ae86e7045315840f8c16b0c0905ee01e817b22fd078e1bf869b048e0c5c14686031cf105ee004932502f6078c7d4876903e21384114836b17762e3c5be876102521d6417b42298a5e0a943b5875f0d761b0456b889b163107c69928bc31c7a36c40f88d6c83c700247d4876903c61384122822914f629cc5388129089a0cce3aa82f684531384373852f02d61b1c114875d0ec21d9c2bd87a30fe613945b9848902060cca272c16b0dce04042268b8509120cca122c4e10a5e05b4092839d00d21c143b5876d0ee61d7c3f887a70e6e091421384e5158a2b34352826e89cb1b9c2268adf0912041c199c43d0a1909161228aa11546226c555424580d21dac1ce852f26ce107c63341e39f52050c37381130cc2078c53e8b53176a2e1c5ba839706160a243d28b3f064a436a0f1c6611f5217cc0f182450af2139c6d08123216d09167d4852f0af609145888acf241a2b82122c47b1f52109c3ae92551d9218045d041e398d231d444d8ca682f700242e393250a5e078c12285b306424bc43ee834707120ccc5ad8bcd150a2dac30e80a1043a215c344817a866714bc09287cb114a1dac3af88d1110509161228b5b11ee2f32122c4e10a5e0914152876b0ebe1aec27286c0854b060c3e5424589c214bc7a1839f06ba0d043128245165a2b5c30e80451631091609286bb0eba1d8c92a878f05020ccc1cc87b7048a4cd469242458142187442b82a504891ede0e18cd0854b040415289be8c4b2ad46389195038631720f1ce53178632dc590816d0142078c3ae925503860ba468c8db1073208743ee88191ad9171e38e93250a5e189427087b70af611ec2e387dd0f921f8a0bdc36d06e60b5c16381c901f605ec3b1878f04891f2630088868b8f1384297871d0f6e15ec23d87e300d21dac3af88590b8d1ede409881524aa1d7c034883516b1189665a8bc1163e109c3ae925505d236bc3ee8d6b0c02189470440cb87da206a01ec8a1007a069c065458b8d1a3e2a065c0cb001200f40d6885b26aa1dbc3e48d450a5e219c0b58df30dca138443b85611182) (ReplayFast.packedGroup 6 0x1c841da856f106e140427080990a963a946bb8e47061e041c7cf81a70fad0266270854f076a15bc2808721165602643eb80c31aee3a941238e470912313c06b875d1eaa206c3fd83ed0e9e1622061c3b50e4202643eb84e106aa1d843ac80d700d6046c09480c7075236ea04cd31d0ed61d7c6278e46807b00f404c829f01850426187835f0775030e04c812d0061029610781ba8133030c0d380c3007a00c4390852f00120cb42a784e10132042418c80a51d4a1a6c12381e30c5e4d0c1348ab515862ba41b0827b01ae0c340fb87af077509a61da84390eba1fec06b81f78a223d5440d81bf07da1d0435184b9096604a42448da8814b0b340fb80d7014907de55a8ac315ae067c3de878d0fe22c642448107093e110c22281f6814b1aec3b0875f0eb21ef4052806b023604a4063838907521f0463e827b19bd0296638819f19a102660048031007a030c19684e10a9e1c84297857b102a20743af87c301320c641da852f04d2078c21c80a515d202ec56142698a5e1aec56b844104d22ad204cc009006200f4061832d0a9e0262196c72116420c6468c832d114232dc3bd827b0c360f6c12382cc863303543338ebf0c024c52061c03d0242030a166c30f0457180c5fc40c3801200f40188721018611ec084822b059a4c7422742cd876a14bc3b5875f059a0c640f1843903062b0a18cc52f0d76233a166d2550f761dac3af83b5059a078c21c8ae901762ad2166d2550f761dac3af86bb156a2b5c134c30f033d08ae3018c408213228401e40c380124c9401887210a5e030c08484e1078a15ec400836a82134c945908cb7021238f2061c009264a00f401880998e4224fa01ec03d041e026205dc30d033d026601e80310e46002404c85730af20ca4061822b16b202ec95592890f2613943518b69171a0fb40cf81290f5e12e2115c00900621c8c01e80990652030c2bc8573263a04943b68737036f4aac35184b907da1392061cbc1196a4a243c98d171b5e0c341609257033d026629783290132153c27083c50af62d64409881d0ff61f0c05d819f16d2199406192a90d462e3409488f31771067e1b0838d033d02ee187830d16f604145c640998a5e2f0465a838f0132199495480ba81332f0468b827b0cc64aac2b4879309ca0b346d7919f061a048c134912304ca457201ec031001200f439087231ca602640d38bcc81331c8c390852f01320f1201ec031001200f4096c20f0e9900f63918721076a14bc72981ab0a9e13843a6803d0fbe109c3af88150af6026623d86d880d70c3c868403d8e420ed40d5836309c2153c391852f045e39242448c4f0e4e040c3b0875f07aa1fcc40a84a10af61a240db80d7007a01ac6de8057861a45ca01ec3391c92313c3b0879d02060d8c6bc8113061e0aac75b881100ae04b2018c031034e006a018c22b0062006c01e800915ea3794644854f084e1d743fd80d70632094404c86a3023623cc6ee422b845600c400d803d00122bd46f28319076212ea18cc4e10a9e05ac2978df10dce37742448103083e20542bd82e5836e10bc222843f0f4108ae00d8031007a15bc28082510d46002412788fb1b0a04a44638ddd0eba1fec13741b78eba08ac3b04031835a006e01e801b00620c640db8b99007a006c0188319036e090c1fb85c10a9605bc00483590c8e184c30886eb1bca1384092856905ca1c4c29483890d46121c15c4359803600c44348318866b4a246764319807a006c01881b31732002412781250ade14bc3c98d85072a22946e38607111107c644d8ddc8063006c01e856f03e206ec004833506320de41d28bbf00621d743fd85690e2e2edc351826f02522e2c7948b42863310f42a9833509060c643b5875f0d860e541ac8b150ad2124a1acc359084e3a94655850f092715d4461443d80120cd421e448386f23a2441292a90a1e1a64999930c887b154c58e8cb3084e1d7492a92c307bf1e4c6d64359824a13841d2852f08ca15a49448717199a3584351839918a90cd61d284ba83e300f400d81f122fd093e34f8de683e30d64004824f09c2153c297833500621d743b0875f0fe620542bd8a8117921b940f88bb6866b093c1d292f106690f2695489190fee203a19ac1250a9e14bc2b487930f0a0c64351876b0eda1d7c39b833504de0f246b043598012093c27087e107020d645408bc916f21b445c543599ec60d621c0c3a525e10d662a783190eda1e9c3b5875f0a5e0cd42b487850d461bec5fa43358fda11946984319a5860a041cc8906849f0e945df824f0632393c58e83df19650c663ae925504971e4c125424f977e1f84978824b26ae1a5a125c553258636b200dc03d0496006c0d98df08037002401e801b0496093c1fb86890a9614bc0d987d700d23a943b58ddd1a821fc47c5427f820e22e2127c1b3106d092e004803d0036093c992852f04fe0c64125835917962cac66084270eba1d8492a87f305020cd40f88e4686b314bc3738359150200c43ae876104562eda1acc16d024a01a43b5876d0e6e1fc4373852f06b22c54244826f0f6a1a9421e87ed01f6041c2a88ad286b31d7c213841f1955092e297824b0af620543af848306d60de40928380849714bc1258125073a1c1218cd325106e2efc6598379163a109c3ae925525860a666d68f29187909fe004803d0036093c992852f04fe)) (q (ReplayFast.packedGroup 6 0x10cc06b80c70a5220f496a42338ab2393205dc563112e158c3ca93070b12100405d41798f361d7c0be817905560abc27e823d046609020f0c0d90ce902ee0558844817302d421980b90239024621d8cb903c22c8c213875f0f7a08fc05d8e570dce0e440488db3061a067c68d80d5075a04ec6b78247151616e4323413b82d60d84080827e812332e40f08b23087608fc374813b1ade0dfc048413b884e1d7c3de87610eb20c3c0cf8c431a360c74303813b01aa38347258f1d09c6046c03540bb884e1d7c3de87630f1e1d743d180a106c223ec05d82511b66106c72586a3061a04a417389e51ade310c34d8323059508fe65c8b23084e1d7c3de875d24aa2f141c782811c9602ec72b823f10963b246d9811b0d7e269c62140bba34212646d980bb1a3507860f08273834e2f120f0c54b071e0dac72b81e11b66212c3b583f71d4a1e6c3448d6f079a38fa0f0c43b0486420424a844b0c2a078468d83a70e7e09ca0f0c54b1d4a35bc21d8e3f020e0fdc344838f0a6a22e4725830f04861a4c24a82930c3642041b58e570ab21b9c0b6816f19721ba419c819f0f7a1fc48f78563129614a4706848709d207843da436b8876208412183f71ade38fc24a85cf0d1214d408388b91c950d6e26e91ca86b31eec281908e867309ec65c43378fe6128a165c287066e0dfc1f586fe8573034c00f428b9a3632e46b782671b6509fe29e80a1267e1d843ce873906120a241558f0f07b508fe1c886e719722c8c68d821d04f61dec11f861b048e35ba112c2250c65074e247838303a612ec197834704fe4ae439d86fe84ff1444315863d0df221e4343426f80ee11d2134c5132451099e1c68309051211240cf423f8a7a028411f83da83ef3c443ae41d1a39a473c2229046836f16fc16541a189e21adc4b24139825a00f401681b304fd04b601e8031053e00c4107802d01860744004812d0a9e04e40d0876d0e6e059427081b7006100f6018802d001200f41348e2509c22c2c3c9827f03ee0ec412886a304ce0d8c6ce8129061a0eda133c53309c235f409482671a7217ac6e68c8104de3b1c1e5427f8c7e374a134c1f7041e00c2133c4650ec21d640d4806b1af907de01e917e83434c74145413997621c8c5c9412d9c4e1c8c6e7403d807a00c41d2802d001206b493b8ca103ee04e42a784e102ca0174133812d0341099e1d2805d1d4a143c38b86a317fe2cec613839518a904b60b28bff025a06a45b8839504ce23aa09ccb07175a38642a984e70272099e183802083ef1f842414139975a36643998e18807b06b401883a525e2002401680310272138492d81f7025200f40d48ca11aad06a618581a883ef00b40e888a91b3907463c9803083530eac2324139874a389c5838bad0aa6389497881391aa64aa490281010cca046c9b483991a0106860d08a7882eb16d40e84165825204945c141399c4e36645838bad02ea354a099c12d1596041c582412d8202040c6a840c3994200c201ecca1161500c60168031007a38ca04cc3690616472a01ec031005a00f43908dd2807b06b401e40918d361744123403d806200b4004803d1c4a2ebc6ce8e1d073a0bda01ec1b3006200b401e87e1175e2c2c70e8ca300cb01a49ab83ca807b00b40048e248063024401e803100ca06a439092b280cb019401e852d09f200b4004887111021384092839d05721a946cb87211f524aca01ec03d012300b42ca403d806201944108031034e00c4032854b070a1c043448721005a00f427080911f5234e45c98dcd073a09fa048c09116e22eac5c18f8b089a1eac3fc4091824a01a41ce80911aa20d6c69540918eda1e9c3b587f11f1611346cb403d8e4200c40168009007901963908031005a06cc46a403d8366373a018c031005a1692018c031005a06b43018c0c806349dc016803d00622e4c5d987690e3a2ec2018c03d00621384016812500ca20a40f187691b9a35f42448dd7072a1a9415c4065807a00c40049325005a23542d987dd00ca38d43e5876b0ebe197c58740658e3a169a01ec031005a00f45c98bb302722dc438e875d17621e8c7d4844d170500f60188009264a00b401e806515da3ea40d04065805a00c401e84e100124c940328dd71ab63ea4080877d1b3d0196034876b0ebe22840998064807b235401e8b0f0e3a2c3201ec12509c200f471a8d5b06aa04048ca80910eba26fc6848d9f24aa0c1c24b8bdf185e03041a08266807b0e7438e93671ab100c60049325005a38a45838dcf175a1c747138e1909ce040c7d48d9905d21df43b58d530ebe20a41e58c9e805b030c0d380c3001200c401e80990b5200c401e80090132030c391812d09c214bc5e4838f263a0f14092876d08f61d6439b8793132a0c347cf8165005a3914461882f0d4e4b82096ce4f177e20846b48e3911360f7a061c009006200f404c872301860ec438c812d04d207dc47d84e10e462ca46dc8363061a04a4166d1cb1c8909a62a782510d4614bc47d8269059a2b4c3f681290f8a1ea43ff88f316290b3647d84e104a21a8c1d8852f06c64a2425d85d508360cb418685ab05990cb66988cdb093a31e2166d1cb1ac109a65948d751b720e2c22d412d801200c401e809901860944351871907621c8c72788fb1b5a106c09681f78bd61d0c123412d963a14bc6b485d50b55030e3a680308133) (q (ReplayFast.packedGroup 6 0x3d2429e828901ae306c0b589df0f821d7434484ed0dfe095c12c825520ee41bc002842a81630fc4029c0210166004c01b83f700a6152c0d3816f065e0ecc223821b04e605b41af868501621b9c2ac88731b6502c6010854b065e395a01bc021006e201c30090590226013c0588d3f1ba2376c6e28f4909d20f5436d90f8816300dc01090590d121804403812115a235546af8d49189e040c0584121804200dc300804f100e044c82c830f1e9202ec01088071e920c3c1af863720b2415c295850f0d1206ec1d484650ec21e7415881c9049a02a405780e305be069205dcb0916262bf427483d521f21b7c87340b189d20f54048c3370ec101664038020806f37ac01b82731ade2f141af830f1c7e0ea4591828b01da046c1ad8e4a806f01640c78091037637441ce8707004202cc2a5801301f6090c1fb853b1bb618ac34486bd0a6a22e46f180371b8a13a41ea84a30fde49543948ec90182046c20284d1169e1b7c3e9409180b2063c0dd80210166004c07d854b073a15647158d6f061e0fdc29d8e3f0d1214d445c8e4b0122046c47584e9006e3832048c6db09a101663c98e5680430244010837f0fb60084048876900b200840488c87048e078c41084a518ee2abc65e8ca9189e1d743fd80cb024232c202cc02101221da40588091004220840f18247067201646e88d9b1c362c24627830d0eba1d7c3fd87bd0196067c7118d03152603542cc8c2880b30ce4058809100423a9428782470c360dfc41080590176376c3bd8d0d026e30ca05dc0a106da02ec0108ea50a56040c0c0875d0ff6032c0488021048e048404880211d4a143c123861b06fe20846f1877b1a2a30ec09bc0d5075a0c8c0c981a5116a0a4401540cb8aaa032a02cc0bb067200844108af3012200844108b130162091c02c8b1b02432a4c2f7802a80b30c342aa86a5025223cc40187370f861eac42f819f00b23acc55e81eb056d02ee04880211d4a144c28782470c3620840f18d8315c61dec9148cd88163024401084a50c06311a02dc66700b5004631a85470c761ecc7f280b1002102662a386350dfa1a4c3ed833d0c760f0c04e8c570045008604880bb024206b40108c6b18ee2d540918ca9026e2abc04c860119290086048812126c206b411881370042072c5688b771ae605a40bc4241a6ae3b220e5c091024206b4118813700424d841bc81cb04820a740bc875d24aa212c5b28f3316810a761bc8abd1e662a5a0e5cb27178e390c09180991c22181c623402186f23d640108f95060e0a74568836d03950a7654b8b411866432461d4293a4f20af2120c28906ce0e5c373829d043a225419d876b0e72212c0bc8a7e8463024409093610176366c0d68b891a5e368c083813715c6044c21380a10eba495443e8db700d236ac0e192550e5203042ac8da31b3633641698d8f24ce0f5486e902d04b6005449590d4826f06cc090c1210122180c5ec4121824202ec04881371a7e34bc568830d06c2357c1e5875d0ebe49543de819f199618646b9884b16ee03541d681cb1cca046c8e584e90c0235220e5cd5f1ace3ecc8b94137812204dc3018c12826f024405d812106720c3c1b386f102263d24120838b05120a4c0b5813704f60c6430c814701aa05e43ae87630ec21f9c3ce82ab039608c411c823709da3a4c373850b1d6e039c72187251c5e398c43189830e8a20c218cc3671a1a3bc43d282390dce3bcc68f862f01350a4e048812105250b2e226812909ba0cca149c603152d09067a4830f15c6368c75487610ebe1d643de819f19b203541d683191cca046c300816309d2363a05dcfa90175051e2a386350c76209c37e40bb812202ec19c80d505760c6205dc0bb0526304a05dc29317b2048414982cb06d602440a383ab076e02ec12043b78a8e18d437e81131e921b7486d43ab99962b440cf87bd0ebe3bda120c109033e090205dc7bd0ebe02ea1b5c27b17cd0ce609081ba85970c3c5f9412182420242156c4e9131d0a4e30180908517035c063427f8c36492a048c28b1cae32e40488deb055a0a4c048827f1bd50ab66d981b3035a2c8c5e2884b0ed61d7c1e58e3e85170a2c6214293812219ac6f5428b812237ac1d2805c847f2fcc1448c02825f0e7409786a525f23aca04cc4e9013108f61d680d502e215ac15a8433047e08f213fc321073e0a341bc805d0b6105e61e584271c3502ee6148427152d02e605c8f8c812302447158cb9052602ec0bc8bc50a8e0b2c6d9830d034e2c8c72b83910dce0a2409b87a51c7d05e605d8db30526024471585471972395c2ac816d07221b9c1b0830d25863a943b592551ade1e6c3dd828902121cbc11882ad0e061a247d640bb81760244715854702624b241c280911c56310c2fb8006826f0e2c1b083bb02f21ef205dc0911c56151c13f82931cae1b9c05d8bc5034e2c8c0b58137051509fe0488e2b0a8e02ec5e2827f017623ec5e240bb9a360ce40488e2b0526395c68d838d0a8e1ba4219836b0f7649543948069018202ec725436b82120b2e7528d6e852702441c38e2a82f305ac0bc4137a50a035c2b593790b124c1a098c0d5057615ac15a843308ea04dc098930701564d0406d928d07c20f3a13fc3a901ae15ac063843308ea04dc098930701561624422417982020a240bc42418722347a11fc529098e4c1a11ec56b02e2) (ReplayFast.packedGroup 6 0xbc00d809900ae030c2b781bb071a059c3908723025a138432280fb1f3e0c34096882b020a14b405e41059c9204146d341678e4604b441584e10fa22ee40828b8d02520c340b389a31505059e415864504da03ec5ac81630e7a067a061c56f037609141cc812d0c8a03ec41580c30c06303a061d29d017b0a043b687590ed61fc446186a3095215bc1fa923f060e1a24371860109ed00be00d809900ae030c017813904e60e64140876b0ebe02f439181671652313c72241678e4609cc1cc88cb0f260a3c4ca40bd84e60a043b5856f09c204e40dd87f104e605b42a780bd0a921acc94e80fb1bde37742448507093e10c48c440c38036026402b802f22fe232c139839906fa05dc09c879301861c8c14787ec818704e409284e107320a043b8816d02ee153c7c680fb11d637bc3f68ddd19121b941b788c3043a0b5419d402f80ae25da00dc01b02ce00bc978829d025900be0b3802f0036026402b80c3032e07242a983990fba0e0411382af0e3a1a046d842af996a36bc174876b0ebe0f2c71d42278cba2c7a0e4c0c317821c741c08bc2832f06cc00d4167803600bc05c83731c9e1c7472883211c6d00be00d800902ce00bc5498221059900be04c8f9500123dfc1eb800907323e547bf81b30aa600bc38e81f30d96040c6dd88e326d100be00481b306e60e647ca8f7f1526154c5948197005e1dac3af83cb085e32fc04b85db044d00be0ca92c3023600bc6dc419783662ca421985530f2a251406083ff032e1dac3af83cb085e025c65f84350391059e00d805702ce00247bf8f95055e180c47c42cd8cf617bc01442af8c062d1a0b3c0091efe3e543c8401b855e00b402b8167055e0b3400d82d30e46389a169c4a50e4238a200dc01b1b9d0b3600482af82ce0abc7bf82cd0e461c8415b8e52859b3dfc6f38641056f10cc3f486630ad2034c158c3c708dd0abe0b3932f055b20ac0c042ab8f0e18042a48841016a23b214ec349067a4232138ca93095e052432b85f90045059e04c805702ce379439180b91c9d059e00481bd1efe468413c838904e609c43918db9051e2ca4722855302ce0c3426a428f8aa6059c1868123058223ac92a80fb0f761acc0cf8cbe84e306f47bf82730aa609e41c491a11bde36146ee82710d962bd2139cb990e462f22138c1bd0dd60df402c42598a6614b458a42578ac64c4a09bcb9904f62d5a04cc13701320964667871d04ad096612c813701324d84666425981320ed409b805700363322061d3610185026609b8cc50e421c8c6668cd1199e02640964137826e015c12c827104e6328438e855301721f740d992f119be2b0c1c4812326d2040c4784259826e015c1388273018602e46508d2504b2345c034876d0e6e1f7466e80cb11e109666928373051e3b243b5875f03664bc41a4908d04b10a3e08d8123005e3372139c2710172328447a427181720e042cd413780ae04dc0188f7f03a624da09bc1370ade09cc39181bb094a2da4139810519ba0c340918553025a0df413885c311f909ce5af810519a60e54672932f19ce1fac461413799d602e409b42718c021c42136c60103c509665608d110796316a12bcccd1942334202bc1ad00ad086e0168d5680af02ec02b8d4104ae069c10d803c84af06b405d80571a8206b405d80570062004446b42479aee1c746ba4231a6c200c2115cbf90e3a2fda0f3cad70e3a2b520ebcc6f0e3a31c205dc0bb07620a2c0d3803d0ada035c9bc866f086611c492c92fd035a0e1c1078607110906f6465854703ad064e16c915a817702ec0d68192828b0e8c9784057837a015c666812d0436079a02bc1bd00ae1c8c0a2802d1ab1015e0f383b1071a06f411581a70a8e1bd474d835d01322b4c299827911f635a46b0832d09c2015a115c1e7037a1c8c6ba821b8ada035c74b41f9a0f235e20f3c1bd0e4208ac6bb41e3816e18e4958848483af3a9446541d38e421c8c69241bd837a074c1bf8e9b0289074e0eb81d3041e02dc1d883b50ade1c6412887310bc61184791888883a7083c0e941d7834e00f20e9c3b50ade069c8d68723041a02c46dc8e4f16520c3409484e10599072e13d8ab0837b02ec0de41c98cb6008a0dec3b50327232c0c0c56f02dd05e61da816f8c06172a0a2c03d1d4600c209bc7231a41048639087231af1043e3918d7481773dfc01840b98d363a941fb8547007902ce0b681230ae2064412d82572485014605b863900a21212058c8fb0a0101662a480b8806f0e3c32940218042037401080371052310c01b80210d360c8c793846312060a3c05980af022100de0108037091e227c3354053801a043a01bc053004200dc02c8223037605c418980d5075a223413885e703ae05140d2850f0a75016601081bd0685014e01b80210166004c11183d1009a09b40f3802104da152c2c2853b03f2013e06c81c704e900de0108037009e34fc6e88d8306160a24029805915e60da40808ddb20b218043448dc5055e0f54274879f0f72128a029cdeb009f00840278d551ade016456883630a7a18046af90591a92040c60d868907aa13a499c8760809f00dc0108383061e014c31b880725061bfc30081131e9214ac344804f017611943b0879d0fe60af46cd8da3055a363a029c02103a6014c1af80370d0a0e0c0588e570dce123c7158d1b1b662f1471f8b230226))))) (q (q (q (ReplayFast.packedGroup 6 0x2545b68ac71a4e3184174818126ae046204ac109005e0254003801b0176002402880110395015e084802f012a001c00d80bb0012014402b81cb0fb60afc1ae86030d1207943738bfb1156037c0c0829325a1037e14488ab15de2a940fc830b09ce037a0f2cd89153a37841858fa68397145c3ef81ab09f60a2410e816b06aa1d7427686e70dca37ca084c02f012a001c00d80bb0012014483c81210a2e1f7c0d387d102da0ba40f2876a820b14cc24e40bb800e01940178011007901960178030807b1904313402f90fa4cbc003802d005e1c8c01e402f805a00ba01ec26d1c4d00be1368dce800f00bc08281ad07424bc408480bb000e00f4569821b048e0374032403d800e02ec08281ad021209640e5803d1f521e441eb936704860e743468e5a807b0a7c01e8ea921921d741158dba839707cc7d482a0816b02d40184105800e02ec084810f0172072c1aa875d24aa232c01885470dd200bc11e931d020a1f5a11ec007017602e4084810f03960d543ae9255119600c42a386e9005e37c403481051731072e88c8d40821f2cac3908af482134a2401740b1821e350201ec1cb171500be084802f016202ec003803d0132015c569823d0fc201966bb8d6116f20194636423d9aee35845bc8d3107360bda01ec0b104fe0de401780bb000e09641578f29035a2a6401e85470e021a24121823d232a343a157c0b104fe0de408480bb000e0a84270803d0a8e0a7c85f82a285432cac3f682cb162909fe084802f0176091c05d8007021207cc299859b016246540d6879082131e4c01780bb021234c40848057005e02c405d800715a62de4174876b0ebe2fd47ac835d18363582084c0bb000e042413f8cdb039629bc44d8aba84ff001c15084a90212050c05880bb000e153c13f8f59056e2e2c15787ec856f072c144839306ba2ca4540830b02521b9405990c6839714cc0e5427f953214cc13f42af9b720a961cc8125077909fe8ca8b42821306b4058c02f016202ec003827f0e42042429982a10062348c88c80dd071a12740fa42a1870e00f214fc5331b4a072e27080bc821300bc55f8b2b15a60e341af803d061e03740e58109006e1eec54087a311f609443f686a3235109fe01780b10176001c2a78d4115ea33ac270803d06aa05ac2998369232a03743ae87630ec21d9c05e8b9919121e3c3f98d85043a23ec6f886e7073613b46ee854706d205ac0808489055e127c286868905420f4c21886fd04fe1172121c4d9054508f62548bb7047a0a8c5bc412d867e4cf2058c0bb000e15bc0968533005e13841218d211aea02f48ca80b11b71090e27085330ade1c8c6758d41017a46546c280b1816209ca0e9c56f0a0223946dc412d95ea1c8c59440bb825a02ec003812d03a64d8401e41d3825a070c0e9422ba4aa01a20e9c6030486074c003890103f614cc1159367232a4b3a121c1ad025907260e48c0883fb003494941fb953a1c7454d418183f224c2096c181002204b2090c12111ad06060e9818080b7199c02d80d9262907e6080810715dd074e136812d800e00f205ec1290351001e0d9812d017a0fdc3448385000e153c01781d30062069c7c684e10fae03ec12b812511d607ec6ee830f03f107ee29688b883a716a405e412d817a41e4018829f017b02f40d984e1000e00bc2a781a704e604940968e451aea041c6f789291ae904b6298872319d635046ee81070d1a0a9205ec1bd000e00bc09681b300a21f7c05e81f92616074c187827b006e069c3e841e583ca37cc67688951b0d0796372871d19de41b46c440bd837a001c01781b311ae079494e8107034e1f4412b80bc837b09b40964007a512001a08ac84d05a1001e0d984a9056e045400381fa822b00c40d980b520f2045438e80b91a89045605c8d42816b06f46a0400785360adc01880b509c2069c0d9854f09520e1483c80dd07ee090c00987d703ea1a2434c862901f6001c1b381150efa4c046c283a7010207f41808305060e0a1c3ad83f4856f00c405a81a7036612a405c81f9061e0adc0fdc8cb00b60364333818303f60f1c23941f98e461c840fc9118856f00c4270854f20f2004c3eb80fb0f3101463018050812b025467783931b1102a605482b8855f14e45f0428f8a6e162a12bc38f051d08ce0698256844b154c119402f853600ba00dc29b003500b621d802c815302a411241758a1e238201cc03902e90ab62c18000853b0a7488d823b0d210a768d38f4f23d50a3e1ce839919dd09b699782b6826f04dc5b3424584f62a1a0e5c1cb157d08f65db84d9177d089e2f38944817302e4113812c822f199c08b41e58ac21c8c0f2422781720a6c01782270b660ab2113c3af0cca1cc416640b981720a6c01780bb2512232a05dc1b3053600bc05d85b322fd06ae0d587210edd07963908e4882fb1b6c1644139a54e0792098c043230104661b6853302f90416098823c805f00bc05c81390642006c04c80570232041497883470c06089c34a87570599089e1b982d71da61f320e4c71d180d04661c080b906421e441cc81b3023207ca0cbc1971b71046609284e10a660a043b687370ed61fc43af8139095215bc1eb8489118620bc5f08103085e1a8c1f68689093e025c37183d309ee17d408c930508bd065e38e8dba82cf251c7ee410586e64bc41a4908c81871bac2b48752805f) (ReplayFast.packedGroup 6 0x8ce0018dda8463000c720422b8006390a113c0031c09088e0018de2843b000c725421b80062e8a0ffc003178907ee0018dec83eb000c6e241f3800637aa0f8c0031a7d079e0018d6e83cb000c6b841d7800632ea0e9c003197107360018c3a8397000c5f941c980062f9a0e2c00317b106f60018c028357000c62241a980062aba0cbc00315e505fe0018b2682f3000c623416d800630ca0b0c003152d051e0018c428243000c610411d8006346a08cc00319d1043e0018e2a8213000c5914105800638fa07fc0031b6503b60018e0e81bf000c72b40d58006396205dc0031a3d02e60018cbc816b000c70640b180063842055c0031a91027e0018cf6813b000c0da8d6e812b088c33e404d9c2608d46e3401b800637b400d804d09e2379a026c0031bda025400181250aae006c26b80b91b9237b40da8af7009a1dac3b687f10eb21cdc04e8ddf091214e4081849f0816058204ec4d7096a12246ef404d80d24304058401b813e01346f380b91bbe006c04e409f800601346f38ded035e04945cd409d800602d457b8ded0aba01346f381af1736040c04e80ab2656027c776843301aa3752055c003009a37b40d780b9016a2bdc081809d173615746f380bb1e123c2c85c8f0d01aa37542a08433023a14a407980aa8177000c0818b9b1bda15746f3930102823bbc7758eed01ee03541f78dd4813f4cac06990b900f611c204ed15b01764402026c0031bda156c05c8dc9035e06d45cd8af7013a377c274810301be03b46ea83d520b643e4050809f0226322c02692c725be451c26684cf024617a46c386c504ee04ac6f7404d853602e46e48ddf1baa0f54274804d231a07343bc8797050a4772076c00301be37b404e929a81bf000c6f681b50172372404e81af1736037c2a08003062237b206fcddf15ee025c21787610fe61d7492a810309d214e46ea83d521f2127c6f79331008e121c27f8c1702224b0c2fd801d1b0e1b4c05f409d800637b42ad80b91b9202742c040d5820614e426e84890aae05b417240bba6564c0205cc6011bdd02d600181b51bd902c619a8df2813b000c6f685410e5502662dc908a812b06bc5cd40638dda1bbc011405f812a181c2fe860109ea20e4288809d0a8a14ac42382eb0bea018c0ff855f016a30142bb85fd019a0e941d883890c02181c0a1805f182202c4140405f824615dc2fe80cd068e0c3404c911f0cd21b24389913d01821a8c12e805e816b17f406683b10c02181c5a140b18ed61d7c0588c171536307c61b40b18ed61d7c0588a8f0662303a058c129061a44e426e8c34812b181c2fe860109ea20e42888577019a0ec42a2884700c60bac5f48b3117ba2a245f285570129027606683470dae1b7407086870b1902662fe85f50046027434391b90d2a044c04c90f321a60b848584099829e056433091411faa109425540958e1e343a032d26f06a1018e03183af05dd018e0e2931a80b30cf42694051800639645938db71ae61ec4721403d8b7e085430440318006304a017c003168100b60018f448037372426d8dde8027157429440118e3e2f2a003c309000d00260368140800f0d7c76140038022004c003801b005a002405c802f0006091a017c011005a001c004802f000717dc001402f802200b40d981ad064a006c00380130f2207cc2a983550eba495417481970d7e0e7c7948063067e166c17f8399105900b600d802d01722fd2016c011005a0de47a181ad0366006c54c84ad168500b600d801301fd006e3018011000e002400d8011000e00240d99361002602e401681e700a2075c0d680310ed61d7c1e5802e806300c438e8d3305d22dea018cd3505d22df2017cd650e3a358a016c011000e002400d8011000e00240d9801326c207ec1aa875d24aa06b448082e90391006e1cf86bf06363d0c19f82fd05fe070c21987510c1a089a003c0130022001c00d817f06f202e46b480310366151c58e870106aa1a243b0879d057a0a6200dc013002208c430180070026310438e8c3e802706f40088f95000e02e46b4800700223e540de81b3163a0d543ae9255035a092c5df40118022004c017801b0172446200dc02d00361ba401e8065070a0162032c013002200bc187801b007a03740fa8721005a043c1aa875d0ebe49543de819f1a4601943eb924d0582046c2938dba80cb14cc2b383ad01aa0aec0d28dbb023619640d4403d805e00c2009c011002600bc05a4013805a006c3748011053600bc0188547086608cc2b1889701564a341e98ddd254214b408384e700262bd41aa87610fe6128c24f8689090e4bac380402f805a006c1c38008805b001c0088837003600b41c38e2480370044003856f0a0200bc24c803d003602c201ec0110ade001c017820d04e614048d081d3007a1c8c44d8e44807b00442b78007005e08341398501234207c40e9402f849e1c8c7274011802200bc0a38064805f00440178007007a002402bc0d90d51004601780570e4200443018bea802300bc003801b0176002404a80110241025604a8057000e006c05d800900a200bc008838d0fbe04140d5409580ae00bc05d80090ade41e40bc4057812a02ec02b856f01da06ea04ac603005e02ec00490790ade172a02bc0bb001200bc02b8099126e334c83c82bf05120c2c6728fb11571015e003801b01760024028810900ae)) (q (ReplayFast.packedGroup 6 0xaf205ac02d0042180c0d54065804205ba016c065005a0a6c1504065850206040f980b503fe019414040b5805a0d7c0bf80ff07160c2c144800701661b9413f406582fe03fc0f9838b005a008413f820d04a208740d386a30252042429f85aa805b079c016814702fe03fc0d681ff036604241b9827f063e0f041d280df0ab21c3c082402d83ce065c010827f03e600b410e850102fe03fc094830d00ca0a1c1a38163016a033434e811d028644fc3799043227504760e9817f01fe0874094830d0716094435182e725121e9c08e87bf033d02d60bf80ff03e60c34016821d004214040328287068e058c0ef80b482c705fc07f87190e2a1f540ff40b5869e00840a38207211602dc936406580ca00841894065804207cc016821d0a021bac0bf80ff02520c3408e80b50f76495498e81ff02e20ec438c82510e62178c15981d304f6069c03240b5823a05fc07f802d043a04a413f81f3061a067c0a381d308c60dec0ea86890586041407d84dd0a6e17c491f402d83e605fc07f830d00420a040168499028e09e40a4811d068e0d240cf81d30f8e07549369251016e422a016c2810aca09fc0f9836502fe03fc186838b0dca1eec3de87bf24aa1d7c3ac802d03fe048c0c880c125120474841828715261adc0828c4f02120df405a816301f617242c68712816b135c27483450169065e0f38323028d0606944811c82ff00840bf88fb035a14020bfc181004205fc150850082ff07fc0c0827f03ce468410e855702fe05ac0d9811d054a04220c0c021060a06041b9816b1e520f220c0c27f01be06b40d981ff021206043b5875f06a204120c0c0691d92238c10e417f80420c120b2c2f702ca36620b5c1b90277070c09d41418a86008209dc7dd0541041e1ce936881b7222c14b814080271504219801281af06040fc8ac681ab079c08081068177364457f8dc71bfe0e2c44e40b9835e00b2042d1f323fa102c7fd4057861a0c3c1274051888643e2016c0850042035c0d682bb032e02ec028827f04860794016821f05120d7c06a81a704da05ac080805704e6068c29e813b0eba1d840fb87c103ae1e8c276879d050a076c12a82bd09161ac417186890d0e046c1a3828a80af015c05c828504ce075a05dc1ad032e035c15d841b043e0a7a028c0850042035c0d68197041a069c15d821f0e3e0142042d259004206b4106847f010902e64e181e2810b02e40d681970042021410687cf017502160d68021041a02e406b82bb035a065c0108085022e02ea042c0b901ae06b40cb802102fe03a404280bb075a036c38d417f817206b40cb81a701ae008405d83ad266a199c9ae834f06820c8c93440bb844202ea05cc1a7035a065c06b82bb053e02e438f802104da090c16a830d04f608c205cc29f02fe08f405c830d04f6227411540d58dce1b9406a42218e3e0a120cbc19701ae07cc54982210bf207020cbc1a7032e008406b82bb048e006c0f882330616182a189d2890a0107de0b5830b051207dc232431189e2211a149cdc119c22bac5c881030732370c5758557024a4da2111d1371ff6054c90041fb86f60a4434a82c480cb01940fd81970466088c1b8835a80cb0a4c032826d04632274118430986ae0c0a182c7930a010bde0b2812317590ba6606830d17fd01961b283bb020a019408442df8286399c2468576802300445e4410f821e0b7c0dc8dd285cb13c422c42df85be043c1728baf05d2043c2788e251c3a26c498e42df85ee38cc087855d0f020b7a17bce1d021e0ba41728baf021e0bac6ce8123061a0d8c8e584e900be37da174c1b516150b960d7810e85bf1c7c718410783ce041c58a427f804209fa16cc0b3000d0b5e2788a9303121adc37185bb0b19009e013892285ab00840eb42cb89ba0b6202ec1a906d20b2c26b84f1196632ac09282a30a72472c3469367061e2f6c65f838900ba3222165c1a919563aa43ae9255059632cc864806918f20bac66042cb9d521d741b4855b05aa046c09182cb18f10b5692a8ec919820bac24c8c7918b20a2418592c30a06420a0d4c1a905aa06bc53642d585aa2ac2003c123000e0d6422842d595560b5c16a8aa5071e06a430f8543156646b4372871f156a1cb48d08271153e2a8c550812305120c34059845085af0b54552838f03522ab446184dd0d464aac55a82d722c22a8416cc30f020e3e7a16bc71f15650b560dc81a885a715047f242d185a242ec89d81571fbd0b4616890ef02963ffa168c151029a3f320b3c2d102ce05740ad8fbe85a33f5489c815921610b36092812917150b06092802e83472a9c0d140eb81d611a2140c0210a01068e0d1827283cf079c04e81af16f108fe2ab81250d59027604e8ad3047e35041c782c11ad20a043b5875f189e3582160c1e709e2079c11f8d41013a2b4c6b08c4f0eba495498e8d690ab60b046bb8ec91096046c69882cb8d7e24e2160c23f1a8202745698d61189e1d7492a931d1ad20d8c1c791a11a62048c18681912396030427486b7068a352a11fc1b903cd000e001823e8573000c1b540218006008215bc00317790abe00187468543000c335429f80063cf214cc00319e10a4e0018684850b000c68e427f80063952139c0031c5909b60018b2484b3000c571424f800634ba125c0031b1d091e0018d828487000c6da423d800636da11ac0031bf9) (q (ReplayFast.packedGroup 6 0x343c4668189034203cc003866926224b1c0f3892d1e4d01ae1b18177005a0c340918395059e063c09d8d0f01e6037c72286e500d602cc0f3828706460dec0ea82c301f622cc9b48557034238e209dc30d0246268c2748607009903ce016830d024603cc13d8cab00be268c090c4e9009903ce0168363061a0e5401b889d195638e41ed84f1083a043a066c0f3019a059a084c6470b42184c25f41058db60fda07fc3b9029a3f4a007c00f002e022a06ec0dd15f103ce0b3886f029e054c7e140b18162057430740ed91d203b40a781591fb50216042804c81db440485b81531f91037e010855d02820e0c65240dd8206378206dcb99024a3792066c14d02aa05447e540c38bb6188205ec04d1046161a05dc5db08e502c680a81551fb502ae0b0870f02d9027e080810318cd00a6318802900c63e6a04ec455013a40ec11c9062813b08dc11d9198810b02147fc8ff7081e47c2044c31704c60b22040c3d5009901ae144838f061e0d7c16c406986fa0632026c04d010201a46e5806b1b8605243318dc680d7013404080691b9607d4175809f09520204026809d1b9201a46e5806b021204140448b910ba61dac3af842718fe4674149409f810201346df804d010207d42a084a900d6042404e8dc90a7e0dc40348dcb0abe1bac6e0810309ba306c3ae876124aa1fcc04f828f02e20ec469b80c304c21cc406692b505de12442e280f306ed027e040804d172207d40348dcb0abe43040f08ce0813b013404081f500d602f2034c04d010201a40828397013a370c35280891722230c6e0409d809a02040fa809d035e2e4204ec081009a37042ac8069020a01ac084809d0e1e372204ec081009a0b940fa4069810201340448b9103ea01ac04e8dc922c2228c3ae92551d92046c0348dc30d7e13c44b2409d810201340448b91073a15640fa806b021202746e186bf09e2259408d86ad1b8102760358109009a020411f8dc08113013404081af03e902060dc806b02120224055802101da3bec3ae9255010202740828f95044e06b407f409d81020224055806b021200840768efb0eba495409d81ad2342027c10d90c1044d020604480ab00d6042401080ed1df61d7492a853f01620204082839f063606b409d8f430436421419f93671d920bc41134081804203b40588089015601ac0848efb0eba49544258080811301ac08487dd035a041405a821b011202c42ac870f04690226650802c810306b410d406b836a01340d981f4809b020403580db009a02ec67c80891c0e496427881b50139022606d81b50102013405d8dff01b60bac082810906c6022205dc06b01b60bac92f8105002a06d40849265265e036c186889d1bf600dc0d78b9e809b013405d8e148103013406e80810177180c612408181b6037405d806b036a0bac0849265020a020467d8cf30f620224663827119e9020606d82eb020a02ec06e81b524ca042413d8329010232443d8808918c609c464940dd8176036c7098365036a37fc08480db009a3854175810500d633e404481af1c0e13c404e40bb80d6013406d801522c233e470a81e704f60bac64b81b501ba04148b180df021101ae944804d1c2a036c035855b04d2187a026c04d002a036c05d855901b604842ad83910e3e13c47008581036a04249328c1b0eba49540ca92c302362424082412181b606d4084926502421c7c70480690ed61d7c60d8e008243036c05dc1af0e3e2e9a026c70701b60ed402682e522c206bc7038d4b01762e9204dc251005a015404d40db805a180c09040bd835e02f40dc8dc0817b042429c80bd01b606e45c88ce1232a0b946e140dba2c2036a05ed161017a036e0dc8d36817b0424754875d24aa06e45c88c0b2512372c0348ec91096370c08d8199020902ee1658dfe8103325c00a8c9880d701ac08481b5016101ae70580b10102385c2a191611a9e0da470184dd0a72306c15180bd0ec21d7c34481050eb21ef42d791630e02372c64d833f061e01ac0cf811b19fa0bcc6124081816202040dc8dca811304a4186835a8103382c05885a3071e08fc701402b8a22137a00ac6f1016a150c41c86e10de202d42a180890de2020405a9161070a044c1bc84f505ca06bc0a1910d0bf2180c36d82bf07c600ac00a80bb07ba036c0a3c147166a04a459f4147824a048c60040bb82ca0ba41ee90b080571bc405a86d5067e1b6c2f7868f00561a1c28c852101760b9415840db94d242da040c1470c5e188c04080210a86057c0b185ef0db61b840158701052a0cf417e82ff00f2036a0b1ca370041057e0d78020828f19ec05dc0bb004104760a1835700da0c7404540bb8a8620e433c86db0d1d02be3478020813b0bac082838d04a6157c084884724ca107418680bb04f6384c5d28c23192e1b9409180b3050e0a2404e832303aa0dec3e382c3101a03ec6ff80af02be08fc96f807f1c0e08148c840bb85d6041418683b50175037e34480df13be14f46fa410995fe180c5484105823a35ec0848105049606bc5c081b5023a35ec42384d722c20b94694820911a63632082c11d1af6092c0d78104823b06e412541099b2636443268109041e2e02084c24b0c9a27f492f932f2556363435188c31b1504166ca824b021234a48b0810482132e04125871f1b260b946c582cb1b19041638f8d9281ff174c10d40df9ebe) (ReplayFast.packedGroup 6 0x40520a2c1452439060680c804d247105f67f9813323c105169168133202d05060a080df0292401a0a0d21702de404209acdd900361a3469e4131972e048c6c041279c7a1c7c71d411f861a300208ccc4f17c6309c61b854d17ad0456370817c821b04cc8a840cf819e48bc80c8133243d041e0839202821705bc0b39220820f3ffc0b791f6819f033c90c81492011033e0b7818e81432a3c1868a8c813f027c0d44091803e151408980910142499c00f854507ba055c067816f063a4802067c31d23e90286880816f24ce43e2048c159009a059c93390f680d30cf4951401f80d2150400f81410a2206bc0dc857f062e0284048801b01a6033c0d181b70d7e0ffc2ce86e302361a24083808102fe377476481270ed606c464141079b9a2e4c0818559020d033e0a080690372024400d801f0a8215fc06783170142034c0d786bf0b3a489c371811b0e121c2c38692230eae2e646ee86ad15e9034e8d08dd701ba378457c8aa701021d843f984a30d121afc371409181420c5c03491a10afe150400f80d30e3e042c0878e4716561afc371808102060d4434480908217034c0508317019e01a48d0857f0a8203e490091f502de3ff407286bf0dc61d5c26140f98e3e0ee405391dd23ce039c82684450b29034e0508317019e01a48d0857f0a8205040698e491c6a02048fa83b923b9034e06980a1062e033c03491a10afe06bc00f81410a2206dc54986bf0dc616741ff811b01f22ca40088241189d03e634e87570c060efc26191ad01ca029c1dc91cb1535034e0a08e450c0630da050c31700d246842bf81af0a82007c0a0852b0a2204840bf80d31c3e2c5c72481b70d7e1b8c1ff8e45024e1d5c65681c301421d7499f40d381a601a42a081212342007c289850f0a221c7c0db8e211632391c1ff8127245232bc2a68d1281a701a40d78541024205fc18b91a10afe06e40a08511003637846e681b70d7e1b8c1ff86891bba049c3ab8c8303860452067c0690a820c5c94340a7830247748f3816f1fe901a600f87dd0c5a06ea00fc54506fa0a3418b802d003e3b4c42a81d30bc2049c0ea401f805a2a4c34e8757269a0704067801f021603e200fca93005a1a743ab81c1019e4d340538135021a0c5c0eb81b306fa0a3403484010216007c3c581dd03b2010c098860d08d61f4c2628913016608cc08c8121222901a635f856300d204f4069811e80d31afc18b837d051a007c03481dd03b214440a284ca826b1afc2b1813483af077c0eb413587f2148c279813d026a0d1426580a7019e144403441d7821a1afc549830706fa0a34162918b1da621540e981e10c02020c2f0812703ae1004306810b014e1304116863283c31b8c27991a483bf00b40d9869d021a2a4c183837d051a1d5c9a681c1019e042c07c878b003e07740ec804303ae18343e984c5122602cc01841d795260c1c1558563004207543ab869d2492192c43f41d586fa0a341628ed31cbd074e35f87d3230604f433880a70c650746301802c82c300b43018160838b13d4867405780ae091c18581f08387156c92a82a70e5106de2ad84f1268d069e091817e83472bbc0408aec83430a4434a8138833f3f543708fdc83331a1c0114093812621b47f24197885249740fe8218831f404c06f9018830306040b3813b1fdd06067f9804d23b505a60158480803300641708804828b1b6c09c412b8256051412f825b2249051683d825d20fd04ae88e912f04ca41f2029c0531bc9025e0a281b90c0600bc19092f103660dd41a4812b0fc2180c04b81b9016a0e241a38229028a063c11e82590ab206040b480fb04924da48b382af05ba1b8a0c7c32125e206cc1ba83490256180c04b81b9016a0d1c1c482290246180c0c080fb02d209248b386e305ba08949b4816082d309ac0fd88b6812f06e405a82290fc2016404b81bd02c205e40b481ec831b04ec7fe412b86ea4bc40dc81b306420d1c3e3812b0c0213dc0c4ca9310fd04ae36d86d50bde0b1c769812b25be1d020c0c2c70d2a22da0bfcbb702ef180c59e4175a45a03cc90e41718042172a026c417009905be20a804c82cf1064026415f89c601320a9c41100990526207804c826f1034026413388160132079c4090099037e203804c813319e404c405da2c20082029c8091c9d014600b8052800f2efc01b8b1d1b5a001c6f2403781be1594278874901be496413c8499031213c417580370aca3e5435b81330226057c2c089650a824c441fe932f01e64c7c02691ab03ce043c06a805101ce016413b813703d2017427482ad0b5a104c87d405182a60524028910482bf0c4406f413381be49640c484f105d600dc2b286b70342107499780f309de1604288927f0caa4a440994153a20243dc20b8fc882670134988931f0dba026409941498832104c7e241339226039c09990df21ba104c8704133826607440ad82768277104c02640f381be09e41a3818909e20bac01b8f950d6e1b8c445858d0bfe0c9a06fd32f005900de997803681670ae40e24037806e00b2035c0b1044500de35b84f1006e4964175856502ea160201bc27104f20d1c19e8189006e017c2ed86090d3a06da01bc32305ad001e0038363005a0c3409182cf031e30d435089a3187a135c27486b70342013416f8344800f4a241b18177005a0c341ca82cf031e01ac01b889d1c72)))) (q (q (ReplayFast.packedGroup 6 0x1ee8d186d7031101b60a88157228e4cc487c405b8bda020c0178029042211dc3048469001e03f401f892308be09dc14e887521f1002e01480b3035601b400591bf234a17841088477231a11a401f8175039e016a005c06d016600a406f91c5234a178410884770c1211a401f892308be0274005406d816600a490d91c7234a1784108847703521824234803f0b06248c22f800a80b7419482d80df20c100a601480e701ba01b2014c12b01a600a401780310166029c07c85df0142208c97e83e700b64cac066807b02de3ef47f58fdd1f96096c36e80a5093605dc0928d0a80f743e4802814b228d00a6095806d01ba039c01480f880db04cc059402b805602cc00780d102d2132c036874b027e0bd403d90fe81f70344059800f005605a4265806d0e9604fc17a90f700f7056c04b402982ce04ec0738e75016600a403d932d10d63f5a014c5df0806028404d8029000503e605985df005e028441192fd265603b206ec1b301a603a405080a281a7039405980770143034c068802f031e177c03280b50062144c30180370bf2028406e86d70312046c03d922901f2029c07d83bf037e2cbc0978257018206443b5875f02e204640d8417180362a3c1a88c0e81f70a5c366813e81f300c4072800f1eaa05c44ae40dd8bf2034405a86e302fa1ac406e40a18bf200dc06880b50bbe0c1c37187ad0d621afc05080dd81ca1bda050c02f00ca02841838031031e029c06683b901f6006c553875d03060efc0df8b2f03463062069c6cf2556074c301818f0d9e062408d86dd01a60744017818f01ba03e438f8ec90ed61d7c6278a9a81f300bc0c781d501f231320ead1f51346020458740dd806200bc0c78b4501f21c7c4d18a8481a7046c0188065005e063c00d8c0f01a6075459b40d39bae03740698081116643e20eacec90ed61d7c1a88a8e83a71b3c9558065031e180c0908c0f03a330e438f8c36839b017493686488397003c07e41c98242343a0ccc6db0bf20662091c129024629f20e2c0811705070e379801a837b46fc12e92228377111444c41b98c86422c48241b78102048490d41ab836a06aa0d9c09b08ba146c05a41af80620c220cdd331220104ce072819a816704cc0598133035e401406f900e835f04cc0a4816f242906360d986088303034401584ca82fb06040be816f031905f67fb816723e902960be80a5203a05bc9124097835e06dc09b8096836f47cc07991fc836b06d409b813b23b106d68f080f323b506ce2dd80550dc506c61228a88835b06b46ee41afa3fe480406f91f4835b020408741aba3c6479c06f91dc8353000406f919680070b4c00140918122000a02bc057000505a60b480028347070c00141a1a22e000a0cdc283000500ae0158002831f1164001418992ca000a009c013000505e6172800282db0bb4001405f80be000a0b5c2a90005058641f8002828b20e4001413d8842000a097c4c3000504ae20e8002822f0fec0014101a2c6000a068c55b0005032e2788002816f157400140b58b02000a055c57f0005026e2a08002812f04ec8f840938afa000a047c0030a8210cc06c842125d2176c21180930db613c4370840301460f9c00680d107e6086492e8f35016e39a416940658372000a028c0030aba07142a086791fca421c1fd4031835e000a017c1b5000500b627a8002802300445cc4021a536000e01680311942000c301809b005e008408d8123065606f2010c60302f2026c0178559073a00840d58051037a06cc05540518c06026c0178021011e06aa001c60301360084028800300ca0a640d5802f037a0b04112808f8fba06cc0e583bd02c1019603286030391000e03286030392000c0328603059e20ec04d8143056e014409580c1005e05e40cd876d0e6e032c0b640518c060732001c6030c9e045c028808f060e0c8404d802f037a05e4001812f0399023e301808f012e0dcc2fc8679034221fa047c1b302c2180c028808f0169014608b80650c060e7c18d87dd03660584028847d0236180c04d8021027a04040178179073a08949b481aa827b180c0e54051873e3d0c18d813d0d7a06cc3ee884904020be402886d5019904f619f812d0fee0bf208bc0650c06045c1cf8f4306361afc19f812d05fa04f442441178cf2045c2fc8188822f06cc0b080b50c06023e04d802f037a05e404781ca80cb180c08b816b24660192018c031028905c636681be828b07440b840298866158c014409b835a074404d81708283037c7ec40e18912137439340a5814a05f2059c167026e04ec80040a582ce04ec804408f8ab21a2a02bc66301c200dc02f86d50fc900c6194803125561d944198347067a180c36b86cf1cf100c63bb808f0366015c107803702860abc1948603064e449c01881170165023e65080a4806b05040a2400b80162f52019c17508d6129c073803304ee4884834829d234e42a404785b7006900ce1268175034604ec8ef905d231e427c0478237031e477c10b821123ee47040aa80672292175c01941a3849a48748f49067055a0004853808f031e08440ce91c90eea018412d9358831f04845eb4175831e05d409d8137242d063e91a922101be48c2019c7ad006506068f99201009a3fea0bec181243d054e0be91da8033175c00c41338266486c8018153242504ce0c7804d026648aa0c7d00d01e6) (q (ReplayFast.packedGroup 6 0x406a00ec013003201340b780ab2469006600c8823028a1f6400e82d1003f00bc995401d8dc2051200cc0cb0289004e043801d003204ac0018433013612f4009401d9f0616f41ec4019a4ce006490e810b0fb245240a886e1020d0066803800101963a1c04383e50027045c009804b07d2164c2c786af0921002e0918ae08003000409592668003002c00080290032039c0729025213a42942228021021d0066005800100324274852816f1f79006601480b30bbe029c017800b08d6038c03b81790042043c13b8649003216e42348643045e0ee430a817d039a01ec08980d521b23f2c4a891068033029c014800b00ca02cc07183f3004201dc06880b508d633ac0d681bd200a02448cf400b8052002c032801d003e00cc03b8179006e006200fc01d0bbe0484005800101ca01f483a815b004e425a00ec00b000202cc07290a101e6426a005c001005204ec0b3800b01663eec03b8163006e019400cc1210a29002e09b813b0002048407290990bbe007c839815b004e4252000c029003a0004051817900320304097812b01ce026413b810e8003007400c800b0356000490a85d90d063cc2000c1ab003a00a4015803d0002006406f81a901422142015c0c10185000606080c30032479c90d8029003a002c01e8001005600e4915402b8052007400c800b243600ac880804123ce096c7d08fa303d6030403880a3003e167c045802f036e17fc08992df258e2a4c00987d30326013c66b402b80c2030401580bb00c200ac91591e7007a000401cca95207d00ae05184a702f200dc0328001005648040a6803b22b61dd43d6881f25ea48ea015c217114d007600c80c1005202cc2ef8065003a00ac90d9015220203b40ab87ad25fa05f40b1923b006e1b7405288a7093619fc10980390001007601480b3005e03a40239331009200fc068811125be05cc267801d00aa1bbc229403f8166177c017803e80cf219409e40498bbe1b5c0c4932d080500ae01480c1005e006402480cd02c600aa024c0290166177c060802f01d2029c00c800b0f5a4bf42638163005605f4024816f00d90126060802f01d207ac7408e831f96407c00980d50bae3b040338609011a08648c88049017d00ae36e812f02560264087802b02de110c80d402ba1f24dd406a83231891006600580c1005200ac05980e90bbe019409080330276059c00c8fc502c6053c7eb92fd006e145200cc15f26623f5c0aa817d0dae1b7480580a50cfe0062019c0b30bbe00bc0748033266201ac36b8189007f4cac20140338052058c019804d02b243da019c0b30bbe03b497e84c7024239f473f8fc90026056c0be86dd025e029404c891f202d00ae060806f0112025c01f809d01e600ac0198000813b43dc0ad814f23e64514018821701f6047201fc0c100de022404b85df094e000401590f702b600fa04bc121036a437c2ef815b004e473a019c2150086129c18190ff029e4542015c06f0112002c12d809f01e60184073802b0b9a177c0f7809d20bd00ae090806f011202b40ad80e70062053c019809722a2085c015811c8067002c0608027240e00cc82940ad8016440c2eb868301ce40ba04fc0290bba1b3c01e86d70592000401780e7013e43ac81783b904f9027e0af815b029e198404b84c9226d02763c1877f0339022603780c100fb048400f807d0112451407991508113010402d406f8242030409d813700de010400f807d00b6450a03ec155012e00bc10b81ca803f010401480710146022c01785ff02c6044408992df07b205cc5498013038206e4101801e80df00a400581eb018201bc2ef85db035609d412d81c880df002c0378137027605540ad90b321ba43d407387ad205a00cc87e406f8276057c090803f012e085c36b8181186100fe090800b0182028c01390e7239a053c89980e7099241448fd80338bae1a0a013c029014605e403882170c1211a4007812f0256009c00fc5ad0065002e060800b003e00fc03e813b026e46ec038802f011243540ad814f236a01bc89040898082167c96391b502aa448203ec03f237a03cc8e18071005e01f486b80410b3e4b1c8db8155224501f60ad814f236e448c037c031042e003c06283dc807f00fc8de804d1fd100fe09d81671fcd007e014801f0276059c01f80b301d239d473b83e7016e00bc03d817d003a056c9988fc4807f007c09d802900de020c09084790bc2084423684770c12003c4a6803f0b22009c044802f01aa4374862902d046e32aa02dc02f258d007e00f8121010601bc01485e1042211dc3048469001e00fc01382ad1955007e05980e907ce01ec0be80b102b605749988fc880170304005801f238e0f9c02d80e9202a01ec0be8157033602c202dc02f0bda01f41f380290106084423b807b0c1211a4007803f0082009c760829d013e440200fc0290182002c02d816f003e01c42ef84a7014600dc017809d042e167c36b807b0c12003c86c812f017206242c892ff027e022406a409d8016030402d816f003e177c253809d236245b405080e7208902862db82370375027601482110319007e01480e91fd617847418e81005e0f9c05b807b003a131c9988fcb01aa2a4c76081c10046071c30b801f233d00760668047022203c408992df003a004c26780bf015a1b3c231405b801603048df83e700b603a4802806d02fa) (ReplayFast.packedGroup 5 0x37840408dd6801f00b4007802f01fa42dc01380d6806b00b40048013001a009401980650c0606b2019c3b9225a44ac06f9128804b44dc89a80df2265004e36a86db00120034032802d0196135c01b802f006a00c401d803300fe0094180800b0072044c009932b2676085430192e322e2014a01cc363007200fc0a683b921b900fe8da881105c23682012c02d001a032c0198083042210b408a86610d56009201dc6d50db600340928129007605fc00980e1150629cc3c9871f150900d601880cb006a00dc36a86db001200b401e8793025a068409380810fea389a01ec1650102069c6d04035805a04940948035006207140bf40338066021201ac125006e1b5436d8009025a0684018802d019605fc0408034807700e425891f1029a43d201cd1fb029a43f201bc02f00621b5436d800900ca00b426b8039024a05ec0bf8a75025a040c0d08037173500e636a86db0012019401680cb09ae04c45788dcf1bb20c040968081020606846f383510ec2036c3f98603094604d48c585052656253201bc12502fe29d45c984890a6e0d440408ea6806b05945d887930e3e2eca012d0eb21ce037c874401d9a8a01146f4401380ba0fdc08940118b7203ac304810109290026008802d001a002436d80cf010a0194012886d015e004c379801d0772006a012c0cb005a019400680310286002436d86d500220094042802f003a0ee423980d900ea115c03980f5017a0bf406b833d231500961ab8143258e0614077930126624bec082845700f20a34951813908e6026402c4011819600c41ab805b001a00242fb85ff00c6180c01686db019e02140658031028602ac049811b00ca0094008803511fe042405740358c92004c28f86f3061e37ba008c00d004a180c01686db010a1e4c03280cb002100ce1dc801c8023040400e801100a602541dc855704ae06543b587f103ce37bc1478ddc804b1b5436d8115062a082c0344009819600c401680e5035e00240b980f701ea02ac04980250c2e11ca006c02d24ce00b4006803324ba012c39a86d5012605ac08b884301b2176c028886d0cee444c0cb4033801a0582015c12500210036016800d019600b4411400d801a4972014c029228a04347ed4029805205240b791428033017405b802b003a1b6c36a86e1019e019404283b900361bcc00c85b9108621b40b5846f01d6192c290874103b500ae00780fd004f1b6c37081151d82009c02180c9052202a40ed84730bb600f2014c1411fad007600e8152804f0b1c164837b0315007600e80df02de3fc200ecfef02924762009c013003300d4933925d0096045a009c0130032007480b813b0156))) (q (ReplayFast.packedGroup 4 0x61c21b80070c0606641a380c7028d001e018800700461a1c19f81a10029001e43d8014800b002401680cb1046005c05b83e700221b5418086db0026003c03284670032002c1a585290922006c0028015019600bc1668006800b4b2c15a80048037002401680cb07ce004436a830100ca015c33380310765002e36d8019005a032c00483e700221b54180882300ee003c006806509ae45c406380150c06006c0178131001600f408f932b0072052c873401b824a04a459a401982021d0c05740158056014a009c011001e00b4065800907ce01941a986eb0dd20d3428e82fb002611ac2f281a500c617e41668052802700b400480cb0a4a147413740118fb20022007c02d019600241f386d50602208c05186db001e019426b802f2656273c0b7819f1fc63efc7f08fd1093603fc16d8d7e801f00240069133005a032c05188231fae055c00f90b280130034032802d00121b540098029004a00cc007914f0022180c108830122420b6c6c24011805a00340048013001e1b6c8a680250066019400a8011015e070c8a440158daa00348a786db229a019401680cb002a006c37991490cf219448a587091bc200740178018801f00b4004800d002600a401280330daa1b6c0328035001e037c8ab9159035a005400d86f322a619e432891550e12) (q (ReplayFast.packedGroup 2 0x24003800300be0002004c00302c5001e03288a70006181c00040058006180400040038dc20014006802d0196000c0048051000e0e1c0478924800f00140068006801310cc05b826f02d5001e001802102da038c033400581560044007802d019600241f380650db61b5403b85df060202dc002865104de) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36028 : (runProg 6 (evenMask 217) (s36028,get4 s36028 0) p36028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h88 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,Z6839,(R u1 Z3 1)⟩,⟨Z985,Z4588,(R Z7705 u104 104),Z985⟩,⟨(R u103 Z1809 103),(R Z5357 u20 20),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z5772 u106 106),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4146,Z7082,(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5069 u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5455,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z6002,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4280 u20 20),(R Z7265 u104 104),(R u12 Z471 12)⟩,⟨Z1410,Z5155,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z5553,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3207 u128 128),Z6252,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z696,(R Z4454 u56 56),Z7513,Z696⟩,⟨(R u93 Z1534 93),Z5248,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5657,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3498,Z6550,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,Z6876,(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),(R Z4651 u106 106),Z7749,(R u29 Z1057 29)⟩,⟨Z1848,(R Z5377 u20 20),Z1848,Z1848⟩,⟨(R Z2760 u56 56),(R Z5801 u106 106),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z267,(R Z4176 u56 56),(R Z7137 u104 104),Z267⟩,⟨Z1316,Z5089,Z1316,Z1316⟩,⟨Z2159,Z5476,Z2159,Z2159⟩,⟨(R Z2997 u106 106),Z6058,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z517 12),Z4326,Z7322,(R u12 Z517 12)⟩,⟨(R u124 Z1452 124),Z5182,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),(R Z5582 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3274 64),Z6374,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4487 u106 106),(R Z7542 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),Z5271,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z5687 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3570,(R Z6602 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,Z6956,(R u65 Z63 65)⟩,⟨Z1117,Z4686,Z7824,Z1117⟩,⟨Z1931,(R Z5407 u20 20),Z1931,Z1931⟩,⟨Z2780,(R Z5845 u106 106),Z2780,Z2780⟩⟩,⟨⟨Z300,Z4211,(R Z7203 u88 88),Z300⟩,⟨Z1353,Z5113,Z1353,Z1353⟩,⟨Z2220,(R Z5505 u56 56),Z2220,Z2220⟩,⟨Z3037,Z6126,Z3037,Z3037⟩⟩,⟨⟨(R Z560 u76 76),Z4370,Z7351,(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5203 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z5604 u56 56),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3353,Z6434,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4519,Z7592,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5301,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R Z5710 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,(R Z6752 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,Z7002,(R u1 Z100 1)⟩,⟨Z1160,(R Z4719 u56 56),Z1160,Z1160⟩,⟨(R Z1974 u104 104),Z5432,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,Z5962,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z380 72),Z4246,(R Z7231 u88 88),(R u72 Z380 72)⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨(R u12 Z2249 12),Z5532,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 (R u116 Z3098 116) 124),Z6193,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4418,Z7378,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5225,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z5634 u56 56) u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3454,Z6496,Z3454,Z3454⟩⟩,⟨⟨Z929,Z4550,(R (R Z7652 u88 88) u104 104),Z929⟩,⟨Z1751,(R Z5331 u20 20),Z1751,Z1751⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z5737 u106 106),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3671,Z6776,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z6845,(R u1 Z8 1)⟩,⟨Z1018,Z4599,Z7713,Z1018⟩,⟨Z1820,(R Z5362 u20 20),Z1820,Z1820⟩,⟨(R u116 Z2677 116),Z5777,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u72 Z186 72),Z4152,Z7086,(R u72 Z186 72)⟩,⟨(R u29 Z1255 29),(R Z5074 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5460 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6014,Z2946,Z2946⟩⟩,⟨⟨Z478,(R (R Z4298 u20 20) u56 56),Z7275,Z478⟩,⟨Z1414,Z5160,Z1414,Z1414⟩,⟨(R u45 Z2308 45),Z5558,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3216 64),Z6266,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z714,Z4464,Z7522,Z714⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z5662,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3505,Z6564,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z6903,Z35⟩,⟨(R u93 Z1082 93),(R (R Z4658 u56 56) u106 106),Z7761,(R u93 Z1082 93)⟩,⟨Z1859,(R Z5385 u20 20),Z1859,Z1859⟩,⟨Z2768,Z5806,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z276 72),Z4186,Z7153,(R u72 Z276 72)⟩,⟨Z1327,Z5093,Z1327,Z1327⟩,⟨Z2189,(R Z5489 u106 106),Z2189,Z2189⟩,⟨(R Z3020 u60 60),(R Z6070 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4332,(R Z7333 u88 88),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),(R Z5188 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z5588,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z6390,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z806 80),Z4494,Z7549,(R u80 Z806 80)⟩,⟨(R u93 Z1591 93),Z5276,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z5692 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,(R Z6618 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z6973 u88 88),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z4692,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R (R Z5413 u20 20) u56 56),Z1943,Z1943⟩,⟨Z2784,(R Z5852 u106 106),Z2784,Z2784⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4216,(R Z7207 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,Z5117,Z1357,Z1357⟩,⟨Z2235,Z5512,Z2235,Z2235⟩,⟨Z3043,Z6154,Z3043,Z3043⟩⟩,⟨⟨Z564,Z4378,Z7357,Z564⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z5612,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,(R Z6454 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z883,(R Z4528 u106 106),(R Z7607 u104 104),Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5308 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z5715,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,(R Z6756 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,Z7017,(R u1 Z104 1)⟩,⟨Z1172,Z4732,Z1172,Z1172⟩,⟨(R u103 Z2019 103),Z5437,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),Z5978,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4251,Z7239,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1384,Z5137,Z1384,Z1384⟩,⟨(R u12 Z2257 12),Z5537,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6202 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z618,Z4426,Z7492,Z618⟩,⟨(R u29 Z1506 29),Z5233,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5639 u56 56),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3460,Z6506,Z3460,Z3460⟩⟩,⟨⟨Z934,Z4556,(R (R Z7662 u88 88) u104 104),Z934⟩,⟨(R Z1762 u106 106),(R Z5338 u20 20),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2615 113),Z5742,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3689,(R Z6810 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z6851,(R u65 Z22 65)⟩,⟨(R u116 Z1025 116),(R Z4608 u56 56),Z7725,(R u116 Z1025 116)⟩,⟨Z1827,(R Z5367 u20 20),Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z5782,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4163 u106 106),Z7093,(R u1 Z206 1)⟩,⟨(R u93 Z1287 93),(R Z5078 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),(R Z5466 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2970 u60 60),Z6034,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4308 u20 20),(R Z7308 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5172 u106 106),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z5570 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,Z6278,Z3255,Z3255⟩⟩,⟨⟨(R Z745 u16 16),Z4470,Z7528,(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z5668 u56 56),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,Z6576,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z6918,(R u1 Z39 1)⟩,⟨Z1096,(R Z4668 u106 106),Z7777,Z1096⟩,⟨Z1871,(R (R Z5397 u20 20) u106 106),Z1871,Z1871⟩,⟨Z2772,(R Z5812 u56 56),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z286 72),Z4194,Z7177,(R u72 Z286 72)⟩,⟨Z1333,(R Z5098 u56 56),Z1333,Z1333⟩,⟨Z2209,Z5494,Z2209,Z2209⟩,⟨(R u124 Z3028 124),Z6086,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z550,(R Z4343 u106 106),(R Z7341 u88 88),Z550⟩,⟨(R u29 Z1473 29),(R Z5194 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z5594 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,Z6408,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z813 80),(R Z4500 u56 56),(R Z7571 u88 88),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),Z5283,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z5697,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,Z6674,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z6982,(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),Z4702,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,Z5419,Z1948,Z1948⟩,⟨Z2805,(R Z5859 u56 56),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z332 72),(R Z4227 u106 106),Z7213,(R u72 Z332 72)⟩,⟨Z1362,Z5122,Z1362,Z1362⟩,⟨Z2239,Z5520,Z2239,Z2239⟩,⟨(R u124 Z3081 124),Z6172,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4388,(R Z7362 u104 104),(R u12 Z573 12)⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z5618 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3385,(R (R Z6462 u88 88) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z907 u20 20),Z4534,(R Z7636 u88 88),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5314 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z5720,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3641,Z6766,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,Z7042,(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z5060,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5442,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2831,Z5986,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z440 65),(R Z4258 u20 20),Z7245,(R u65 Z440 65)⟩,⟨Z1394,Z5142,Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z5542,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3158,Z6214,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4434,(R Z7502 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z5238,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u64 Z2441 64),Z5645,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3465,Z6522,Z3465,Z3465⟩⟩,⟨⟨(R Z960 u20 20),Z4566,Z7688,(R Z960 u20 20)⟩,⟨(R Z1787 u39 39),(R Z5346 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2660 116),(R Z5749 u56 56),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3708,(R Z6820 u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z6860 u104 104),(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),Z4618,Z7738,(R Z1036 u88 88)⟩,⟨Z1836,(R Z5372 u20 20),Z1836,Z1836⟩,⟨Z2731,(R Z5796 u106 106),Z2731,Z2731⟩⟩,⟨⟨Z255,Z4170,Z7128,Z255⟩,⟨Z1304,(R (R Z5084 u20 20) u56 56),Z1304,Z1304⟩,⟨Z2152,Z5471,Z2152,Z2152⟩,⟨(R u124 Z2983 124),Z6048,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4316,(R Z7312 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1444,(R Z5177 u106 106),Z1444,Z1444⟩,⟨(R u109 Z2318 109),Z5576,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3261 u128 128),Z6358,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4476,Z7534,(R Z749 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5264 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z5674,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,Z6588,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,Z6949,(R u1 Z43 1)⟩,⟨Z1108,Z4675,(R Z7800 u104 104),Z1108⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5402 u20 20) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,(R (R Z5839 u56 56) u106 106),Z2776,Z2776⟩⟩,⟨⟨Z291,Z4204,Z7181,Z291⟩,⟨Z1347,Z5104,Z1347,Z1347⟩,⟨Z2214,(R Z5499 u56 56),Z2214,Z2214⟩,⟨(R u124 Z3032 124),Z6114,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z556,(R Z4356 u56 56),Z7346,Z556⟩,⟨(R u29 Z1479 29),(R Z5198 u20 20),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2336 45),Z5599,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,Z6416,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4511,Z7581,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u64 Z1624 64),(R Z5296 u106 106),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z5703 u56 56),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3613,Z6690,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R Z6993 u104 104),(R u1 Z90 1)⟩,⟨Z1152,(R Z4714 u56 56),Z1152,Z1152⟩,⟨Z1970,(R Z5427 u56 56),Z1970,Z1970⟩,⟨(R u103 Z2816 103),Z5868,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4235,Z7220,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1368,Z5127,Z1368,Z1368⟩,⟨Z2243,Z5527,Z2243,Z2243⟩,⟨(R u124 Z3088 124),(R Z6186 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4403,Z7368,(R u12 Z580 12)⟩,⟨(R u93 Z1498 93),Z5220,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z5623,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3434,(R Z6478 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z923,(R Z4540 u56 56),(R Z7643 u88 88),Z923⟩,⟨Z1734,(R Z5322 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R Z5732 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3647,Z6770,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,Z7054,(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5064,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2029 103),(R Z5450 u56 56),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u116 Z2867 116),Z5994,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z455,(R Z4270 u20 20),Z7250,Z455⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨(R u45 Z2298 45),(R Z5547 u56 56),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3201,Z6238,Z3201,Z3201⟩⟩,⟨⟨(R Z692 u16 16),Z4446,(R Z7507 u88 88),(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5243 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2452 64),Z5652,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3491,(R Z6538 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z969,(R Z4575 u56 56),Z7694,Z969⟩,⟨(R u103 Z1796 103),(R Z5351 u20 20),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 (R u116 Z2665 116) 124),Z5760,(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩,⟨Z3715,Z6830,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R Z6840 u104 104),(R u1 Z4 1)⟩,⟨Z986,(R Z4594 u106 106),(R Z7707 u104 104),Z986⟩,⟨Z1815,(R Z5358 u20 20),Z1815,Z1815⟩,⟨(R u124 (R u116 Z2672 116) 124),(R Z5773 u106 106),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩⟩,⟨⟨(R u72 Z174 72),Z4147,(R Z7083 u88 88),(R u72 Z174 72)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5071,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5457 u106 106),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2927 113),Z6004,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4290 u20 20),(R Z7270 u104 104),(R u12 Z472 12)⟩,⟨Z1411,Z5156,Z1411,Z1411⟩,⟨(R u45 Z2304 45),Z5554,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3208 u128 128),Z6254,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4456 u56 56),(R Z7514 u104 104),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),Z5249,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z5658,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,Z6552,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,Z6887,(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R Z4652 u106 106),Z7750,(R u93 Z1070 93)⟩,⟨(R u116 Z1852 116),(R (R Z5378 u20 20) u56 56),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2762,Z5802,Z2762,Z2762⟩⟩,⟨⟨(R Z269 u8 8),Z4182,Z7138,(R Z269 u8 8)⟩,⟨Z1321,Z5090,Z1321,Z1321⟩,⟨Z2160,(R Z5477 u56 56),Z2160,Z2160⟩,⟨Z2999,Z6062,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z518 12),Z4327,(R Z7324 u104 104),(R u12 Z518 12)⟩,⟨(R u124 Z1454 124),(R Z5183 u56 56),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2324 109),(R Z5583 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3280 64),Z6382,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4488 u106 106),(R Z7543 u104 104),(R u80 Z758 80)⟩,⟨(R u93 Z1582 93),Z5272,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R Z5688 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R Z6604 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3856,Z6957,(R u65 Z64 65)⟩,⟨Z1119,Z4687,Z7825,Z1119⟩,⟨Z1936,(R (R Z5408 u20 20) u56 56),Z1936,Z1936⟩,⟨Z2781,(R Z5846 u106 106),Z2781,Z2781⟩⟩,⟨⟨Z314,Z4212,Z7204,Z314⟩,⟨Z1354,Z5114,Z1354,Z1354⟩,⟨Z2223,Z5508,Z2223,Z2223⟩,⟨Z3038,Z6130,Z3038,Z3038⟩⟩,⟨⟨(R Z561 u76 76),Z4374,Z7353,(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5204 u20 20) u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z5606,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,Z6442,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4520,(R Z7597 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5302,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z5711,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z6753,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3892,Z7004,(R u1 Z101 1)⟩,⟨Z1161,(R Z4720 u56 56),Z1161,Z1161⟩,⟨Z1975,Z5433,Z1975,Z1975⟩,⟨(R u103 Z2821 103),Z5963,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4247,(R Z7233 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1381,Z5133,Z1381,Z1381⟩,⟨(R u12 Z2251 12),Z5533,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6194,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4422,Z7390,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5226,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5636 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3455,Z6498,Z3455,Z3455⟩⟩,⟨⟨Z931,Z4551,(R Z7653 u88 88),Z931⟩,⟨(R Z1759 u106 106),(R (R Z5333 u20 20) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2612 113),Z5738,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,Z6777,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z6846,(R u1 Z18 1)⟩,⟨(R u116 Z1019 116),Z4603,Z7714,(R u116 Z1019 116)⟩,⟨Z1822,(R Z5363 u20 20),Z1822,Z1822⟩,⟨Z2681,Z5778,Z2681,Z2681⟩⟩,⟨⟨(R Z191 u76 76),Z4155,(R Z7087 u104 104),(R Z191 u76 76)⟩,⟨(R u29 Z1267 29),(R Z5075 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z5462,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2956,Z6022,Z2956,Z2956⟩⟩,⟨⟨Z491,(R (R Z4300 u20 20) u56 56),Z7284,Z491⟩,⟨(R u12 Z1416 12),(R Z5161 u56 56),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2309 45),(R Z5566 u106 106),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3217 64),Z6267,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z715,Z4466,(R Z7523 u104 104),Z715⟩,⟨(R u29 Z1554 29),(R Z5254 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),(R Z5665 u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3506,(R Z6570 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R Z6905 u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z4659 u56 56) u106 106),(R Z7769 u104 104),(R u93 Z1083 93)⟩,⟨(R u116 Z1860 116),(R (R Z5386 u20 20) u56 56),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2769,(R Z5807 u56 56),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z277 72),Z4187,Z7165,(R u72 Z277 72)⟩,⟨Z1328,(R Z5095 u106 106),Z1328,Z1328⟩,⟨Z2197,(R (R Z5490 u56 56) u106 106),Z2197,Z2197⟩,⟨(R Z3021 u60 60),Z6074,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z524,Z4334,(R Z7334 u88 88),Z524⟩,⟨(R u29 Z1469 29),(R Z5189 u56 56),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z5589,Z2329,Z2329⟩,⟨Z3319,Z6394,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z807 80),Z4495,Z7550,(R u80 Z807 80)⟩,⟨(R u93 Z1592 93),(R Z5278 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z5693,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3579,Z6634,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z6974 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),(R Z4694 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,(R (R Z5414 u20 20) u56 56),Z1945,Z1945⟩,⟨Z2785,(R Z5853 u56 56),Z2785,Z2785⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4218,Z7208,(R (R Z324 u8 8) u39 39)⟩,⟨Z1358,Z5118,Z1358,Z1358⟩,⟨Z2236,Z5516,Z2236,Z2236⟩,⟨Z3044,Z6156,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z567 12),Z4382,Z7358,(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z5613 u56 56),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3378,(R Z6456 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z900,Z4530,Z7625,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5309 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z5716,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z6757,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4126 u20 20),Z7029,(R u65 Z115 65)⟩,⟨Z1187,(R Z5057 u20 20),Z1187,Z1187⟩,⟨(R u103 Z2022 103),Z5438,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2828,Z5980,Z2828,Z2828⟩⟩,⟨⟨Z406,Z4252,(R Z7240 u104 104),Z406⟩,⟨Z1385,Z5138,Z1385,Z1385⟩,⟨(R u12 Z2260 12),(R Z5538 u56 56),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6206,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4427,(R Z7493 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5234,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5641,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3462,Z6514,Z3462,Z3462⟩⟩,⟨⟨Z936,(R Z4563 u106 106),(R Z7668 u88 88),Z936⟩,⟨(R Z1763 u106 106),(R Z5339 u20 20),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2616 113),(R Z5743 u56 56),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3690,Z6811,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z6853,(R u65 Z23 65)⟩,⟨(R u116 Z1030 116),Z4614,(R Z7733 u104 104),(R u116 Z1030 116)⟩,⟨Z1829,(R Z5368 u20 20),Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z5784 u56 56),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4164 u106 106),(R Z7107 u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z5079 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2138,Z5467,Z2138,Z2138⟩,⟨(R u124 Z2973 124),Z6035,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4310 u20 20),Z7309,(R (R Z508 u76 76) u106 106)⟩,⟨Z1440,(R Z5173 u106 106),Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R Z5571 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),Z6350,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4471,Z7529,(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z5670,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z6582,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,Z6946,(R u1 Z40 1)⟩,⟨Z1101,(R Z4670 u106 106),Z7789,Z1101⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5398 u20 20) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,(R Z5813 u56 56),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z287 72),Z4195,Z7178,(R u72 Z287 72)⟩,⟨Z1341,Z5100,Z1341,Z1341⟩,⟨Z2210,(R Z5495 u56 56),Z2210,Z2210⟩,⟨(R u124 Z3029 124),Z6090,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z551,Z4350,Z7343,Z551⟩,⟨(R u29 Z1474 29),(R Z5195 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z5596,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,Z6410,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4506,(R Z7576 u88 88),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1604,Z5284,Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z5698 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,Z6678,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3876,(R Z6984 u104 104),Z87⟩,⟨Z1148,Z4703,Z1148,Z1148⟩,⟨Z1949,Z5420,Z1949,Z1949⟩,⟨(R (R Z2808 u39 39) u56 56),Z5862,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4230,Z7216,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1363,(R Z5123 u56 56),Z1363,Z1363⟩,⟨Z2240,Z5521,Z2240,Z2240⟩,⟨(R u124 Z3082 124),Z6178,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4394 u106 106),Z7365,(R u12 Z574 12)⟩,⟨(R u93 Z1495 93),Z5216,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z5619,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3386,(R Z6466 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z908,Z4535,(R Z7638 u88 88),Z908⟩,⟨Z1712,(R Z5317 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z5721 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3642,(R Z6767 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,Z7043,(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5061,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5443,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2832 103),Z5988,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4260 u20 20),Z7246,(R u65 Z441 65)⟩,⟨Z1395,Z5143,Z1395,Z1395⟩,⟨(R u124 Z2276 124),(R Z5544 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u64 Z3169 64),Z6215,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4442 u106 106),(R Z7503 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5240 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2443 64),Z5646,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3467,Z6526,Z3467,Z3467⟩⟩,⟨⟨Z962,Z4568,(R Z7689 u104 104),Z962⟩,⟨(R Z1788 u39 39),(R Z5347 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2661 116),Z5752,(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3710,(R (R Z6821 u88 88) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z6864,(R u65 Z27 65)⟩,⟨Z1042,Z4619,(R Z7741 u104 104),Z1042⟩,⟨Z1840,(R Z5373 u20 20),Z1840,Z1840⟩,⟨Z2734,(R Z5797 u106 106),Z2734,Z2734⟩⟩,⟨⟨Z256,Z4171,(R Z7129 u104 104),Z256⟩,⟨Z1307,(R Z5086 u20 20),Z1307,Z1307⟩,⟨Z2156,Z5472,Z2156,Z2156⟩,⟨(R u124 Z2985 124),Z6050,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z512,Z4318,Z7313,Z512⟩,⟨(R u124 Z1446 124),Z5178,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),(R Z5577 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z6362,Z3263,Z3263⟩⟩,⟨⟨Z750,Z4478,Z7536,Z750⟩,⟨(R u29 Z1568 29),Z5266,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z5675,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z6590,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3850,Z6950,(R u1 Z44 1)⟩,⟨Z1111,(R Z4678 u56 56),(R Z7801 u104 104),Z1111⟩,⟨Z1924,(R Z5403 u20 20),Z1924,Z1924⟩,⟨Z2777,(R Z5841 u106 106),Z2777,Z2777⟩⟩,⟨⟨Z292,Z4206,Z7183,Z292⟩,⟨Z1348,(R Z5108 u106 106),Z1348,Z1348⟩,⟨Z2215,Z5501,Z2215,Z2215⟩,⟨(R u124 Z3033 124),Z6116,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z557,Z4362,Z7348,Z557⟩,⟨(R u29 Z1483 29),(R Z5199 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),(R Z5601 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z6418 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4514,Z7588,(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1627 u16 16),(R Z5297 u106 106),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z5704 u56 56),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3614,Z6738,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,Z6994,(R u1 Z91 1)⟩,⟨Z1154,(R Z4715 u56 56),Z1154,Z1154⟩,⟨(R Z1971 u104 104),Z5429,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,(R Z5871 u56 56),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z342 103),(R Z4238 u56 56),(R Z7227 u88 88),(R u103 Z342 103)⟩,⟨Z1369,Z5128,Z1369,Z1369⟩,⟨Z2244,(R Z5528 u56 56),Z2244,Z2244⟩,⟨(R u124 (R u116 Z3092 116) 124),Z6190,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4406 u56 56),(R Z7370 u104 104),(R u12 Z581 12)⟩,⟨(R u93 Z1499 93),Z5221,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z5624,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3437,(R Z6482 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z924,Z4546,(R (R Z7644 u88 88) u104 104),Z924⟩,⟨Z1735,(R (R Z5323 u20 20) u56 56),Z1735,Z1735⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z5733 u106 106),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3649,(R Z6771 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,Z7055,(R u65 Z129 65)⟩,⟨Z1203,(R Z5066 u106 106),Z1203,Z1203⟩,⟨Z2041,Z5452,Z2041,Z2041⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z5996,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z459,(R Z4274 u20 20),Z7252,Z459⟩,⟨Z1407,(R Z5150 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z5549,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,Z6242,Z3202,Z3202⟩⟩,⟨⟨(R Z693 u16 16),Z4448,(R Z7508 u88 88),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z5245,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),Z5653,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3493,(R Z6540 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z979,(R Z4576 u56 56),Z7695,Z979⟩,⟨(R u103 Z1798 103),(R Z5352 u20 20),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u116 Z2667 116),(R Z5768 u106 106),(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3716,(R Z6831 u104 104),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z6841,(R u1 Z6 1)⟩,⟨Z988,(R Z4595 u106 106),(R Z7709 u104 104),Z988⟩,⟨Z1818,(R (R Z5359 u20 20) u56 56),Z1818,Z1818⟩,⟨(R u116 Z2673 116),Z5774,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u72 Z179 72),Z4148,Z7084,(R u72 Z179 72)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5072,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5458,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2928 113),Z6010,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z474 12),(R Z4294 u20 20),Z7273,(R u12 Z474 12)⟩,⟨Z1412,(R Z5158 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2305 45),(R Z5555 u56 56),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,Z6258,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z709 80),Z4462,Z7515,(R u80 Z709 80)⟩,⟨(R u93 Z1536 93),(R Z5251 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),(R Z5659 u56 56),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,Z6554,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,Z6894,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R Z4654 u106 106),Z7751,(R u93 Z1076 93)⟩,⟨(R u116 Z1854 116),(R Z5381 u20 20),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2763,(R Z5803 u56 56),Z2763,Z2763⟩⟩,⟨⟨(R Z270 u8 8),Z4183,(R Z7145 u104 104),(R Z270 u8 8)⟩,⟨Z1322,Z5091,Z1322,Z1322⟩,⟨Z2161,Z5479,Z2161,Z2161⟩,⟨Z3018,Z6066,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z519 12),Z4328,Z7328,(R u12 Z519 12)⟩,⟨(R u124 Z1457 124),Z5185,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2325 109),Z5586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6384,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨Z776,Z4491,(R Z7544 u104 104),Z776⟩,⟨(R u93 Z1583 93),(R Z5273 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R Z5689 u56 56) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,(R Z6610 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3857,Z6964,(R u65 Z65 65)⟩,⟨Z1120,Z4688,Z7844,Z1120⟩,⟨Z1937,(R Z5410 u20 20),Z1937,Z1937⟩,⟨Z2782,(R (R Z5848 u56 56) u106 106),Z2782,Z2782⟩⟩,⟨⟨(R Z321 u8 8),Z4214,Z7205,(R Z321 u8 8)⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨Z2224,Z5510,Z2224,Z2224⟩,⟨Z3041,(R Z6138 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z562 u76 76),Z4375,(R Z7354 u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5206 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z5607,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,(R Z6450 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4526 u106 106),Z7598,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5303 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z5712,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z6754,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R Z7009 u104 104),(R u1 Z102 1)⟩,⟨Z1167,Z4730,Z1167,Z1167⟩,⟨(R Z1976 u104 104),Z5434,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2822,Z5966,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4248,(R Z7234 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1382,(R Z5134 u56 56),Z1382,Z1382⟩,⟨Z2253,(R Z5535 u106 106),Z2253,Z2253⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6198,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4424,Z7490,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5230,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),(R Z5637 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3456,Z6500,Z3456,Z3456⟩⟩,⟨⟨Z932,Z4552,(R Z7655 u88 88),Z932⟩,⟨(R Z1760 u106 106),(R Z5334 u20 20),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2613 113),(R Z5739 u56 56),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3674,(R Z6798 u104 104),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z6848 u104 104),(R u65 Z19 65)⟩,⟨Z1023,Z4604,Z7715,Z1023⟩,⟨Z1823,(R Z5364 u20 20),Z1823,Z1823⟩,⟨(R u49 Z2682 49),(R Z5779 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z4156,Z7088,Z194⟩,⟨(R u93 Z1281 93),(R Z5076 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5463,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6024,Z2965,Z2965⟩⟩,⟨⟨Z502,(R Z4306 u20 20),Z7285,Z502⟩,⟨(R u12 Z1419 12),Z5163,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),(R Z5567 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3218 64),Z6268,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z722,Z4467,Z7524,Z722⟩,⟨(R u29 Z1555 29),Z5256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z5666,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z6572 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z6907,(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R Z4666 u106 106),(R Z7771 u104 104),(R u93 Z1088 93)⟩,⟨(R u116 Z1864 116),(R Z5388 u20 20),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2770,Z5809,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z284 72),Z4188,Z7175,(R u72 Z284 72)⟩,⟨Z1329,Z5096,Z1329,Z1329⟩,⟨Z2198,(R Z5492 u106 106),Z2198,Z2198⟩,⟨(R Z3023 u60 60),Z6082,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z528,Z4336,(R (R Z7335 u88 88) u104 104),Z528⟩,⟨(R u29 Z1470 29),Z5192,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),(R Z5591 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R Z6402 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4498 u56 56),Z7559,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1593 93),Z5279,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z5694 u56 56),Z2522,Z2522⟩,⟨Z3581,Z6638,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R Z6975 u88 88),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),(R Z4695 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,(R Z5417 u20 20),Z1946,Z1946⟩,⟨Z2786,Z5856,Z2786,Z2786⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4220,Z7210,(R (R Z325 u8 8) u39 39)⟩,⟨Z1359,(R Z5120 u106 106),Z1359,Z1359⟩,⟨Z2237,(R Z5517 u56 56),Z2237,Z2237⟩,⟨Z3045,Z6170,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z568 12),Z4384,Z7359,(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),Z5211,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z5615,Z2382,Z2382⟩,⟨Z3382,(R Z6458 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z904 u20 20),Z4531,(R Z7633 u88 88),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z5718 u106 106),Z2575,Z2575⟩,⟨Z3637,Z6759,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4128 u20 20),Z7039,(R u65 Z116 65)⟩,⟨Z1192,Z5058,Z1192,Z1192⟩,⟨(R u103 Z2023 103),(R Z5439 u56 56),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),(R Z5982 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4254 u20 20),Z7241,(R u1 Z408 1)⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨(R Z2263 u60 60),Z5540,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6207,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4428,Z7494,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5236,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z5642,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,Z6518,Z3463,Z3463⟩⟩,⟨⟨(R Z957 u20 20),(R Z4564 u106 106),(R Z7679 u88 88),(R Z957 u20 20)⟩,⟨Z1765,(R Z5343 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z5745,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3691,(R Z6818 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z6856 u104 104),(R u65 Z24 65)⟩,⟨(R u116 Z1031 116),Z4615,Z7734,(R u116 Z1031 116)⟩,⟨Z1831,(R (R Z5369 u20 20) u56 56),Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R Z5785 u56 56),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z4166,Z7118,Z244⟩,⟨(R u93 Z1293 93),(R (R Z5081 u20 20) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5468,Z2150,Z2150⟩,⟨(R u124 Z2976 124),Z6038,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4312 u20 20),Z7310,(R (R Z509 u76 76) u106 106)⟩,⟨Z1441,(R (R Z5174 u56 56) u106 106),Z1441,Z1441⟩,⟨(R u109 Z2316 109),Z5572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3259 u128 128),(R Z6354 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4472,(R Z7531 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5261 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z5671,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z6584,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R Z6947 u88 88),(R u1 Z41 1)⟩,⟨Z1102,(R Z4671 u106 106),(R Z7798 u104 104),Z1102⟩,⟨(R u109 Z1905 109),(R (R (R Z5399 u20 20) u56 56) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z5816,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z288 72),Z4198,Z7179,(R u72 Z288 72)⟩,⟨Z1343,Z5101,Z1343,Z1343⟩,⟨Z2211,Z5497,Z2211,Z2211⟩,⟨(R u124 Z3030 124),Z6094,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z554,Z4351,Z7344,Z554⟩,⟨(R u29 Z1476 29),(R Z5196 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),Z5597,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z6412,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4508,Z7578,(R u80 (R u72 Z818 72) 80)⟩,⟨Z1606,(R Z5292 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z5700,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3594,Z6682,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z6987,Z88⟩,⟨Z1149,Z4706,Z1149,Z1149⟩,⟨Z1950,Z5421,Z1950,Z1950⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z5864 u56 56),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u72 Z334 72),Z4231,Z7217,(R u72 Z334 72)⟩,⟨Z1364,Z5125,Z1364,Z1364⟩,⟨Z2241,Z5522,Z2241,Z2241⟩,⟨(R u124 (R u116 Z3086 116) 124),Z6182,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4399,Z7366,(R u12 Z575 12)⟩,⟨(R u93 Z1496 93),Z5217,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z5620,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3432,(R Z6474 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z920,(R Z4538 u56 56),(R Z7639 u88 88),Z920⟩,⟨Z1723,(R Z5318 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z5723,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3644,Z6768,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R Z7045 u104 104),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z5062,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5448,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2833 103),Z5990,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u20 20),Z7248,(R u65 Z446 65)⟩,⟨Z1396,(R Z5144 u56 56),Z1396,Z1396⟩,⟨(R u124 Z2285 124),Z5545,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 Z3173 64),Z6218,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4443 u106 106),(R (R Z7504 u88 88) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5241,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u64 Z2447 64),(R Z5648 u56 56),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3488,Z6534,Z3488,Z3488⟩⟩,⟨⟨Z967,Z4571,Z7690,Z967⟩,⟨Z1789,(R (R Z5348 u20 20) u56 56),Z1789,Z1789⟩,⟨(R u124 (R u116 Z2662 116) 124),(R Z5754 u106 106),(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩,⟨Z3712,(R Z6822 u88 88),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,Z6866,(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z4620,(R Z7743 u104 104),(R u29 Z1044 29)⟩,⟨Z1846,(R (R Z5375 u20 20) u106 106),Z1846,Z1846⟩,⟨Z2754,(R (R Z5798 u56 56) u106 106),Z2754,Z2754⟩⟩,⟨⟨Z264,(R Z4174 u56 56),Z7130,Z264⟩,⟨Z1309,(R Z5087 u20 20),Z1309,Z1309⟩,⟨Z2157,(R Z5474 u106 106),Z2157,Z2157⟩,⟨(R u124 Z2987 124),(R Z6054 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4319,(R Z7320 u88 88),(R u12 Z513 12)⟩,⟨(R u124 Z1448 124),(R Z5179 u56 56),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2320 109),Z5579,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3267 64),Z6366,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4480,Z7537,(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z5267,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R Z5676 u56 56),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,Z6594,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3852,(R Z6951 u104 104),(R u1 Z45 1)⟩,⟨Z1114,(R Z4679 u56 56),(R Z7808 u104 104),Z1114⟩,⟨Z1925,(R (R Z5404 u20 20) u56 56),Z1925,Z1925⟩,⟨Z2778,(R Z5842 u106 106),Z2778,Z2778⟩⟩,⟨⟨Z293,Z4207,Z7185,Z293⟩,⟨Z1350,Z5110,Z1350,Z1350⟩,⟨Z2217,Z5502,Z2217,Z2217⟩,⟨(R u124 Z3034 124),Z6118,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z558,Z4366,Z7349,Z558⟩,⟨(R u93 Z1484 93),(R (R Z5201 u20 20) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z5602,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,Z6422,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4515,(R Z7589 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1638 80),Z5298,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z5707,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3615,Z6741,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,Z6996,(R u1 Z92 1)⟩,⟨Z1155,(R Z4716 u56 56),Z1155,Z1155⟩,⟨(R Z1972 u104 104),Z5430,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2818,Z5954,Z2818,Z2818⟩⟩,⟨⟨(R u103 Z345 103),(R Z4239 u56 56),(R Z7228 u88 88),(R u103 Z345 103)⟩,⟨Z1370,Z5129,Z1370,Z1370⟩,⟨(R u12 Z2246 12),Z5530,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 (R u116 Z3093 116) 124),Z6191,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4408 u56 56),(R Z7373 u104 104),(R u12 Z585 12)⟩,⟨Z1500,Z5223,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5632 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3451,(R Z6486 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z926,Z4547,(R Z7645 u88 88),Z926⟩,⟨Z1736,(R Z5328 u20 20),Z1736,Z1736⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z5734 u56 56) u106 106),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3651,Z6772,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R Z7056 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5067,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5453,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2893,(R Z5998 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z460 12),(R Z4276 u20 20),Z7255,(R u12 Z460 12)⟩,⟨Z1408,Z5152,Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z5550,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3205 u128 128),(R Z6246 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4450,(R Z7509 u88 88),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5246,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2468 80),Z5654,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3495,Z6542,Z3495,Z3495⟩⟩,⟨⟨Z980,Z4584,(R Z7697 u104 104),Z980⟩,⟨Z1799,(R Z5353 u20 20),Z1799,Z1799⟩,⟨(R u124 (R u116 Z2668 116) 124),(R Z5769 u106 106),(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩,⟨Z3718,Z6832,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,Z6843,(R u1 Z7 1)⟩,⟨Z1017,(R Z4596 u106 106),(R Z7710 u104 104),Z1017⟩,⟨Z1819,(R Z5361 u20 20),Z1819,Z1819⟩,⟨(R u124 (R u116 Z2674 116) 124),(R Z5775 u56 56),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩⟩,⟨⟨(R u72 Z180 72),Z4151,Z7085,(R u72 Z180 72)⟩,⟨Z1254,(R Z5073 u20 20),Z1254,Z1254⟩,⟨Z2083,Z5459,Z2083,Z2083⟩,⟨Z2942,Z6012,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z475 12),(R Z4296 u20 20),Z7274,(R u12 Z475 12)⟩,⟨Z1413,Z5159,Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z5557,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R Z6262 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z710 80),Z4463,Z7517,(R u80 Z710 80)⟩,⟨Z1552,Z5252,Z1552,Z1552⟩,⟨(R u49 Z2494 49),Z5661,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3503,Z6562,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,Z6901,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z4655 u106 106),Z7752,(R u93 Z1077 93)⟩,⟨(R u116 Z1858 116),(R (R Z5383 u20 20) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2764,Z5805,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z275 72),Z4184,(R Z7147 u104 104),(R u72 Z275 72)⟩,⟨Z1323,Z5092,Z1323,Z1323⟩,⟨Z2162,(R Z5488 u106 106),Z2162,Z2162⟩,⟨Z3019,Z6068,Z3019,Z3019⟩⟩,⟨⟨(R u12 Z520 12),Z4330,(R Z7332 u88 88),(R u12 Z520 12)⟩,⟨(R Z1460 u76 76),Z5186,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2326 109),Z5587,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z6386,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4492,Z7547,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1590 93),Z5275,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z5691 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R Z6614 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z6971 u88 88),(R u65 Z66 65)⟩,⟨Z1140,Z4691,Z7846,Z1140⟩,⟨Z1940,(R Z5411 u20 20),Z1940,Z1940⟩,⟨Z2783,(R (R Z5849 u56 56) u106 106),Z2783,Z2783⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4215,Z7206,(R (R Z322 u8 8) u39 39)⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨Z2230,Z5511,Z2230,Z2230⟩,⟨Z3042,Z6150,Z3042,Z3042⟩⟩,⟨⟨(R Z563 u76 76),Z4376,Z7355,(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5207 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z5610 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,(R Z6452 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4527 u106 106),(R Z7605 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5306,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z5713 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z6755,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R Z7011 u104 104),(R u1 Z103 1)⟩,⟨Z1169,Z4731,Z1169,Z1169⟩,⟨(R u103 Z2015 103),(R Z5436 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z5974,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4250,Z7238,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1383,Z5136,Z1383,Z1383⟩,⟨(R u12 Z2255 12),Z5536,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6201 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4425,Z7491,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5231 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z5638,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,(R Z6502 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z933,Z4555,(R (R Z7660 u88 88) u104 104),Z933⟩,⟨Z1761,(R Z5335 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z5741,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3675,Z6808,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z6849,(R u65 Z21 65)⟩,⟨(R u116 Z1024 116),(R Z4606 u56 56),Z7716,(R u116 Z1024 116)⟩,⟨Z1825,(R (R Z5366 u20 20) u106 106),Z1825,Z1825⟩,⟨(R u49 Z2687 49),Z5781,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4162 u106 106),Z7092,(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z5077 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5464,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2967 u60 60),Z6030,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4307 u20 20),Z7307,(R Z506 u76 76)⟩,⟨(R u12 Z1425 12),Z5164,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2313 109),(R (R Z5568 u56 56) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,Z6274,Z3237,Z3237⟩⟩,⟨⟨Z724,Z4468,Z7526,Z724⟩,⟨(R u29 Z1556 29),Z5257,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z5667,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z6574,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R Z6909 u104 104),(R u1 Z38 1)⟩,⟨Z1095,(R Z4667 u106 106),(R Z7773 u104 104),Z1095⟩,⟨(R Z1866 u104 104),(R Z5389 u20 20),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2771,Z5810,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z285 72),(R Z4190 u20 20),(R Z7176 u88 88),(R u72 Z285 72)⟩,⟨Z1330,Z5097,Z1330,Z1330⟩,⟨Z2199,(R Z5493 u106 106),Z2199,Z2199⟩,⟨(R u124 Z3026 124),Z6084,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z531,(R Z4342 u106 106),(R Z7339 u88 88),Z531⟩,⟨(R u29 Z1472 29),(R Z5193 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z5593,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,Z6406,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4499 u56 56),(R Z7567 u88 88),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1594 93),(R Z5281 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z5696,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3585,Z6641,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z6979 u88 88),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),(R Z4696 u56 56),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,Z5418,Z1947,Z1947⟩,⟨Z2787,(R Z5858 u56 56),Z2787,Z2787⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4226 u106 106),Z7212,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1360,Z5121,Z1360,Z1360⟩,⟨Z2238,Z5519,Z2238,Z2238⟩,⟨(R u124 (R u116 Z3080 116) 124),Z6171,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4386,Z7360,(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),Z5212,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z5616,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3384,(R Z6460 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R Z906 u20 20),Z4532,(R (R Z7635 u88 88) u104 104),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z5719,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3639,Z6761,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,Z7040,(R u65 Z117 65)⟩,⟨Z1193,Z5059,Z1193,Z1193⟩,⟨(R (R u103 Z2024 103) u104 104),Z5441,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z5984 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4256 u20 20),Z7243,(R u65 Z434 65)⟩,⟨Z1391,(R Z5141 u106 106),Z1391,Z1391⟩,⟨Z2273,Z5541,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6208,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4430,(R Z7501 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5237,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z5643 u56 56),Z2435,Z2435⟩,⟨Z3464,Z6520,Z3464,Z3464⟩⟩,⟨⟨(R Z959 u20 20),Z4565,(R Z7680 u88 88),(R Z959 u20 20)⟩,⟨Z1774,(R (R Z5345 u20 20) u106 106),Z1774,Z1774⟩,⟨(R u124 (R u116 Z2659 116) 124),(R Z5748 u56 56),(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩,⟨Z3707,(R Z6819 u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z6858 u104 104),(R u65 Z25 65)⟩,⟨(R u116 Z1035 116),Z4616,Z7736,(R u116 Z1035 116)⟩,⟨Z1833,(R Z5371 u20 20),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z5788,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z4167,(R Z7120 u104 104),Z247⟩,⟨(R u93 Z1299 93),(R Z5083 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R Z5469 u56 56),Z2151,Z2151⟩,⟨Z2979,Z6046,Z2979,Z2979⟩⟩,⟨⟨(R Z510 u106 106),Z4314,Z7311,(R Z510 u106 106)⟩,⟨(R u124 Z1443 124),(R Z5176 u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z5575,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3260 u128 128),(R Z6356 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4474,Z7532,(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),Z5262,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z5673 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,Z6586,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z6948,(R u1 Z42 1)⟩,⟨Z1107,(R Z4672 u106 106),(R Z7799 u104 104),Z1107⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5401 u20 20) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z5838 u106 106),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z289 72),Z4202,(R Z7180 u104 104),(R u72 Z289 72)⟩,⟨Z1345,Z5103,Z1345,Z1345⟩,⟨Z2212,Z5498,Z2212,Z2212⟩,⟨(R u124 Z3031 124),Z6103,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z555,(R Z4354 u56 56),(R Z7345 u104 104),Z555⟩,⟨(R u29 Z1477 29),(R Z5197 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z5598,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3333,Z6414,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z819 80),Z4510,(R Z7580 u104 104),(R u80 Z819 80)⟩,⟨(R u64 Z1621 64),(R (R Z5294 u56 56) u106 106),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2532 49),Z5701,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,Z6684,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,Z6992,(R u1 Z89 1)⟩,⟨Z1151,Z4707,Z1151,Z1151⟩,⟨Z1969,Z5422,Z1969,Z1969⟩,⟨Z2815,(R Z5865 u56 56),Z2815,Z2815⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4234,(R Z7219 u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1366,Z5126,Z1366,Z1366⟩,⟨Z2242,Z5523,Z2242,Z2242⟩,⟨(R u124 (R u116 Z3087 116) 124),Z6184,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4402,Z7367,(R u12 Z579 12)⟩,⟨(R u93 Z1497 93),(R Z5218 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z5621 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3433,(R Z6476 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z921,(R Z4539 u56 56),(R Z7641 u88 88),Z921⟩,⟨Z1727,(R (R Z5320 u20 20) u106 106),Z1727,Z1727⟩,⟨(R u49 Z2590 49),Z5724,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3645,Z6769,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,Z7049,(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z5063,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5449,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2835,Z5992,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z447 65),(R Z4266 u20 20),(R Z7249 u104 104),(R u65 Z447 65)⟩,⟨Z1400,Z5146,Z1400,Z1400⟩,⟨(R (R Z2290 u76 76) u106 106),Z5546,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3183,Z6222,Z3183,Z3183⟩⟩,⟨⟨Z671,(R Z4444 u106 106),(R Z7505 u88 88),Z671⟩,⟨(R u93 Z1529 93),Z5242,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2449 64),(R Z5649 u56 56),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3489,Z6536,Z3489,Z3489⟩⟩,⟨⟨Z968,(R Z4574 u56 56),Z7692,Z968⟩,⟨(R Z1791 u39 39),(R Z5350 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 (R u116 Z2663 116) 124),(R Z5757 u56 56),(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,⟨Z3713,Z6829,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,Z6867,(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),(R Z4650 u106 106),(R Z7745 u104 104),(R u29 Z1056 29)⟩,⟨(R u116 Z1847 116),(R Z5376 u20 20),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2757 u56 56),(R Z5800 u106 106),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z265,(R Z4175 u56 56),Z7132,Z265⟩,⟨Z1310,Z5088,Z1310,Z1310⟩,⟨Z2158,Z5475,Z2158,Z2158⟩,⟨Z2990,(R Z6056 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z515 12),Z4322,Z7321,(R u12 Z515 12)⟩,⟨Z1450,Z5181,Z1450,Z1450⟩,⟨(R u109 Z2321 109),Z5580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3268 64),Z6368,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4486 u106 106),(R Z7539 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1580 93),(R Z5270 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z5679,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,Z6596,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z6952,(R u65 Z62 65)⟩,⟨Z1116,(R Z4680 u56 56),(R Z7810 u104 104),Z1116⟩,⟨Z1928,(R Z5406 u20 20),Z1928,Z1928⟩,⟨Z2779,(R (R Z5843 u56 56) u106 106),Z2779,Z2779⟩⟩,⟨⟨Z298,Z4210,Z7202,Z298⟩,⟨Z1352,(R Z5111 u56 56),Z1352,Z1352⟩,⟨Z2219,(R Z5504 u56 56),Z2219,Z2219⟩,⟨(R u124 Z3035 124),(R Z6122 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4367,Z7350,(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5202 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z5603,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3352,Z6430,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4516,Z7590,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),(R Z5299 u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z5708,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3616,Z6748,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R Z7001 u104 104),(R u1 Z99 1)⟩,⟨Z1158,(R Z4718 u56 56),Z1158,Z1158⟩,⟨(R Z1973 u104 104),Z5431,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2819 103),Z5958,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4240 u56 56),(R (R Z7230 u88 88) u104 104),(R u103 Z346 103)⟩,⟨Z1374,(R Z5131 u106 106),Z1374,Z1374⟩,⟨Z2247,Z5531,Z2247,Z2247⟩,⟨(R u124 Z3094 124),Z6192,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4414,(R Z7375 u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5224,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R Z5633 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3452,Z6494,Z3452,Z3452⟩⟩,⟨⟨Z927,Z4548,(R Z7647 u88 88),Z927⟩,⟨Z1737,(R Z5330 u20 20),Z1737,Z1737⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z5736 u106 106),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3656,Z6774,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z4144,Z7064,Z141⟩,⟨(R (R Z1223 u20 20) u56 56),Z5068,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5454,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6000 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z466,(R Z4278 u20 20),(R Z7257 u104 104),Z466⟩,⟨Z1409,(R Z5153 u56 56),Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R Z5552 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3206 u128 128),Z6250,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4451,Z7512,(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),Z5247,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2474 80),(R Z5656 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3496,Z6544,Z3496,Z3496⟩⟩,⟨⟨Z984,Z4587,Z7698,Z984⟩,⟨(R u103 Z1808 103),(R Z5354 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 (R u116 Z2669 116) 124),(R (R Z5770 u56 56) u106 106),(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,⟨Z3719,Z6834,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36028 ok36028)
