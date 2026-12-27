import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s40603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 100067638165556) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 891803996086911014) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122439) (lf 3260741) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 131951999451166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1044943975603830854) (lf 7315693613) (lf 7315693613))) (node (node (lf 13959790728) (lf 3342703) (lf 13959790728) (lf 13959790728)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 828747552983023628) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896947) (lf 114359142055956) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171548823) (lf 7084324427007554584600) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526455) (lf 8855247897879028072492) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 1130538756333289492) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 828752499980042276) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 9371720694350722990108) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567416) (lf 131953475846196) (lf 12953567416) (lf 12953567416)) (node (lf 7047274535) (lf 138001057775664) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 3211601) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060971) (lf 95668115193886) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 8855401042256591503444) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130534362313244752) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 3441021) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 1107970729880502284) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 135249997512726) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551422750854) (lf 7896017195049270280216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 7822338316140471222316) (lf 1548443) (lf 1548443)) (node (lf 1008927826794610844) (lf 1130537656955863062) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 140203773386943))) (node (node (node (lf 13221666949) (lf 3359023) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427527) (lf 7822239228152575868956) (lf 127005338427527) (lf 127005338427527)) (node (lf 179226167271430) (lf 8855355989767643299894) (lf 179226167271430) (lf 179226167271430)) (node (lf 16577781927) (lf 16845373488) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 3359067) (lf 13758472325) (lf 13758472325)) (node (lf 1071952929991475342) (lf 7822239229252087496734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 137997836484616) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 1108013062084804712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339658901) (lf 7084252369413516525592) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 1671244) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 972862741193359374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 11006902308) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330573028832560971784) (lf 112160387203096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 7527082325669036064814) (lf 4362575901) (lf 4362575901)) (node (lf 70925010329681) (lf 15570526312) (lf 70925010329681) (lf 70925010329681)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 139648446742556) (lf 15772016811) (lf 15772016811)) (node (lf 14564335813) (lf 9371864829330008408128) (lf 14564335813) (lf 14564335813)) (node (lf 7449976939) (lf 972885282054144068) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 3309923) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130537656016338952) (lf 16309215443) (lf 16309215443)) (node (lf 70926084153425) (lf 9127198728) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 17044108140563) (lf 8855148807692109463576) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925142) (lf 139652339056726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777879) (lf 828747553519894548) (lf 1777879) (lf 1777879)) (node (lf 9372058511608756486326) (lf 129756331606096) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 221195) (lf 6346391615862070296604) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 9371810776238875213870) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 828752501791981604) (lf 1925349) (lf 1925349)) (lf 3211529)))) (node (node (node (node (lf 1161938600137375748) (lf 3326231) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10551960982613777399822) (lf 123155772080156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1130522264866586662) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 6715389548831227346974) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 8855392030659290234956) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 1130534361642156102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422740499) (lf 3162487) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 100067235512366) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1130512367516958732) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 9933160468) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 7895981166252251250712) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 100067101294636) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 208915800162412) (lf 130850474541104) (lf 208915800162412) (lf 208915800162412)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 98967590576260) (lf 95667980976156) (lf 98967590576260) (lf 98967590576260)) (node (lf 1459221259950268420) (lf 8855401024664405458996) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7986798663) (lf 138001997414448) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797112474035109892) (lf 3391829) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 9371729702649489375262) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 9372026976508780085344) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 1130531064315183192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 698139315632504846) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 828744803398647830) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 116559775957036) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 11141341222) (lf 6510338079) (lf 6510338079)) (lf 1148555359906676926))) (node (node (node (lf 1006706695) (lf 3244337) (lf 1006706695) (lf 1006706695)) (node (lf 126455515504774) (lf 105563585773596) (lf 126455515504774) (lf 126455515504774)) (node (lf 14430036103) (lf 131953610063926) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551800420) (lf 1130512370469748792) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 95118293049477) (lf 3539291) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 7527136360068471586846) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948557) (lf 1130511267736879112) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946225) (lf 1130537662727225452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136316053) (lf 7895909108658213191704) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 139651667968076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1130534357884059662) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 13288128560) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280490633) (lf 9371864807339775852568) (lf 119307280490633) (lf 119307280490633)) (node (lf 499765) (lf 7084369475098456277038) (lf 499765) (lf 499765)) (node (lf 1585337444088922200) (lf 15973179502) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 8855401011470265925660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564237449) (lf 139650862661696) (lf 14564237449) (lf 14564237449)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 3178857) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 8855392005370522796062) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369477) (lf 137997837139976) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107217) (lf 9395634188) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447000599) (lf 98966247473176) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 891797948303196180) (lf 14564368537) (lf 14564368537)) (node (lf 16577798329) (lf 134154915053656) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269899) (lf 7084261378811794538524) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 8855355985369596788782) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 972867689868099620) (lf 1990891) (lf 1990891)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 6641602571436743295004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601592) (lf 9371810779537410097204) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 1071947981182058534) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 7822194193255813709854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162635) (lf 9372026965513663807564) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057627309) (lf 1130538759688732742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 3309943) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 117659421818926) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 1044920335097200652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679253) (lf 101165136543766) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532423) (lf 6715398552731947221016) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 9371765739143089799212) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 891797948437413910) (lf 2056403) (lf 2056403)) (node (lf 208914994790460) (lf 1108016358807748718) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049348) (lf 7084360458003596869660) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13758931077) (lf 105565330604086) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 138003205521456) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246859) (lf 3359063) (lf 10537246859) (lf 10537246859)) (node (lf 61026049777679) (lf 98966650126366) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 698139315229851656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058031) (lf 1098997066737025112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 139650191573046) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 738675560569667598) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260727) (lf 107763145932836) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 31337759285257) (lf 9371765728147973521432) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 7896161321232462676012) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 12349300792) (lf 17114603743) (lf 17114603743)) (lf 8658083905))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 9371810766343270563868) (lf 3154485291) (lf 3154485291)) (node (lf 15637995717) (lf 9371900852629469298742) (lf 15637995717) (lf 15637995717)) (node (lf 197919610052708) (lf 1130533261190987832) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678124) (lf 8855301933377975222302) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16175079633) (lf 1130517864806744072) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202577) (lf 1130538762373087342) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136283269) (lf 6346391613663047041048) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 1966192) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1130485979774369812) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 1048624) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878684850667668) (lf 139648178307096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 7896026214343152943150) (lf 12953559221) (lf 12953559221)) (node (lf 123709958062288) (lf 16509747227) (lf 123709958062288) (lf 123709958062288)) (lf 3326211))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 95668115193886) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638077577) (lf 9371900858127027437632) (lf 15638077577) (lf 15638077577)) (node (lf 7584194667) (lf 1130537660042870852) (lf 7584194667) (lf 7584194667))) (node (node (lf 14026924173) (lf 3342697) (lf 14026924173) (lf 14026924173)) (node (lf 31339638579221) (lf 9372026940224896368670) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 698140415009931276) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124990184) (lf 9396289548) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47830836371463) (lf 1245208) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953542169) (lf 7895990184446622285868) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777817) (lf 972862741596012564) (lf 1777817) (lf 1777817)) (node (lf 16443449529) (lf 135255768875116) (lf 16443449529) (lf 16443449529))) (node (node (lf 1279055281468424212) (lf 7895918118056491204636) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8523341871) (lf 131953073193006) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1098968479434702884) (lf 7852597349) (lf 7852597349)) (lf 3244301)))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 8855355988668131672116) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 1107976778201088038) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 6641611579735509680158) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 123159664394326) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 1130522267685158992) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 105565196386356) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 1071941932861472780) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852433461) (lf 127553416003606) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 7822203197156533583896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 7896071249239915102252) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 1044920335768289302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093889002893308969022))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368627269638) (lf 9371756723147742019612) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111747289221) (lf 9371810780636921724982) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 130852286480432) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093899) (lf 3227993) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458746023) (lf 9371756724247253647390) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 16845438984) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 1130533264412213352) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626131) (lf 6346382606463792283672) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 882790748645785614) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 127554355527716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330428896601853558792) (lf 7896071238244798824472) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150015983770) (lf 9371909854331165917228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 16845946950) (lf 17114587295) (lf 17114587295)) (lf 8657969249))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 9371864809538799108124) (lf 11745468587) (lf 11745468587)) (node (lf 14027382921) (lf 112163071557696) (lf 14027382921) (lf 14027382921)) (node (lf 16175145189) (lf 101165472677944) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879698046982) (lf 3162467) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 7896125284738862252062) (lf 3691421747) (lf 3691421747)) (node (lf 12470512451469814947858) (lf 1130533257969762312) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129722695761) (lf 134150821511284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230218758660702340) (lf 7526983234382605828120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054346960920) (lf 747682760227078164) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 140204310421687) (lf 114362363281476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269787) (lf 8855401009271242670104) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 105564793733166) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 1269888) (lf 942183) (lf 942183)) (lf 3449251))) (node (node (node (lf 1188963496369373188) (lf 3547567) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59926672416781) (lf 112160789856286) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476048404616) (lf 8855446067257749012544) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7584194637) (lf 936857584546742342) (lf 7584194637) (lf 7584194637))) (node (node (lf 114358739894408) (lf 3244399) (lf 114358739894408) (lf 114358739894408)) (node (lf 64324987412501) (lf 105564659515436) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308436063486623764) (lf 747682759690207244) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132506990739664) (lf 1071934785230585870) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 679963) (lf 1130533258775068692) (lf 679963) (lf 679963)) (node (lf 135256306548920) (lf 135256305746036) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 990878240020267148) (lf 95667980976156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 8855401021365870575662) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 137999849750566) (lf 7315693637) (lf 7315693637)) (lf 3326223))))) (node (node (node (node (node (lf 90117) (lf 3162391) (lf 90117) (lf 90117)) (node (lf 10551816850382935736334) (lf 1277980) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 8855256909476329340980) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 1130512369261789222) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268778629) (lf 3293509) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238057828838834188) (lf 139648580960286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 131955086458956) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 1130531063107223622) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 131952938975276) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 1130504670935449612) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 118757188632596) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834823) (lf 7527046284777389129752) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 9371756731943835041836) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 137998642446356) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 828753599491670054) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 6715398554930970476572) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953551032) (lf 139650057355316) (lf 12953551032) (lf 12953551032)) (node (lf 7986864231) (lf 107762541953072) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932933) (lf 3244369) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 7822203200455068467230) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 9371909876321398472788) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 1130537660848177232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15944596496389) (lf 3473789) (lf 15944596496389) (lf 15944596496389)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1130538755796418572) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 10067378198) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 8855247886883911794712) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 7896125292435443646508) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 85222218530838) (lf 1826911) (lf 1826911)) (lf 1148555360443678942))) (node (node (node (lf 13221798021) (lf 3457327) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 7896026204447548293148) (lf 127005875298439) (lf 127005875298439)) (node (lf 179227241013254) (lf 9371864823832450269238) (lf 179227241013254) (lf 179227241013254)) (node (lf 15503777959) (lf 882806692436803640) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611119757) (lf 3391835) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664260750) (lf 7896026205547059920926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948557) (lf 828747552714588168) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 1130538761970434152) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 7526974227183351070744) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 116561923440716) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1044920335231418382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086115580952630) (lf 11140464678) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84122774184073) (lf 7822338305145354944536) (lf 84122774184073) (lf 84122774184073)) (node (lf 532541) (lf 98967723868206) (lf 532541) (lf 532541)) (node (lf 70925010280529) (lf 16846225512) (lf 70925010280529) (lf 70925010280529)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 7896161312436369653788) (lf 15771984011) (lf 15771984011)) (node (lf 15638077637) (lf 116561118134336) (lf 15638077637) (lf 15638077637)) (node (lf 7315742795) (lf 1130522266879852612) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671480967) (lf 3342691) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1107970729612066824) (lf 14430134419) (lf 14430134419)) (node (lf 70926084153393) (lf 135249057988616) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 17044108140551) (lf 9371657641756916432920) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076626847213796245654) (lf 131956428636256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 1130504671472320532) (lf 14564384921) (lf 14564384921)) (node (lf 16577896665) (lf 135253889826896) (lf 16577896665) (lf 16577896665))) (node (node (lf 1286299) (lf 6420178592157042720796) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 112161863598126) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 882795697320525860) (lf 1990885) (lf 1990885)) (lf 3227913)))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 131951865233436) (lf 105014031999119) (lf 105014031999119)) (node (lf 70922862534705) (lf 7822284277342989189172) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656552321162) (lf 9371900864724097204300) (lf 128656552321162) (lf 128656552321162)) (node (lf 130307900154029) (lf 1098987171132375110) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82814444134824463330082835) (lf 3211639) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 936833944040112140) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 81372450783252) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 8855211858086892765208) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526425) (lf 7822239236948668891180) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 1711438234930479164) (lf 1062950675720011832) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 125356406571173) (lf 7822203199355556839452) (lf 125356406571173) (lf 125356406571173)) (node (lf 1459221260487139332) (lf 9371909858729212428340) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7986798631) (lf 114359611818032) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3424597) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049810471) (lf 6715425577628246376478) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 698134917183275016) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 1130533263338471512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 1490998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 698140415144149006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 91270471270436) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301641) (lf 7822239225953552613400) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 16845684774) (lf 8523604055) (lf 8523604055)) (lf 9408965512754617893054))) (node (node (node (lf 1543577607) (lf 3309873) (lf 1543577607) (lf 1543577607)) (node (lf 126456052375686) (lf 7822284264148849655836) (lf 126456052375686) (lf 126456052375686)) (node (lf 126458200121478) (lf 139650191573046) (lf 126458200121478) (lf 126458200121478)) (node (lf 1621357445551800420) (lf 936849887965347896) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695688749) (lf 105563719991326) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079633) (lf 891797947497889800) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202601) (lf 138004548026476) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516339626117) (lf 8855139800492854706200) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 1736788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1107970730014720014) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 13959299120) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094009373) (lf 7527091332868290822190) (lf 4094009373) (lf 4094009373)) (node (lf 1585337444088922192) (lf 16846274670) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3260675))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 9371909845535072895004) (lf 26941055131661) (lf 26941055131661)) (node (lf 15637979273) (lf 7896161332227578953792) (lf 15637979273) (lf 15637979273)) (node (lf 16040943787) (lf 1071964473856475204) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 3211625) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089971177462849682) (lf 9371900839435329765406) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610195) (lf 698136016963354636) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 114358605185036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650327059) (lf 100065759117336) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 7527055302971760164908) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368537) (lf 1130512368053829652) (lf 14564368537) (lf 14564368537)) (node (lf 16577667257) (lf 135254426697816) (lf 16577667257) (lf 16577667257))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 9371864819434403758126) (lf 4228309023) (lf 4228309023)) (node (lf 133056612319460) (lf 1044925283906158628) (lf 133056612319460) (lf 133056612319460)) (lf 3522827)))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 6715389547731715719196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601584) (lf 112162266251316) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3162443) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 7895981169550786134046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 117661971955796) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 108862054072390) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 3342711) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 131953073193006) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 1130531059214909452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679221) (lf 108861718052886) (lf 7852679221) (lf 7852679221))) (node (node (lf 118209782210711) (lf 7084333434206809341976) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 7527136367765052981292) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130512368188047382) (lf 1728667) (lf 1728667)) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 7822284278442500816950) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 127553751547952) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988683) (lf 3424599) (lf 11610988683) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 7822230222052832739358) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 1130484879457419272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735727) (lf 1130537661385048152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796951) (lf 112163071557696) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 747682759824424974) (lf 119311441649815) (lf 119311441649815)) (node (lf 65428660084791) (lf 108862657576996) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 48929945329673) (lf 7527136356769936703512) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 8855392013067104190508) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 13154607172) (lf 15101321375) (lf 15101321375)) (lf 70927023743073))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 3020251147) (lf 112160655638556) (lf 3020251147) (lf 3020251147)) (node (lf 13356277897) (lf 8855401025763917086774) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 1071957876786708536) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 1369155862660497452) (lf 9371810767442782191646) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1728595) (lf 972862740790706184) (lf 1728595) (lf 1728595)) (node (lf 70926084202545) (lf 130852286627950) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6641530511650192507012) (lf 6420178589958019465240) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 2080894) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977364) (lf 10403086356) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577781943) (lf 118759604551736) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822186296669536392) (lf 8265096191712208519192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 8855256906177794457646) (lf 12953559213) (lf 12953559213)) (node (lf 123709823844560) (lf 16510050422) (lf 123709823844560) (lf 123709823844560)) (lf 3350935))) (node (node (node (lf 1188963496369373188) (lf 3473729) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59926403964941) (lf 98966650126366) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638143113) (lf 8265105220901695832128) (lf 15638143113) (lf 15638143113)) (node (lf 7315742797) (lf 1107993270875504708) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026924169) (lf 3195245) (lf 14026924169) (lf 14026924169)) (node (lf 64325255864371) (lf 95669054717996) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1130485979237498892) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 747674507178983436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447049751) (lf 116558433779736) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405154423445291032) (lf 9371729710346070769708) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778323) (lf 1130522263658627092) (lf 778323) (lf 778323)) (node (lf 15638143161) (lf 15838740588) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279055281468424204) (lf 8855148809891132719132) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523341855) (lf 139649654702126) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1107975678689460260) (lf 7047258181) (lf 7047258181)) (lf 3326221)))) (node (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 7822194192156302082076) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115624304824) (lf 9371864822732938641460) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 1130538757541249062) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 6715398556030482104350) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 1130531063778312272) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 15944596496403) (lf 3375485) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 112162266251316) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130534357749841932) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 129752439291926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551489900690) (lf 8855220865286147522584) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 8855301941074556616748) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1130533258909286422) (lf 14832804045) (lf 14832804045)) (lf 14093889002893308837950))) (node (node (node (lf 11074117765) (lf 3375405) (lf 11074117765) (lf 11074117765)) (node (lf 1324114369164140550) (lf 7084369465202851627036) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026937276964839556) (lf 112162400469046) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911047) (lf 138004682096688) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3277145) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 7084369466302363254814) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 738675560167014408) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 1071984265065775208) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670547) (lf 6420169582758764707864) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 123158187999296) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 891797947900542990) (lf 122609976533143) (lf 122609976533143)) (node (lf 65427854778423) (lf 129753378816036) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10330573011789929414664) (lf 8265006119719660945432) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 9372026947921477763116) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 16846028880) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 8657969217))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 15638143175) (lf 7822338327135587500096) (lf 15638143175) (lf 15638143175)) (node (lf 16175145189) (lf 891820488761327684) (lf 16175145189) (lf 16175145189))) (node (node (lf 1215997189164187654) (lf 3195235) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3557187603) (lf 8855355976573503766558) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 1071941932593037320) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 138005084897396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957683957892) (lf 86871619387416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 139652204838996) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1130494775867523092) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323415) (lf 135253084520516) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 237595) (lf 9371909843336049639448) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 7822284274044454305838) (lf 12684992669) (lf 12684992669)) (node (lf 942187) (lf 2056320) (lf 942187) (lf 942187)) (lf 3514795))) (node (node (node (lf 145137145552902) (lf 3178821) (lf 145137145552902) (lf 145137145552902)) (node (lf 59926403915789) (lf 1294366) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874094915720) (lf 9371954901322555981888) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7584194605) (lf 1130517868967493702) (lf 7584194605) (lf 7584194605))) (node (node (lf 114358739894408) (lf 3260783) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339638464533) (lf 112161729380396) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 1130494775330652172) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 82473304375316) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879251) (lf 139648178307096) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 98967589650476) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297153620230170) (lf 1071941933398343700) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 1108019664322756792) (lf 16375611508) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 990895282651873428) (lf 98966515908636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114341567) (lf 9371909855430677545006) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605)) (lf 3490067))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 116558702215196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325167) (lf 9371765743541136310324) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 936839992360697894) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 130303739125925) (lf 6420241643651337650206) (lf 130303739125925) (lf 130303739125925)) (node (lf 1486246156249423882) (lf 139651667968076) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 110016382146554406048989228) (lf 1130533262130511942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 3228021) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 139649520484396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 882790748511567884) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 130851816718356) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879239) (lf 94568200896536) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 7084369473998944649260) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 10403102742) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 1071947979370119206) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 7084333436405832597532) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 8855392017465150701620) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 138001863180336) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3342673) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 7895990176750040891422) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 9372026969911710318676) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 114359612211280) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 85221547442188) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547829) (lf 738672810851074070) (lf 16443547829) (lf 16443547829))) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 8855355984270085161004) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 11006148635) (lf 6510338135) (lf 6510338135)) (lf 1148555360443678910))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100067236438150) (lf 9371765730346996776988) (lf 100067236438150) (lf 100067236438150)) (node (lf 1468229559387742214) (lf 116560447045686) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1908841) (lf 1130511270958104632) (lf 1908841) (lf 1908841))) (node (node (lf 13758603405) (lf 3440987) (lf 13758603405) (lf 13758603405)) (node (lf 1071961176664227982) (lf 8855256897381701435422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712333) (lf 1130504670667014152) (lf 1712333) (lf 1712333)) (node (lf 62129856946281) (lf 138004279591016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 117661435084876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 1130533258372415502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783987) (lf 135251071254566) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 7896125281440327368728) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 7896017207143898185774) (lf 4094074925) (lf 4094074925)) (node (lf 12987084341976450662480) (lf 15838961772) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 1053937981860438154) (lf 8855392004271011168284) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027366537) (lf 117660629778496) (lf 14027366537) (lf 14027366537)) (node (lf 7449960523) (lf 1044942876092203076) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222791) (lf 3408231) (lf 11745222791) (lf 11745222791)) (node (lf 16308936883) (lf 139648580960286) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 1130538755527983112) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129454063665) (lf 1044909887320358920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 30238650343447) (lf 94568200896536) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 882790749048438804) (lf 14564384921) (lf 14564384921)) (node (lf 16577896633) (lf 13959692368) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302683) (lf 6641539521041959993372) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 7822338317239982850094) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 891802896575283236) (lf 1925351) (lf 1925351)) (lf 3260681)))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 139648446742556) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 7896071253637961613364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3260743) (lf 5033287691) (lf 5033287691)) (node (lf 130304812884109) (lf 7527046288075924013086) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 8855401037858544992332) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 1130537660177088582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1425454) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 972862741059141644) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 90170020102166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 9371720692151699734552) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 7896026213243641315372) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 882790749182656534) (lf 1826971) (lf 1826971)) (node (lf 208915800162364) (lf 1107986671993798712) (lf 208915800162364) (lf 208915800162364)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642884) (lf 8855220867485170778140) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295867589) (lf 9372026952319524274228) (lf 14295867589) (lf 14295867589)) (node (lf 6912794663) (lf 138002668585008) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121271134789642) (lf 3490133) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 61026049810447) (lf 7084360459103108497438) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 1130480481410842632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 1071975468972752984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190509573) (lf 3408255) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 10403037198) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 11006246948) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 7896026202248525037592) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 131952938975276) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1269808) (lf 6376054815) (lf 6376054815)) (lf 8658083953))) (node (node (node (lf 2617319431) (lf 3195187) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 7896071240443822080028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027382981) (lf 7896161326730020814902) (lf 14027382981) (lf 14027382981)) (node (lf 197919140266084) (lf 972878684984377400) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552835717) (lf 3375457) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 7822284265248361283614) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843409) (lf 1130512367248523272) (lf 1843409) (lf 1843409)) (node (lf 62129856913489) (lf 1130537662861443182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670533) (lf 9371648634557661675544) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 1753174) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 137998239793166) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 15838576688) (lf 17114783959) (lf 17114783959))) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 100067235512366) (lf 499757) (lf 499757)) (node (lf 1585337444088873040) (lf 16375832692) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416811) (lf 9372026939125384740892) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638143185) (lf 8265096213702441074752) (lf 15638143185) (lf 15638143185)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 3228009) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 8855401012569777553438) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 698139315498287116) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856721) (lf 129751768203276) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836371475) (lf 105563317338136) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 95669054717996) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843417) (lf 936833944576983060) (lf 1843417) (lf 1843417)) (node (lf 16443580633) (lf 14496563288) (lf 16443580633) (lf 16443580633))) (node (node (lf 10478020865789331144716) (lf 86871887822876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 116559910174766) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069)) (lf 3178765)))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 7084324429206577840156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705568816) (lf 7822338320538517733428) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15369543845) (lf 1098969578946330662) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3244363) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 8855211861385427648542) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 131955623329876) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 138001997889606) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 139649654702126) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 1062934733606715404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564565) (lf 114359276273686) (lf 7852564565) (lf 7852564565))) (node (node (lf 118209782145159) (lf 7527055291976643887128) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 105564659515436) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 936833944711200790) (lf 2056395) (lf 2056395)) (lf 70927023792239))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 7896017197248293535772) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295801989) (lf 7896071254737473241142) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 138004279394352) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472331) (lf 3490135) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 7896017198347805163550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 698140414741495816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 1130538760896692312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 5829873772398985314328) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508531) (lf 1572928) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 1130494775464869902) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975162455) (lf 114360215797796) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 48932092846101) (lf 105563317338136) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 9371900847131911159852) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 16845930564) (lf 17114587351) (lf 17114587351)) (lf 70927023743041))) (node (node (node (lf 4764852231) (lf 3424565) (lf 4764852231) (lf 4764852231)) (node (lf 7181017131) (lf 7896125283639350624284) (lf 7181017131) (lf 7181017131)) (node (lf 14564335815) (lf 9371909859828724056118) (lf 14564335815) (lf 14564335815)) (node (lf 16175145191) (lf 1130534360702631992) (lf 16175145191) (lf 16175145191))) (node (node (lf 25840603750411) (lf 3514795) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369155863667154990) (lf 112160789856286) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5839167571) (lf 1130522262853320712) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 138004682244206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822122132367603810436) (lf 6715326495137909162008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549287205854937112) (lf 16845537300) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16577650871) (lf 135252279214136) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878684850667656) (lf 8855392002071987912728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 9371765740242601426990) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 16846340214) (lf 843877) (lf 843877)) (lf 3375365))) (node (node (node (lf 1188963496369373188) (lf 3506497) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055082509) (lf 100066161770526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874766020804) (lf 8855401031261475225664) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7315742765) (lf 107762542444612) (lf 7315742765) (lf 7315742765))) (node (node (lf 14026907785) (lf 3244397) (lf 14026907785) (lf 14026907785)) (node (lf 29140480991253) (lf 98967589650476) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623812) (lf 10403020812) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507124990160) (lf 90169483231246) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 84023517546404981246148614) (lf 117657945423896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937331224) (lf 6715425585324827770924) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778315) (lf 1044920335634071572) (lf 778315) (lf 778315)) (node (lf 135256306680024) (lf 135255903092846) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 103914386137229) (lf 9371657643955939688476) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 7896161322331974303790) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 90170356400164) (lf 7047258149) (lf 7047258149)) (lf 3162383)))) (node (node (node (node (lf 1409359877) (lf 3408159) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069726666756) (lf 7895981168451274506268) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 106115624304824) (lf 116560312827956) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 91269868027942) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888523) (lf 3490125) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189349415) (lf 7084333437505344225310) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386436) (lf 139652339056726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1067481769849749676) (lf 1130533262801600592) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915996881045) (lf 1474612) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 1098963530625744908) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 130851950936086) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 9371729699350954491928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 9371810775139363586092) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 1071941933532561430) (lf 14832803997) (lf 14832803997)) (lf 14093889002892771967038))) (node (node (node (lf 13221601413) (lf 3391789) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 7527091322972686172188) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7822338321638029361206) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 138005084799024) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3293529) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 7527091324072197799966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 184725470322764) (lf 747682759421771784) (lf 184725470322764) (lf 184725470322764)) (node (lf 1144046262788374702) (lf 1130534363923857512) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136283283) (lf 6641530511643681980440) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 131954281152576) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1130512367651176462) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 134151425392676) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10330573028832560988180) (lf 8855301930079440338968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 6715425586424339398702) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 14496784472) (lf 1843297) (lf 1843297)) (lf 8657838145))) (node (node (node (lf 9597689991) (lf 3211577) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 117658213859356) (lf 15772000427) (lf 15772000427)) (node (lf 14564253833) (lf 7896125303430559924288) (lf 14564253833) (lf 14564253833)) (node (lf 1908965) (lf 1130512371275055172) (lf 1908965) (lf 1908965))) (node (node (lf 1215997190170861574) (lf 3228003) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7717953587) (lf 9371864810638310735902) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 1130534357481406472) (lf 16309199059) (lf 16309199059)) (node (lf 70926084186161) (lf 135250333139062) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230220957885309060) (lf 7822131139562495524888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 85222083657748) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323383) (lf 135253218738246) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 253979) (lf 9372026936926361485336) (lf 253979) (lf 253979)) (node (lf 864795044384964764) (lf 7896071250339426730030) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1594336947366314084) (lf 747687708499165220) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3547567))) (node (node (node (lf 145137145552900) (lf 3195205) (lf 145137145552900) (lf 145137145552900)) (node (lf 90671650296583557193433100) (lf 116558836432926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874766020744) (lf 9372026958916594040896) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129722466349) (lf 972886381565771846) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13959807116) (lf 3285391) (lf 13959807116) (lf 13959807116)) (node (lf 64325255864357) (lf 1409068) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 85221546786828) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852679219) (lf 90169885884436) (lf 7852679219) (lf 7852679219))) (node (node (lf 87421443301511) (lf 6641602569237720039448) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1130534358286712852) (lf 1827037) (lf 1827037)) (node (lf 135255501242552) (lf 16509829238) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 990895282651873420) (lf 100066027552796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 7084369478396991160372) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 882796796832153638) (lf 7852564549) (lf 7852564549)) (lf 3178773))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 155659) (lf 155659)) (node (lf 10551960982613777399830) (lf 117658213859356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 7527136372163099492404) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 972868789379727398) (lf 15638241477) (lf 15638241477))) (node (node (lf 1253513) (lf 3162439) (lf 1253513) (lf 1253513)) (node (lf 103915460010125) (lf 6641602572536254922782) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 7896161338824648720460) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 1071965573368102982) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 3277173) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 98967723868206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 891797947766325260) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 135249863294996) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782161559) (lf 7822194189957278826520) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526453) (lf 7527091331768779194412) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 8658002029) (lf 972878680487821360) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 7527055294175667142684) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459221260487196741) (lf 9371900851529957670964) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 7449927719) (lf 108862053597232) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652997285959254020) (lf 3293523) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 8855220868584682405918) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 9372026971011221946454) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 138002668978256) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 139650057355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 137998105575436) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443416757) (lf 972859988790083606) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759301653) (lf 7527091320773662916632) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 9371864818334892130348) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 11007123492) (lf 8523620447) (lf 8523620447)) (lf 1148555360443547838))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 126456052433063) (lf 7527136358968959959068) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503909063) (lf 117659958689846) (lf 15503909063) (lf 15503909063)) (node (lf 1621357445551800420) (lf 891813891691561016) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13758734477) (lf 3490139) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959233624260750) (lf 9371765731446508404766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 1130534364192292972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 7822122132363240767512) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 131955086458956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 1071941932995690510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 11141120038) (lf 16577880279) (lf 16577880279))) (node (node (lf 119307280507029) (lf 8855355973274968883224) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074909) (lf 9371756733043346669614) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 16846258284) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 15638143173) (lf 131954281152576) (lf 15638143173) (lf 15638143173)) (node (lf 16040960235) (lf 1130531062973005892) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 3424615) (lf 11745353871) (lf 11745353871)) (node (lf 12282388627) (lf 7896161313535881281566) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 85221279006728) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 90169349013516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836387863) (lf 95667712540696) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 139654083887216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777877) (lf 1130511268542185492) (lf 1777877) (lf 1777877)) (node (lf 16577798361) (lf 130856380121176) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269907) (lf 6715326497336932417564) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 7896125293534955274286) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1130512369127571492) (lf 1990887) (lf 1990887)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 6420241642551826022428) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 96718788228421268288241712) (lf 8855301945472603127860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676901) (lf 1130533259983028262) (lf 15906676901) (lf 15906676901))) (node (node (lf 80396297311661228071944203) (lf 3293511) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 846771849111306380) (lf 94568603549726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 9371909871923351961676) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 1107994370387132486) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 3277175) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 116559910174766) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 1130522263121756172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 10066722838) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 6641611576436974796824) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 8855256905078282829868) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130511268676403222) (lf 1728715) (lf 1728715)) (node (lf 208915800096828) (lf 1071975467160813656) (lf 208915800096828) (lf 208915800096828)))) (node (node (node (lf 78582687194285503361908741) (lf 3162407) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125356406513796) (lf 9371729701549977747484) (lf 125356406513796) (lf 125356406513796)) (node (lf 15369609413) (lf 7527136373262611120182) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118569510) (lf 118757658394672) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9887797121271134789636) (lf 3539285) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 34637770711055) (lf 7527082316872943042590) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 698136016694919176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 1130534362850115672) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 16845488142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260759) (lf 101166076067876) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48932092846103) (lf 8855256894083166552088) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 139649520484396) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 2056240) (lf 8523603999) (lf 8523603999)) (lf 8658083937))) (node (node (node (lf 4764803079) (lf 3277107) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 8855301932278463594524) (lf 1400875) (lf 1400875)) (node (lf 14564253893) (lf 8855392018564662329398) (lf 14564253893) (lf 14564253893)) (node (lf 197919610052710) (lf 1130522266074546232) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 7896071241543333707806) (lf 62126769446957) (lf 62126769446957)) (node (lf 1974481) (lf 936833943771676680) (lf 1974481) (lf 1974481)) (node (lf 62129856913457) (lf 1108016360619688046) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136348821) (lf 86871619387416) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 1835104) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 698140415546802196) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 16509747248) (lf 17114783927) (lf 17114783927))) (node (node (lf 972861642219094152) (lf 131951596797976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499741) (lf 7822239238048180518958) (lf 499741) (lf 499741)) (node (lf 1013431976714764496) (lf 16846323828) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 94568603549726) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335753) (lf 8855392024062220468288) (lf 14564335753) (lf 14564335753)) (node (lf 1941613) (lf 1098986071620747332) (lf 1941613) (lf 1941613))) (node (node (lf 9597722761) (lf 3309929) (lf 9597722761) (lf 9597722761)) (node (lf 31339638579237) (lf 9371909846634584522782) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 135249326424076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650327047) (lf 112160387203096) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558553) (lf 7822203208151649861676) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 1130517865612050452) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 135255500439656) (lf 16443580601) (lf 16443580601))) (node (node (lf 1279038238836817932) (lf 7822131141761518780444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228243487) (lf 117659421818926) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437)) (lf 3195149)))) (node (node (node (node (lf 80273610948740) (lf 3490077) (lf 80273610948740) (lf 80273610948740)) (node (lf 8191210140077751713934) (lf 7527046286976412385308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664571351088) (lf 7896125296833490157620) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 9003074085041038983332) (lf 1130537658029604902) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3293515) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 9371720695450234617886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 972891879123910736) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1130533258238197772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564533) (lf 118757322850326) (lf 7852564533) (lf 7852564533))) (node (node (lf 6715326495144419672198) (lf 95667712540696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 7822284272944942678060) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1130522263792844822) (lf 1663131) (lf 1663131)) (lf 14093889002893308969054))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 1324087980348203014) (lf 8855247889082935050268) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 125908377247941) (lf 8855301946572114755638) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 138004547862576) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3211609) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 8855247890182446678046) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 10402988040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 138003205849176) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235091) (lf 85772107743256) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930791) (lf 116561118134336) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116164807) (lf 85221681004558) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162423) (lf 118758262374436) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 48932092846089) (lf 7822284261949826400280) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056347) (lf 8855401020266358947884) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 13288824902) (lf 14967038111) (lf 14967038111)) (lf 70927023611969))) (node (node (node (lf 2617434119) (lf 3506485) (lf 2617434119) (lf 2617434119)) (node (lf 10994736874783114616842) (lf 8855355975473992138780) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15638077639) (lf 9372026953419035902006) (lf 15638077639) (lf 15638077639)) (node (lf 1908967) (lf 1130537659237564472) (lf 1908967) (lf 1908967))) (node (node (lf 25840603750407) (lf 3539297) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 7822338308443889827870) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 1130531058946473992) (lf 7718232147) (lf 7718232147)) (node (lf 70926084186217) (lf 1130538762775740532) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230220957885309074) (lf 7084261376612771282968) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 123159530176596) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549291054346977304) (lf 738675560972320788) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 140204310421719) (lf 12349079608) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878684850651272) (lf 9371900836136794882072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 7527136368864564609070) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1048603) (lf 942181) (lf 942181)) (lf 3416479))) (node (node (node (lf 145136138895364) (lf 3522881) (lf 145136138895364) (lf 145136138895364)) (node (lf 59926672416805) (lf 105563719991326) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882010476680) (lf 9371909865326282195008) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584194661) (lf 138001863671876) (lf 7584194661) (lf 7584194661))) (node (node (lf 9530605704) (lf 3211631) (lf 9530605704) (lf 9530605704)) (node (lf 64324987412517) (lf 100067101294636) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544182333624451366932) (lf 738675560435449868) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507124957392) (lf 135249460641806) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 87421443301523) (lf 123155503644696) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937314840) (lf 7084360466799689891884) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 680011) (lf 1130531059751780372) (lf 680011) (lf 680011)) (node (lf 135256306679992) (lf 15972958318) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 846763051944411276) (lf 94568469331996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 9371900848231422787630) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 91269867372582) (lf 7852630117) (lf 7852630117)) (lf 3244303)))) (node (node (node (node (lf 2483101701) (lf 3440927) (lf 2483101701) (lf 2483101701)) (node (lf 1315106070263537668) (lf 8855211860285916020764) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953567420) (lf 117659824472116) (lf 12953567420) (lf 12953567420)) (node (lf 7047274567) (lf 137999850405926) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932939) (lf 3178833) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189349391) (lf 7527055295275178770462) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531337228) (lf 139654083887216) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080994217999302828) (lf 1071971070926241872) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460757) (lf 116560312827956) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587159) (lf 1130537656284774412) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662517) (lf 134150485868566) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551489900678) (lf 98966247473176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 112161729380396) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 1098963531296833558) (lf 14832738461) (lf 14832738461)) (lf 14093884494345342271550))) (node (node (node (lf 11074183301) (lf 3457325) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 179227241136199) (lf 7896125297933001785398) (lf 179227241136199) (lf 179227241136199)) (node (lf 16577781959) (lf 138005219033136) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 3342681) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664260774) (lf 100066161770526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 184725470445649) (lf 1130494775062216712) (lf 184725470445649) (lf 184725470445649)) (node (lf 1144046262788341934) (lf 1130537662458789992) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 86321931657349) (lf 6715317487938654404632) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 139650862661696) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 936833944174329870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086116386258998) (lf 135250937036836) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10330573028832560988168) (lf 9371810764144247308312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575917) (lf 7084360467899201519662) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018385) (lf 16846094424) (lf 53332690018385) (lf 53332690018385)) (lf 70926084087873))) (node (node (node (lf 10134560903) (lf 3277113) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 131951865233436) (lf 11745452171) (lf 11745452171)) (node (lf 15637995657) (lf 8855355995265201438784) (lf 15637995657) (lf 15637995657)) (node (lf 1974505) (lf 936856485035114564) (lf 1974505) (lf 1974505))) (node (node (lf 10671480971) (lf 3260771) (lf 10671480971) (lf 10671480971)) (node (lf 11289920813158069854226) (lf 116558836432926) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14295916691) (lf 1098963530357309448) (lf 14295916691) (lf 14295916691)) (node (lf 62129722499121) (lf 138005219115126) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 7895918115857467949080) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 137998641790996) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310192311) (lf 118761215164496) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 221203) (lf 86871887822876) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 8855301942174068244526) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 90170355744804) (lf 1892581) (lf 1892581)) (lf 3178761))) (node (node (node (lf 10268778631) (lf 3227973) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238059478307651620) (lf 117658348077086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874766004360) (lf 116561923440716) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7315693645) (lf 1130522267014070342) (lf 7315693645) (lf 7315693645))) (node (node (lf 13959807112) (lf 3309935) (lf 13959807112) (lf 13959807112)) (node (lf 64325255864341) (lf 116559775957036) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 137998104920076) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896979) (lf 101165002326036) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985504407) (lf 6715389545532692463640) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 7896017206044386557996) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 134155989614776) (lf 90168543805476) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 8117414155484147122316) (lf 105563585773596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 7527091336166825705524) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 1130511269750145062) (lf 7852564517) (lf 7852564517)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p40603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x429631590a480fb199c34c407b80f6000403e510f86a2092a886c0210855442e3f4886b11224282884c6670d7540ce0e29032a20f1b9c31886baa20b099c34c510390222072848c26107711d0e848887c8e7f07d40ad45d98e86176439f51018042151a87fc62d0475410631b9040a12f06ac19c909700f543f61518238a1f7223c8778238a1f300e483750f78c52148422250f5880e43ce2dc8212a1e323bc32650ef919620d2876c589095943ae2f7864ca1d31934873d07b11d1439615282388a8f17f4276842a8a8b15142c38546a1c7157c870c4db0a85437e277842a900f0d0c40348f190d623c432445298c5214a422250dda18a013c47787e780f20d9646587e686c70d8c1d28364a1b70a6c35e50d9867608ec844864e8fef24343fb50d7801e002c0cb50d580160662869c23921a3425403c48078c42015c11d432d91fa201a194c32d073a0ca2867c1dd0b4e0fcc3cd8fa7040d3ff60378ffc8e7b177439e88db1232242a866c3c3079a2dda865c7bd0f622d920cfc5830afa10043d3419b833e004c0cd45098e9e14227a9cf7b1e820c047844f11807608a277fc3e50b52416277dcefb1e063d4c0d38f169df73c4477f81af1df53c460da81a91e21432608681528d3f005405c8fb68d371a7c2f0869aa18f248c41fc903107d431630f864ca187185411845018a021662860c6c10de542fe1ff8403049942f61fe835ca17704340cc50b990d623c2855d0ab0ca142de012827b043942d608681589f9707947e58598a167190412645d387ee403a2e8c5d30afa1742858c93310d30e6443c8868a15f0d24856c92f10b7245442d50ab91d241ec22141fd83c607f2854c4dd0e19429e12d8016a10f013c84350a5867608ea851c3f7083142863168442a13f016c22248299052241e47e8906a13b0b841dc509b87420ecc14750998c7a17aa84bc23b212b1afc3ef509380ee2096412909192321f82847c8ed10932434424508d8c96422e11c90898d7e23a2422c9171089421e221908580ee420e44389170fbd420612c82bc9157245445547098bd61e0c3848598923b0f8c20747d7923a1f5c83fc8cf0b9141f61e08410a0f7245c44350758f0641d283cc5f3085141de3f88826a0eb1c142cc507385f617d4014821ea0e317cc326506f821a0552836c5b9080e1ea27d9c3ff1f65416682c85c8a0d7166c21684aea0d31e042da875f0f4d419e3d28351058941960ee83eb02ca081a831c65f09861be2830c3fb20bf1e043a287a6a06b0f8c81a505d879a1a0c3c7505b8b964166209905791a6235443a421383ca084a63dc78107f61ea263cc52f0fb2207a0f8c1f118f61eb463c41f18f761ec4654415d83b6172427881f082af055c007815c884700d43098319045d1086211839b08411f1e3f087c580121f1c3e250558cd2122a825c06d2095414e3c087450f4e161c38650518b96413e3ce904d92522332406c9151019412e29e863f0895412620287aaa08f1b3c30d864ea08b17d410e50438c860922820c34f0495142620087a489ff13fc2848598a07f18dc12450278002409a81ec2e9077140ee2cd84b2a0731c9c3bd503785c20d7a81ac3c3082522ee48b88e88f9b1f3445d8554a06704340ce47ab8f021eaa42fc8fd10bd40c60218016a05f136c2cc502d89ce15526a4d02b0c99351e6a48d470b3140ae81488ea9107232c441502992322092416c03f064205623e9c7d3105920063e98800813307a404c50278be61934812cfeb08553fd647e88ba90373fd440d5023849618dc321847aa02b405440d50218d420b0a80fc6670d7140763c0824d0c7a19043d5501b8c82092a80cc10d032d405e1ed81faa02b24ac4665013829a04ec00b5011826e051c00b500f84b20b0a0fdc59d03f540362cd8510a0173fdc2e550098c86112a7f9c1e31fe5401e321824ca00b0f5420f500389b6145a800c87f0fe324343f847ff91fa1ffa47ac90d11e93ffe48c887c9ffb190c1254ffb800217e4342842911ea243443f48b1925622c27fcc811119d20f648f883c9fef3eb44674ff59256246a45ac8d511691f663ec88b29fe7167c1ea81fc9fe3220c465882a9fdf0f4c7e84fed90fa246445b4f9b8b3e3e6a3d2c7810f493fae43e891911d53fa67f08fe78cce1a5a7f2c855122a24827f1c259057d17a62f385e90d713f862ef85e10d713f7e3ed89249fbb026c3378fd09fb7054421c85189fb30f2c7e24fd79252246a7eac3d308310e161c28fa09fa70d9c1d682c69fa3096414a4fb587c23ed27e7cfbb08213f364378811923e20427e5c1150425214e48f88529f9313542974fc782321c3c2894fc58cf61e3a7e1c2e11f8309641eb83b89f7f076c0f84fbd823206f27ddcfad10dd3ee61ec8141082d3ede0fe81f907b205627dac2d906913ece0f2817f0425236641186bf922e20ba35ec6bd0bca1afa43bc933081e1f763ee88768f871f0c46c85dc9087240c4214841925621027d8c10d002d08560f282149f5f136c2894fad923e24727d5c86d1f5324ac40d4fa79262208646a8820925324ac4944fa581360a527d1c39d06bd3e861e884189f3f104c7cec929125621b27cdc1e3019e0f6c0fe47db8fb6205a0fdc1e3028607ea20bc1e303f5105620b838f08293e660ed83c103e13e5e0ee85a907ca081a7cac48709593e4e1b783e10829) (ReplayFast.packedGroup 6 0x21c0d789cc8b7f3cbc2a4852122da068c0d7917f12063c3206ec5c30b7e015431490f70a422224445888d1ffe1fdc47c88a301ba036c3a085d9000602342ed85d70dfe0fcc214884f097624b4465879c9207240c64c51a3a3463cc42358f38a3473ccc02a861f0886222c44c8f3523463cd43728f2ca347464c25f4f33a3463cca8d2cfeb0c8d468e79580612011467e1fc841e9e573bd48cf8f2a9e7b1dbc79e519fa33e243c79650018bf2022c013827901564004214519f9e56467c79a8f2d0ca23ce28d0c49520f1467e22f8f32a33b10041dc516da1ee14848b6519b8bd21d828ccc8111f31465e1cf81fca32b17c4323431580ae0c528c9c5c31e81464631d844aa0cf3f6c37290668ca33f6c3728650a31f06bc19e8525135946368c4887aa31723a48c4d07b2141194635f8650a1d3187c22185f321d1461e20391858b7208528c1c8e9218946067ff88eb20e145fe77e8f2f036a3cda8bec13d022d45ee2f8864c9257009c49551798dca193a8bbc5fd085545d67f58426a2e7217c00447c98f92036a8b8c3d5082d45be1fc820ea2db22347fa8556a2d70b8c08b51698c7a092c00b82e7022d1f263fb87c8a2b7166c8a3c511225f163c257465191d2193e32885d50c9d448e7998f370a463c3287dc5b9042d43be24480989bcf37946f385989fa70ff47e950d9892e10a2869c4290baa110a852cfeb1f69419e8448fb4a04b3ed42f9802b20493f6e02991469f6f188411c4fb58be6192a7d1cfa3083524ae24b9078923f1dfc381877c863f0c7c287490f80aa243a48cd0fb2141245e2f88650922b02c400b490fa14218b415190fa921b3eb47ec4903821a42ec0ce83ff0b6716cc10a48fd8c7a09223ffc7ff001123de0d4912291cf188486c48e5809a434a471c40120cd23860f18fb691bf18848ad48dd8bde23da46ac6212115231631088c491a7188485242b18c4a0ac2465c6250d5123260249146918f1b2489748c3809a43f2460c05b21dd22f62cd8fda84070774101420983ba08220f9c1db03e507b60ed81ec83df076c0f7487986d63ed2103c1dd040d08160ee8204811f21e4047481990f22062431c8d510c5042e46a810a915b2354469489d91aa22b2435c8d511391f4643587d08ff321ac3fc47f390d61fca3f4c86b0fd1136646584d88ff7232c3fd47cf91961f3a453c8cb1179223e465888e9137240c44d4897922a225a42ac91510a9213e48f884e8fab247c3ea48659256219242cc92b10b11f2e47e87ca914723f4487484d921a213244cc90d11450b7e48c82de8fdf24643f74839922e20e23e0c9170f8118be472862e912f239c31745dd91c6177244ac8e10bb9224e46f85dc90cf23742ee457b919215ea432c8c10af5218e463857a909f230c2bd44d9914e1362242c8990909213644a84849073224c24247fb912e12121ccc86707311fae43283988fab218c1cc42df909a0b7a3e5c84f05bd095e41c825682171fec085408f8fd6023a017c7d5005d00263e580088f931f2400447c18f8200223e7c7cf00111f463e88008a24b078c892511f80aa447a87fc05b21fd42a63c190a8a16f17ec85b50a180b642827eac3f71fa9045e0f381168e1b1e0c38647a38f021e8a3d3c7810f4d1ea63c087a883ef078c0fb41f983c607e20ffc1e303fd19b63c2866c84230794108421783ca085a107c1e5041d459e1e7878ca03701ac80d504180d64102834c40120d141b63c0906ca00f01bc8035165875a0e9c1af516382ee005a8b0c0df002d0a66310915904750a4e149839f0531457e3aa877a9fdb151c7f68558917700ac8a9482f8c3e20bc45d90c49f870ff47e14817902e0e6446a8866a2bb0bb40ac488780c2443a417c82f110e08ec222832f0a360672845d047054a422a8adc2a50d9e4232824c5b52091244e01590711fd6454a404c74112262022852d0a522b34224326501b86b6406a8abc35122ab1904123469f8b3e1a7a454c91f1151454e2f990dea2a301b4804450b80de4022280c50b0a010c563108314a29f187c22142b1a23e0ac487d514d803a06cc03c514b8a461112462c6e30c9d22ce2bd88b3122a23128a4c34f1ff9451e31090fca28b024c2cc514380d2112a8a0c5f30c3644fe367864aa27b17c4862510f8c82443a89dcfeb218923c647887e8a17342e43f448f78db6192a29cc105035205d229bc5390a6d13f627e859891b7198435485dd11ee246446d51398b36144a003c00701b523ee48788fd11f541462d39050a26f102c1ba51358c4644ce33091318e82445448548f3923223ca3fac9170fe923e648688f8a25f09e42fc849b0d09211642282d2906f1aa441b886b120144b613c849b0155218649588610731244630186670dce1a6245bc7e910d62244220487d836a21f228cc75506c5145628a857f0a3121f6277802b0aaa22dc45e8919119621f4488842b0bae1d02895c7550a8944a6221912781b61fdc44551258b3a07e2422c845105d448e01584ef020a10ac0ba887b1007245c4014315867208ea185c31506160ee2885c04f221601e2342c6610d09448618d8156869b0d341dc50ef868614a487f90ef111d14de29b8598a23f1894221511d923221f42a3511b8d7244663a285eaa22f1b9c884491390d6244a88ac91911b61772484c9171211444e44786a9119623fa888c01501a1)) (q (ReplayFast.packedGroup 6 0x4bee0c58191002d4be62d381db109d4b5619092d4a5ef097c16152f587fe16dc0c98212a5e716942d38c76a5e311fc23b863508954bbe1ff817f041d4bb62db818104214bae2db818104254ba61ff818f041d4b9e7fc85caa5cb19542238474a5c7032c0ff52e18b1e16242a152df84124b7680a85c8a593157c96452db8b4e16a4569407d8dd201f296cc09b01a603f296bc4d50a9a13e2965c3bf05924b2a96ac613046115de2bb848f09ed4b4e20292d18e9a0b162da87a685830b141d382c0a59f050c89252b787b24ada966d25b20b94b2e1288280a58f1acc96352c982861442963c4050f514b167ce879aa4ef03140fc456f8ade49da961c3fb07094b062718116a57f019c122529da53a248295ec6a325770fcc2d7879ca5730fec20e52b7828207da95ac60f0459499e08c9266a5670fdc1c252b1879648fc38c8819124e4a8a90ac25124294abe1a7806b2031408606990209077218441d827ea55b0e1c20e439187220d12955c60f04554aa63a787a6a54f0f5492852a585ea07b27f9d2a31fbe07b244ec11903ed215e1ea841c90a303147f94579860a214442b8861113a15e427c52a38d061e42950c7191fc94a7e3598508a53b22ac27c50bd847a42f2344c68f0d1217aa94dc70f22cd4a661f3879aa52f0f2438c878ca52b0f6c06181f7026604fc03f90a724e14a3e05f928ea527096420282c2a5231a8c3ce528f8166005a946c2e1064d4a2e2c484b2a5131cb40af8362a50f3eec3c7486b8a26163c259449d90d61272942c349215b42b43cd52838292144a7f2c3c91fca1e32940c85b103d49fe3598405057e49f603382c2a4f7137c08b527981ca0af2457c819115d49de26885d0a4e3030c0fb9271052949d61fd83d324e70e2c20e5271851e04fc937c60f045d49b61e7866f0f1d49ae1e99246a4d3136c2a052678e1e0c9a932c0c303ed498e0a48326a4c3019c00b525f8716108292ec05d01d9496e49288ad0b89496618b9257807e08ba92ac691018e0a528cdc6392335494e863827e8f3f1ce416c879ea4a30fd41c0841c8b67100c2d9524f87e61e6c7d38208a49b04947df4fe59fca0c12925c32b075a0a42924c14f082d42c61c384208f3f42c43cf524787ee107a922c3f70585490e39c879aa4830b64430523f878a029409781ec8b67039c2d9523d87f64012405c0e7058506e640581b8916b22d4498486b90d6249291dc0c303f9202e408880a9f430fd41bc8fa0a47300fc11452378702108291ac15f0e5a0d8220cc3f5083148ce026862d00f2420c22252318c0246ea917c1c3217548b601a822ca45701240395229836246e4412807a9f6301947d852278c5a08e2912d0932375488e1b2807aa4430d94477917a9e57019c795521f803e424c8fe48438b6e084a3f5cf2b0576064c07642b58c4201347db823b05b20fa415a88430fd5487631085f52385486e00e914d0e86454a8bbc4f322ed23f603388fca433188432652178c4241c2157c5f5003e188402487e10fbe40a435f9045043e23247db823b05b20f1415482af242b218441d8280a427007486f5211807608b2907c613045548362ff830100e6482e412821ea3a700fc8e94f398c023ce2904c5b70429481e38382eaa40b102c1bb473f80721cfa901c615008644ea900c03f063a08a41ed90c8a3ff00fc3098321045d14ee29d844aa3fb17d48dd51fb8c2a010c21d5055812641528fcd1f500f547de03b91f586ca45fa8f9c61f003e47c62fa91dea3df19ac13251ed804201e28f5c5f50c361b3c8c991baa3d3186c32651e7803647960248076a3c7043418b8158a3c3006c30d86cd23bf23c403b50f186ca43c28eec36511de411a8edc1b700f542ae30d86cd2155476630090dea3af010c8a550e58c4e43928eac2750155474e3048317045d474631388c2a39f12348e6c6010851436630090d8a397189400d90868cdb121c33651c985c20d828e3c077212a08e28e2c06b2295470e372864aa3831f043f6c7ed015546fe44c84bca37b469421451bb804a09d410e51b9805646de17d821ea36b016487450d3a1a623aa8d9c2e107fa0d828d8c2d3211e193a8d7c57d0a8546b62ef822ca3570f5c7e851a9818e12c28d3c17b022d468e01a80612295464e81488eb0c9545fe477864e8fa700b430090df05f622143e9821ea2db1c9c28a515d8c0208747f8842aa29718dc304913b849609241178fc30459448e30a822ea1ef185411647cd9932148c3e6888ca1a740a410f50a58282419e1ec8f3d8b3e105a79cc02d0856087c273915c9e67188483344b7809a4532258c4b10b0212da48cc62d00b60a9448c4f318d221bca797c5f3227624aa795c2bb0c7a093277ac10d22c242ea47ec2bb11f93696852892a8a070ffc1b044fd8a0613f264cc0592295228e37d85470e82228c44040dd81ba3bd220cc37f0831232e01384971195240e2e4884f119d232e25e88a1113e3ffc83d90d2910f015488f82a7224d1fde17490a88dff24b43ce45db84c217aa2ebcfeb0c9d16fe44f84bc81bb037479980551e6e11cc2348f3921d23cc22a9c50d0875037679980551e6a10f479580610a92468c21284750c6e0924125829b065e16fc44390411b4a3cfc89190f701ba22347fa855309da3cf22dfcf2b1e6610f479a80610a92015479791930b7e3cfc80d91231e1a) (q (ReplayFast.packedGroup 6 0x3b3a222c04f08890c6e18d87e106ca3ffc477864f1c3a41c218dced31cca17cc18d8fff11d6193c8a0907111e2431437186190c4239643f58d071d0e3a3c70091e706a23cac69d47eb8a9216342c981e9089635d470c85431d9e34843f591e71a9535d68258d751b450c6e01085f3117610ac2a384e71b6201ec03b81a3063601340f18e152242356218dc1e303ca01ec03b81a3035a013c76e92af02ae0c6c6cf4edd9ad245246a74ed983ce078c01f81549da739946558cc31da618743108ce3221e32f2769c0270be6079c0f1864d122623ac6588fff205210ac2a3923109ce337c65d831b007e056a732c5f303ce078c732864d122623ac4778fff20520d948ed8cab1962009c918842b0a8e32ec2738cdf007e0c840ad4e659cca1f8447591db0c9e1b8c6734e6583ce07a47ff90291176387432788ef06ca476c6558cb1246232ec01f80169c3b188430e861b0dc6339c8808ed91dba182c3818ed31c3a37b633390989aeb06b403d4d4383ce079429981989a2b17cc2fa8e230086377a478c61d0c99220e110828e9097488403b4847809e20de0db80788dbb179434e422b8c2608aa01bcdad006e3712039c04b034a01ca313c08b015500de1d083b3052a4c643138cb70dba00dc6d985850b2e00dc25a8dec8dbb00642cb8585195600dc01a8033096a341468a8cf719da1b74688883708e24c7c3b68ced1a0a16142c98d0d0a2213bc5d0483799da33dc68283a10b0a0ebc2c98d1d0656145c41b46dda08a20ac44191a122a6342c2378d0c8c4f33d4313931900320e841d982950dba2bec423804f1096231c6a193270576382c3169324918f013c36d85ef0c3e477a425c04f04f2006404588c71096399402180411bd635d485b8823104e20ac3e087f106ca029c08d8072918f1b6c2f7861f11e2479a423c019118e09e474086db23761f84418884705a60a6c89680411ad24c9c69d8fdb245638040d281b10c7a09346c89315869e391a896c5970b0a12d472d849b225946ee2f7859703ce16342c2859303d23ffc81490b71bce40c472d9001893610a2463c2790b2e16140f481e5089a12d480091bb01da0aec26788c709362e9436d8dc0918f39944638dfca37709e469c8d4309361b6c896c4cf174940064258e650db647d48f34ffb85a60a6c99380fa95f701c408048c7809a188499246dda632006436e85fb118e2bec027922495f700642fd91bb104e1fc413c9225000a02ac24c931f08a239e2463c6dd0bf646ec41583650c4e4c6400c81e903ca115c91291e7009e013469d88c71c011bae3a180768dbb09e431383a107660a542cb85851ff637d436e8b030dd612cc79a849915f53fee13c862707420ecc14a859703ce16140f49031096a2bec98f86790dd62c0a479c1e903ca231e15d80ec9097126c800483789e60c045be46278766189c14d931907420a544258019106e1b244638cab006e00d46828d1519ee17e4169821d2052211a463c6c904f20b4c42388f32052231c85b8ffb008600dc65d4ffb998e00d46f148378b2e161468c8cdb04f200dc41b484b87660ea431382bf05364c6400c8ffb1a2a212c2fd821d104e212416986c90dba3b4a7fdc3b30752189c15f931907420a542cb81e70b0a07a481884b5007e07a40f39031053600647fd93152259435e1a790d6a62b1b240f481e7206201dc3f087e31ffe212416982791a0a33b42fc921322ee343468e93150eda3442896cd191cd637b613c8dec9ff707a40f39031000a3fec03d87e10fc63ffc3f78849262e34648968e6aa62f013c36482d304f234146768d070bf2484c2148d0d08aa4c7a7fdc04b009e07a40f3903103ca068c98b8ffb0332065c995834f1ad206c4723532b80963fec8a4932b0a6606c40db8d709ff71b243308cf11ff63632995c6c90cc234047218ffb84f2126c7fd53178096013c6bd8e871b3a06c48a48e529097345467b8def0d920b4c423884b11e60d944638de30082355c03d8ceb83ce07940d181b1034a37846c38af3869e065a313c62719d60e841d982951b92345457953138b524b7a696d0b900ed2bce0f481e515e60a9c0768d3099d733ac3138dc91a2a1b2485b8827109247840f481e501da34b2675c6271b9234541d083b3052a07a40f28ceb15e5478615382d2906f12d46f68e6a8c4f37242c2859703d2079c81884b5263200d41d083b3052a198436488371a0a32ac2fc862719f2092430c86372626344241bc279106e37b624d8b9e906f09e43648cc7106e37f412486430c6e396c732804f0bde478458184cf1cbd20de1528af28c4f0a94313804d106e08e2675c2a701da33aa68acded262e34526f6c27504f237b2994d329054e0a8c70853298b2e16342c285931a660a946a3532783d20794076532583d20794076829b238d4c8e84a8076a6430f94208531fa63e126424a8d04a63f342c24d8e5ea63b013c30f85f321e201da98dd19320894c660f381e9002d4c5e13b8cf6a62b07a40f3861b002e4c4e0f481e72062341401a803f195633b4812864b09e623bc68e83650c2601ec0d8822b1a014c460b38204a61f190c0379202a61b053c0a1838c84570c64115530b814a07ca984c6870d1a17aa983c7bd1f9e1e3a982c5b70eaa064c2a1530387c20d14208930190b621c297fc59d012e02442cc83a303f94bf6261843108fd) (ReplayFast.packedGroup 6 0x439218dc04d21a243920ccc6670dce1a5201bc31b1b8214c46d6803707660e843768df3051e06646558cbd08ae332c66d862503d2079c8188cc7004e0ecc1d083a908da2bcc6698caf264e0afc125832f10fa338c80d87690eaa32d4673841b1986148c369840b18e921f629088a319be1dbc8ff8cc310fa32c265eccdb03d2079c81883b3075218dc31a8633263232f415f803f054a36f43b98d4a9b7b32c46718ccb198e16342c2859319a614fc28884ef0a422fd20ccc46d1b5a06641d9853107520b0c6de863726522c326decdad03320ecc29883a9058607a40f383a11be60a3c8188d0503c616142c9845704924ca400b8221007e14446c2804d13f22c1c03b8b0f0fbe04bc35f8d7b23a234a26c2ccf91c2238045798d329a0b006c0108d048333115c0f481e707420ecc6f9828f206214c46d98db70042013c6e690851b92115c6db862503ce0794222851b03323614291846d1b79373622b8db7009e07a40f390311b6600841d983a903ca068c03a87e11ffe03b415f846d204636f41c1910103ae47fc6e64e658c4a421a6f9c0370dda131434d4da3a0ee02aa6a5ccc307420ea4673841b0da6102c5ef4d2b86fa0c9a298c0370cce1ba42988d4b1a5533de00f801b19ed352e30186969a570c6c6e04ccf807e4b52298c31b0a623702413c51b088914c629880370dd2199c2c683a90f4e18c435c4531806e199c37483a107660a3c307863122350c6e6d6831b196e14c44138d2b0036352c66791531b45333e18d8ccf0a61350602484551a81368e00d81e903ce40c40f28e871cb645042f988eb11de3ffc1b2842b00f601dc27381a3009a012c76c8e011b2235a40cb81b12629352e18d8531104e352c65b8dad1a5600dc6d181e903ce40c46cf86670c1e16341d48df31cfa18ec2f5844b0d721d5c3d34df38be6199c00d860f08aa3a4c3718df30c32188435d8e0105360aec69d91e70fc21f8c7ff884908520b4c24691049b3f398422a8e5a9a9732dc6d6831b0a62209c695801b03d2079c818804f00ee0d944778d4b1b3e39d26a5ccb7063614c44138d2b00364c72695c1e903ce40c46868d05004234aa413c531196e0c6c4138d0d19ee007c695c45522a6341a413cdad0a6232dc18d882723e6013c90f8da6904f36b422a912d1bd114c66d68cb7063600dc4138d0d1a161b947328ed319ee17d400f8edd06ca23bc32586190c3a14c46a54827904e46ec2cb858503d2079c4139031095e00dc3078cb71b5a368c76786670d32099c8908d2b0fc621247fd86e50dc63a927fdcffb1b594486322847e9d9f07a40f388272062191423f8dad063632dc4138ecf0dca4482894cd431b193b3e0f481e720623a5c74f8e5f0d9e3b3a413cdad196e0c6c81591f31b4e47f48f5912d1056209c1b286e51a563a7a815c01b22a5368e6d68cb7063600dc6d1902b003644a48dd915323e7165c2c685850b26379c90f91eb009a01247438e0111fa34ea8eece5b1cb2378a8ddc64503ce07a48188478a2a7187c8435129996e00dc6d6831b1b4640ac32281e703d244a48968de9206211fa896d21f23d601340248ead1c0e23cc6a05129806e36b418d8cb720561b0c4138da71b4600dc6d68cb7063640ac89686c32243209c0f381e92062005c01f8ecf1cd63594823801b11d623bc7ff836500f601cc0d18d4322413b3e00d8ecf11d623bc7ff8365225224ac03d80730346350c6ca4ecfa2823ed430c861d0a623b3a896c6c323ea34aa894c1e703d240c400b803f1ada24ac6b2512183ce07a46c38d95206224ac6c64d2b803601ec8f38077034601340258d431b1223cc695482784ea47f490f882710560124025884906ca0b4c03d829b0346350c9938d2aa0571b0c6868e651da633dc00f8edd06ca23bc361864e9dbb01ec03b81a300963b72769ce6503ce07a43079031002e341400c803f19da3b4c03d807303463b766a18cf09da71f841b28fff11de45dc8a08fb51a3a346430e86210cce348467c8703213139960f381e91a0e399430f804f206234140108e1d9a5a3ed26d1ccb71b4600dc37486c31b5a165c2c685850b2638747328ed31bce47ac7434ed380361b0c0278e5900ee47746f74e6599ee341c72cc04f23e5387601b86e91b5a079c0f490311c3a341468c8d07004245040278d2c9c3b07a40f390310d8638747358e870c3e37ca70ec1e903ce40c4361861b1b6637ce00d8fb511de0d946d8c077009e36da6d1c31b199f11546de4cbb80b6237a579c08b110d1fae02a91288a6314c4225431b9b5a079c0f4831b0fd632ac6639031197647f481488eb03d2079c8188cbb0bea193c86286e51996113466747eb9b6636b401b83b303ce0e840f181e920620a3c3f58cf70bea007c57988eb11de40a41b2821f00f60bb40d181ad036633c46768d7580824322579c1e903ce40c467b85f50c9e43143728d07089a342a3f5c60d15e647f46ba90290fd623ac6cfc6e30c9d2bce0f481e720621834579836511de193c82386e51bde3cd4251807c95e7006c0f381e500f601dc0d181b7035a01346f08d8715e637726bac5f523fa40ac47847eb803609d48fe921f23d6209c4159029000a013c02687f106ca23ac055864f091a1b0c34c87eb0cce3a1a6a5cd211be6487c8f5804d00923b3c70c88f31a950c6e6d6831b006d1fae3f5863b0c7e)))) (q (q (ReplayFast.packedGroup 6 0x2c01e803900760ad46d686e515f623cc65d85f30c9e21f600581e511d623bc7ff902906ca10ac03b807b0096068c4438d4f21ae350c43e4887910e33aa65dc1e51bc635942fa8e6b0c36192c47588ef20520d94839807b00e6390c0d190d71b192bee25c888d80e203fa443c129043d0ad629888070072002c32882b1056a01dc03d804d0096068c6ac8d891a8606cc70342b58a62201c01d8039007a1944158809b06ca23bc443888d009a0ad2446c36511de1f847ff8dc51bee37f48968d590dca199c31d91771f6a385430e860b1c321c0c2f542b58bea1f84814821f208a0f141b288ef0fbe1afc0ec921d1dba3edc3668251055e0ad2443cde31bbe37742f986e50c42192a403c651056214c46e281e703d241dc403848d0956221c44680770fc21f7c7ff86bf15f641e46fe88c9002e01a465d488d83ce07a40238016910f14c43288807056241dc4438dc5095612343f083651ffe23bc57d9079243a37f2403c2b120ee194429881e303d203441338807208a20ac1b2888780ee01346d448079b8a07a40f180d1051641dc6ef8ddd0dca013431080770fbe0d9435f88ef11923edc7da88868ca30ac42988dc503c607a400c8021003e201c83b86e50d3212ac06882670516377432891b1110f32ec14d8ed28d3340b46f142b18a6201c46e282b1110e1a6400c8021003e007467a888d0972332c2558db29997078c0f480d10516378c6ab860d0876141c23e488d80e237140f181e919f23444068828b1e6a378c6ab860d08761184286888d1be2332c844913c8d33345434c91531a393486246907919f134766e281e303d239e425380f101a234ec133828b0092379403b88252089345634c8d150fc236c268acdc50b2e078c2c685850b2607a47ff90291a2a36cc83c848d01a2099c145904522a6379a68ac4b900e237142cb81e30b1a16142c981e90c1a12ac21d80d108fa1414133828b208a379c6f8804f0c3e17c403b90b923851a666e28667017e030401d8039007a079434c87e100ee01ec027804d0096068c72d8d691bca38046c885f32452435c72346999b8a40a468a8d6523ba378c36185f5043e1a64180860b1cdd34567ff85f322a635a46f2922922ee22ec7238e8b0ee239f2443cdc503c607a4713804f100e01dc3f083651ffe40a4477888715f6034468a90c495f7123425590791c45221e6e28267051641146ef480783c607a440342b18a62079c0f181e505622bec44391531d0e186c3678d1d228217cc47588ef1ffe0d94215807700f6139c023804b034636440cb834f1c8e06c487c8d689a3b37140f381e91cb600f400b8cf5008e47c2688ccf903c607a465d80d101e233f61458f3499f3129c2558e5e910f37140f381e90032000c010801f19f233d44439261197533d62cb81e30b1a16142c981e91bce33d472d4cf983c607a47358cf51bdd32ee0f181e91a7233d46984afb8a6237140f181e922ae201e00c8cf8856314c46e281e303d2201c026862115f6389c71c82b11a6e32ec8438cf98042007c7118ddf19eb12ac678c28b01a132ee026800b00324c9257dc8071b922306310804d2115201e2988dc51bee380470886cf1cb240b46ee4531806e446c8878067100e14c467c8e0123963842298c037221e019c403911b0a62019402386211182006c67e8d0719e2348468c8cbb212e17c468087651a3923063108037008e01dc3ef86bf1f6e230415290871c4d230631090871d0d14c601b80471c6634447058ebb003614c2403d10f15f63714333803700ca019c88d8047118233d46838e011b22006c03b87df0d7e3edc403829b220a3a3a67ac037008e446c887806700ca37143338afb118240ac67a48c19d0234447058d99003618b446080771d821f7c84991049a4333c467c88c11a412bee6e286e915f547462469078a37718b446151939a62447c6f751579c4e38cc71c861b210d44b67058e11228237f26cac6670c761ba435d40d99a7e36546858e05225a006c04582a301b144b68f38cf4a23700dc034910f80e203da805c7b920161e3a883c6670dce446a6c2cd851bed40b601d91069b0f0ecc1d4915724fa443a003c00702e922363068de90b2e079c2c685850b2607a40209077002e379c035861f1b0e06b42918c99111a3fd4816843b094611f2890c03901f1441e307828b0459441631c86baa1270a6c84950d183664372849c6bf0471036606c87dea0ef079c0f4806f002d410e300802d2047424c10e4ffb835601ea11bc56708f903663fa86bf046e03640b587c09dbb18848f84ed98b5e0822769c069264d3b3e2f7864a9d4b019c0764e1d9c3a397a749ce2b1d3e43947024e53879e1e3a6f9cfab082137ae03790429b9b21bc2064873907e21ca6ded10f0a8535c685c88dc9ac3102c6924845854a21148724d4b8ffe04c2673c1ad0a4648ca671c02d0c0248c47f8842899bf47f42fa9192998f0e0c0c3875506c1232e24b88ca806f331c01b4cdb9bba0a8c6984cd38cce441a665cddd1fb637aa663c0852631330e31690869197009c25e88cb114200143f780aa996b180c65a4cb180ee1f847ff8cb0997b1b5425e4cb58cce1b9c34b4cb1995610a2657cdef1ca6474c6bd4cab8baa421a451c40b0b862cea43ecd71036e3582369c603075e164c33385eb0ede1da43864037806e0402298c077212a) (q (ReplayFast.packedGroup 6 0x1acc8364cb19a1e34342cc4c7998f2081a657c3d903f532ae04580231a952bee2d68167040d174e2d487b30b96414446686a11f52174c069820891e71724464d04d0f35230e2a58fc890fb16e420387a690671c9c941480782fe0ffc1ae47e7857e0b0c04892608e7f019c85947038b3e07f2369c4050d661e92328c74b223118ae20385b920da1e9c35791188953101c87d423180760a2c11844a1894212a42cc45cf8c1637b22cbc0210be6437430f85f3218a008447588e91ffe41ec215854d0889164e00f85f521b9163601c81f522221cfa2c2c10f240d15660268fb68aa717cc8d291008a633ffc8148f38894f01042a943af80be04340e1819c86ef079c0f481d88673199c18dc63b0d710ac619c8298855f128c34a42478be6237a0ccc601005a14c2023c047196e066404080368333079c0f4803101b3020400b407d805a180410e404780fa011c22b80d8808f011c06cc2471b6d011e15781e903ce005c06c807d1b8a114415790771b5a0ecc1d4804700d20af4158902d03310ac631a911683330ac40cc8e5f1d26008499142b183c607a46f78e6b003e410c03b82670fc203447ff91ce8333078c0f486d50332099c068848d056243948df8832856337746fe801f0dd647320ccc8451bba410c6fe40d986360abc6d68247006e036415880471b8a01f430180711a0e006c03b87df0d7e03ec0338e0121ca0664743431b806e01c418d40d9808e39e483b806d00d20362158c48d006e01c4158831b80d203ea158c037008e091c6d6807d1b8a341c2e7801b00ee1f8c44c8cbd1d0d091e6d682af00fa079c0f182470036007418d8d0519ee33b423391d31a1a34040db807b0fca217c158815b05da35841bb42b180fa0c6c123801b003a33b468284671a1a33dc8e98d01036e01ec3f28ff51b8a0abc1588d0b09ce15642e18d248637091c00f8da7205a3712158c01f0042078c0f484631a0a378c2538cf0848f0c6c1238dc500fa180c33386e70d2a1a5c24684ab04ce0a2c158804f1962378a158c04f00ee1f848148cab0439091e6e2807d055e091c30186310cce17ac37383af0b260ac4386871f045e426c34b42b18c0618c48834247809e01dc3f2885f0fbe41ec35f87e1006e36b41578dc500fa180c2cb83b30b1a0ea42c2859305620b0c315863700d6421c2ea86251a32351c6ce92250116464c3e2822f020a091c1768caf065e06ac1b942b1806e019c158462b887a361499492268563330c15845cf8c06199c37386310bd61ae42c683a920bd14c62148ff104390abe1578dac856b19440d887e710550abe15782b5003236dc18dce651b910ad603e800b006e0ad46e242b19cca3842157c00b006e01f4158845b009a18d401d8039007a00640058dc50c060abc18d8d5700ee410c3f087df04ce3ffc35f91cd21ca12344888d7a8637013401d80191b8a01dc3f087df1ffe1afc872831b242610a46f48ead091a410c1338910863700ec6e286011bde0ad630186670dce1a540668696855f01346e28d651bc63984157914d063648343ef8e6b1cde1afc33385eb0e0639cc31588c3264a34e2158c07d08ae01f40058037007636a422d803d00320ad429886d3036601ec3f087e51ffe40a442f82b11c8647646f042b1801600dc01e803900760ac42c985850a22201c6f184ef074216341d485850836173c6fa840b0b8631b2403c2fb0ca2481473a46d39cc237a472686998c0248a2328c601237114c62c9800b0c6a37142c690410da6361c2a19008856b002c01b80391aa50ac672f8d6d1e6a392c3e98e96855f06cc73081a3034a44a20ecc03b002d01f66e085311b8a078c0f482b1056a01f400c8021003e33e434c80d1089a33f203ec2b5056214c46e2865103b20abc66581d91b8a33e421e907711e600f401c803b1a72397c6b28de30092367c03b81b30fc24834814807d1cdd0abe29882b10ca20abc83b803d007200ec7118e6b0d9e32ea157c53105620ad432881d903ce07a41579031089a3cd474f8e2b1c0a17d444342af9c4637f443e804d00ee388c9948afa83b3371467c809b03b2078c0f4800b008e01bc03480d111920a2c2268de300ee37f41578d388ca30ad415885311b8a0ecc0f183a903d2109440386510016011c03482bd1192129c6ca80d104ce0a2c03b90431bbe336c57d48c99c5623247024651900e0ad415885311b8a1944665cceb1c0a01346654ceb87660ea46ca80f10579332e675862119964c94464cd3f26462322665cdc507660ea46654ceb9b8a0ecc1d48df71c5601343108ccb9b2a4c9415e4651900e17cc21282b5056214c43288df71c56013498c80391aba486c22a8e2e8ca321f49948651009201dc57dc7df06ca1afc4778fb7225919466998651110f013446f487d81a61944078861b0d9e38140268e1c900f14c41589077007600e403785f3056a371443e88071aba355c6b69141094e35ec47986e91a52012482182670d35201e15890770a6200e401d85f310fa01bc15a80711b8a201c3f08fff205234848bb88bb110e23cc07f8dc508aa37a4758807da08a182c133807c910f0ecc1d48887058637aa443c0d30ca245040788e2a900f41dc01c803b0be621f4037807700f601240d9880711e619448a08dac900f01246a08d3e8ca3165c2c685850b26351c0788e9e856b0ac42988651100e) (ReplayFast.packedGroup 6 0x24a488d52a988024aa2994c3230c260c9a993c70f0efd0a061e68281218e1e426e2c2e11b8949f62d6854d24f9053e0a78faea64b41cc40e532390420e6298fc2730fa94c76192860f1ce54c6626186eea03b4074140531787ce1ec4209434787d224a442c834710c14c56128827c9f5f15747d753118b6e085a985c5710cbe1dfa983cfbb08254bfe24a8d3ea5c7166c25641938b6e064c10b52d58fb624c23e3c7c700f10e161fc8384a49f206492750f7a1ee0d828c9c6ab23254b2e2c885830a214b260af81bca55f111c2a252a39f9a104294ac4d518f316b463c529187824a2e0938fbe861f0eb41878290a50710ec8fd803d051d138627087470e3e39d293ec4d518f144a61f985af22524aea933c5650a893e9e1f98fa6a1f70f3c87d435d85c20d723aec3cf0eb9487604d921ca4c33ea48ee524f924e1e42926c21300ca0852924c3d7029603240fb5243923624a467e523b8b0e084a91ac2a51ee943de32090f689cb13942cc522f8b5a0fcc67e8173225106e61e781b91f7d48a618683b8a44f216440752218232074a90ec7db1a81486e170874f06bd3f8e02f819c9f4f096415e8fe301a61a847d38ed8a41b0b0c15e863d240f01841254fa79f4e4aea72cc4051cb148163a7887ca3e713c43c651f188063f026c6c68f1b193f262a68fc8a3d71d540c98360a3cf05941a44def8b3a37ba8eec5af20c9476624c878ea34b0b8486e8fc30f0646928e7c3e106de10423aecfbf22ce04643ae486b8b3621aa414c8290e3547361e1878ca3871d7c3d551b98e5a342a3ccc6bd1eed0d1e1a38798a34b0b847e183fd0f0a36728c9c6870cd946163938149065145de31c8760a2c7197c23e4e598d6e1ad472c515d8d220a4a315d06d0d5618aa74bc4070b723a5a1a1c3431e8d455e01e8510a2a73784499514d9ffa1512896c18508921512894cfa7040d446e6859235040d44662bf858f096944462b881d2a21f21bc20950d787ce435a810d2bb20423b626eccdd91bb63f0a883cfdf1a8143f63a7815f06c143ee7d688111a821e3c04d866f235543e62be928aa1ef019c12450df8f0a09741dc50dd87ae088c3928324a1b31a8437950d79236249c6788de09cd7197c73550c382fa458a725c0cf1c9542ce7608fbea1371cb443e50978e4a0ca2849c17724f5422e7d58206868f0e5c1558346a1130fbc10450739f5a1e3a82fc1e705c63f02815c3cf20563efa829c65d0e4a1dea740c0eb1d0141361108145065141260a592e2a0573f7c8b3501d907e2052798c4c31e61402621784b09fe3341c40e4fcb8b723eca7dbc7dd20693b7609c814b002d3b4e20082e10cbe39bc284874f1cb61aac84c835e9d9f15f40ff4ec19f9a104a75dc59b1c0d3ac621684b09d5b1b4c3a586b30a12101412c8e469d3f4bec1094e97a03a019c8c24e9381363502747c63d1d1701ac1244e87875a0e7c1924e8181d2005a73ec135002d39e61098fcb033939d6172870c9ce70c94193803f045939be172871f20a539ae2b8877a9cc31d348244e5f85c6005a72dc7250eed39667e082e50bd539362b3877e9b63166c2168db10a1d392e2cf81fe8ebb1c3c19547598eba1d62723c2bf1c720b0a721c5db077138e6033824a9c673f3420a4e2f8cbe1bda715c2e50771389e21987290c2d0a5e14b832a9c470ee412e85ea9beb0f5c6fa4e1d84460a4a70ccdf320c9385601e843a9c2300540ce4e0b80c20912703c42d0959381643e910520d9380611082929bfb10b46fbc5690a2937d6148830986120ee26f8c5b9080e1eaa6f7c14f03fd37a61eb859f019e07fc18b82929bcf1adc2f547598eb217aa68cc59d1a31379612e866c9b3f159c6cf4de387c23f3a6f0c7dd0821377e2d682089bbb0f941044dc98d6a19b26e2c3ff0771370641f92ca9b6f057c0e8461187b218426d9c1730b5a081a6d8c58f095936b633c878e9b53052428a4da7885e185a6cfc42d0a2936762f58753047e0d7a14bc3ad052d366638891148ea71d243a985ea8a070b842814d9187b2105a6c6c3d7044609641484d898d5a1ac42f54d8799b64a5268ac59d1a2936163108ece9af7078c97f4d6d87864c1a41bc04d106d35a630f91c28d3f003434f4d0f8e4e343a6b2c3f1252133ae2ce8cea9187169446148f18be223c26b0c04f0885357626d92c89ab316b49884073803a01ca6abc5af249d354e1e3924c9a9f009486c4d47805a45720f0c02b21bd077e02990fc8217077c085408f83c2023a6a1c3cb2615342e2d78d0a99fb0fb467e4d41879e07ca69fc02d239934ee02d92269a7300ac8bb453b8c7614ea69bc1c5255d34ce02f922e9a630f34951462587b648ea308c59d249114a602c85288b0b1b2431282a70cc21aa2118c60f04610c461888584894f18442534d2b808643da694c043218534961fc92ea9a4312ec2e54d1d88223f349854d19882e07f404890129a2b40b4307822f1a2305340ff4d0f85c2053c6954d0d8b5e246c4938fa912521f7410492bb054e40d2685c3f30f35341e1e788111f5a3efc93391669a0b049c680c3cf1f7d33f62d5924299f312b42588cf78b1e026c28b811903d933d63a48753261116c62d884010f4d33c62d78fa91252081c19e879a99db1edc2d385c899d7053c393851299b7030c95b4ccb82ca3e5a65ec74f06c132ee2d285c8996f))) (q (ReplayFast.packedGroup 6 0xf2c7df5461a84224c2464c8c90b95517e1d2839b064951760a081d6a8b7013447354598ae211f2a2bc3e720a151561e890a2a8a70eb41708e469bdf0f646f7517d89be45f2854c2e5215137160f28dc49a3b0f2c68e504d9dba105a187c3d7044241341878322a8a3026ca27c3c103e54c5e1e19316a89b183c34e544b809e43a28d3c15f0a8942b627191a68c0b1814304832486970fb4856834aa89315445fb5447a88e26dc2a78c6aa88f15442a589b8a88b0f9c983429780860a5aa21c3ef17a90c3e1eb830e91e7169c479544187b2397c76e8326a87f0f0c990543d82be0c4aa1dca8b1a8627a2a1cc0c1002d45f6171917ca86f04f428b522d8c1e48b28d3c2e3234d1b762ef86dca1531c848545435827a005aa19c3d7064d388e1eb8e22a8630e6c3d54e7d807239f2a17c8111a85492e1eb924a9c2b183470a52dda82629da80ad015040d0c4e2d492dd040d0c261898308a33b1e04170919c852f0f5c01e8041052d50b630d864aa8570f8c9835429875a0e7c195542786d207521aec06500ce0d72a12c3d903c6508e72f83b8a84322b42e5541f9f761052983c3c3260e4732381c0c50e0550761b78d6ca83716a41f294198b96405410454179be60822a0ac57f022d504e53882c914dd4b7e2d483e525bd50463418d6c8a5716942954e1180223842810c9291f5209641fe9020a81f1674312415b8026002c0ad420387de077410153738e3a4dcaa06cd431f9a4cbaa05c3ef15f5502614a803f24dd501e69592ab1e2212c2a02c56b2022075aa01c3cf10223eb46a0878f01364f2a101cfa910b2218410182a9068950067eb878ea7ff0b649ed53fd830608f41b153fb9e2248e40fb53f98c06182c3bb51e787d6479a6aec59d1ab90ad601082b4904b01e4412821ca7ef0bac1dc53ab819204fc0fb4357880e4814968819c85d70d5c175530187c24c02385c3fb27550bae089870b05d54fd616c928187d64a02065c59f027e032a43bc87719f94fce1e1836b252e4fc67dd891ca7df1c9c93153ed8b6e3a7a725c3db1c954e5e1e983f7272d34462ce83db019234429f5c5b721c14fa61fe93988f17483c9558f111a5248e49af426f878a09bc17e82ef0f150c161de83048197032c0fc53e787861e3a9f1c74727c54f963a387510d114f8e3a89308a7c30a741a253df85422182384c63f0e114f7609492d6a3cf207c42d91e6a7b709441e287d4a7b30f548cf51e785b20db48f353d78eaa15743bc4e3386e238cc6a95385a70a3efa882c48722094c061b59300a7ab183c34a53d3887201129e8c74d275d4f3e1e99250a79b0db41a453cb8cde0a4a920c3e924814f2608c8516a6eb0f1c09293751aa5438e3af90e2a78f033414753c59fba21ba9acc3f326b1454e1f39152a6070b6498153c3a76a1e729e0c5150b414c0e1b59302a77f3ea44949020a77b1c640948fe48f2319bc3878790a6573efc8b3811926554eee1e48daca7734e0c7ef9296a76b0f3c9da53b786e24a8c6a953b5925a24cc9d9d38b1bc149ce1fc9272a15f05a485753b185ce0d829d7c55d21c14eb648d880f078e3efc17c9166a7570f4c20f53a982ce06f29d3c27310c1239631688e4a38710048e153a58c6a17aa17ac39d06c1064e1ff819284fb0bd413e532b8e1e3eba7d1c3f50e9e3e8a403d32b10250ace12883e305661f5411982d7100d4e2e1e7938a856f137c26e82ea812b0adc04a479f87d21a8c2d5879ea15f0fb439c90af19f94e8e08f812b0fa11e2e43489270f1543de977817f21ee201a9cdc60f27354e8611e82bca73f0ba49cec71d21514e6e01a822ea7333ea4494911b075a40829cbc2591fba24b440e9020a72b3ea449482070a4a1e6a9c9c755030e14646f59266a7231b1c3c74eb189863ac29c7d3510b1e41aa9c6c70f0ef14e2e4088fad1f7e4e2617f9166a6034c0443c53878e461c746f35301a60210329c2c30122cd4e0e1e3812f1f7d4e06437937f87c210427eec3cf10223eb47ee502187e640826d9c3eb1b653f766a08fdd0f1d4df63198760a6f720447df5379a6be4dde0219122a6eb204c42a8302a50305cc2d683492502081a9b9c7230bd5493e1e7924f1a814dc601f906ea6df00ec01c8322a6db0efc13f4de78d6a379a9b5c18f09514da631e86b882ab002c0aa5345a0de4d129b3c327007e0c92678c3ed19e2203a9b2c5af07e6081a9b1c3f319e13b661f98ed8a6c310e40a8900ca6bf166c25a858f0a2d4d762b8847ea6b74d1401a8322a423050490892b6a6b310447d591dc8173097c05c90eea6af34ac25853558d42034c16053538ab6136c9a8c42d20194d3e0c790bca69b4cec48d46978c161a5a9a5c14b2693089c1945153a2a61e729a3c23d217a019416050c7a18e1e2a9a2c323265208b29a1d0c705054d063078696a2c715c48b1533f85c21c9438f8d9ca1231e14848533d89b6156c2cd842d0a1d4cee494933b0d424aea99dc3eb03ba3ea44948ed90682034c430824f05854ce60c78189002d4cde8f7806b05794cd62cd8fae86830fb42d78d0b0682081a715c7831c554cce01c803b065147be16182bd0c7a092a817c59b205d025604a91eea093167c1ec9048a663138c2cc41bb867a06ea997c3bf08254cb640f932b901a06f28f5c3ff23d5053e393859d029d484699492110645446e2d783f31f52) (q (ReplayFast.packedGroup 6 0x17cc71245ed8d7e17b42f98d3b1bfd17b635f86291a7638246ff846f197e013c6fc80210dc6477a222cfff0c5211140108b6708521cbc75045298936547c3c287811d8a3b5473b85f30a523b2c72086db0d7a1ae414d863d29ca387a294c5f30f0a1e04816860f0d2a4d04693848d04ce009c214887b10fe1afc3f886271a9a23f435e94b91c3d126e36585ed087a547c29485df0d96548c314872d0b061e042c8849b29d21ddc32388eb1ffe496428b8edb0f2a32942b8856d13ba32a43de8c7d070e30b4a5781291afd3b6e76d8e771a72360a24dc43d2a3e14a42ef86cb2a4618a43c291ff0ee2549473b8d830be600ac32388eb1ffe10a424686951d96126c69380f5289633a2a92c3a307561e043ca856d19521ef420e8c7caa471cb423d87752a43108c3be46cbaa3e370a294c7850f0614a42f545ed8d9e1b2c7204529aa3e183c2948dc70d8a370a294d51f2a42184c30785ed0c520e8c2c195231d7239a4764864711d623a47ff907b1a7214a488f8d791b36351401f81c7021a019400b80911a2e009c21584e703fa41baa91c6130bda5484a8f95231d7e1e1c76255238cc218a43c0864711d241ec3e186fb2a461cbc5b35523888a11bc67055218c52547c7548e630be6548430786131d563acc36286610df6191c88a88eaaa431e143c185eaaa3f1e143c1951d8c12545a766cecd23fe35f2a8dcd7923fe3b22a8cce771d6e440476d55178cae17aa376c7850dda1a52a8ac5950b0612bc81684ac96270a9458954ffa74a1854a378e0d29fe34aaa89c79519d1544666e8cbf076a0eac15f951119814e9630493a4aa230a94584550f809606ac8f6511d9c7a38b422a864f1c624474475550d8f0a1e0436186c50d7238eaa85cfeb1a71542601091a0a8df1e143c1946eaa0f39447b88ec90c9e23ac4778fff06ca44047fd8eab0a6a366aa7ac521087d0a2e3c293410d2a0a2c2468cad004e41e229ac53529e93a863399114855f1e14875864f0d865414a8390471d420abc76355078f0a38dc1578e2caa0b1b943668e3a84630c8411854f58f061e04320835b0ec1478e01f91e2a2f323ac3274cd18f0a1b0c37286db19a20abc66c513fa9e239ec2f8950522f238f273dce7b0c961b94a7a4e7b9c5a39ec31d913f1d4154162f88ea3089a3a32a7bc7850f0253daa81c5f30f060c64309872b09ce10ac7f59218a173192c85c94baaa031b2442254ffa9e218ec75e8267009a38d4422844d0daa3a6a9d2c7850f064e92a7ec10d038e0672a7dc01b003a33ba469d4f10c2a1e142ca83b70b16160c384863b11a63b443628f7091a753c431d94fb1d8e384c2f7804d11a553ee36286cd089a3a7218dc7850f020c6aa7cc7510a7d53de31d86c0a9eb1b34714863b1c7553ce31c86c0a9e31e143c186150bd553be2fb84ed092a109aa76c29b0d8153ae32790470dca113475049178f0a1e0c48b85eb0c3218ec83890471cd936be76391411cd1245e30786131b5e18847078e170db6245a6d7c8dd22f63b22697cdab1b5e3f6c69754e98be617c473854e7898247ea46cc62d03be236403e54e580b64232151c2770439014e02982a32119538e02a914ea9c31edc94c54df870e428aa6ec4bb0cf2402aa6dc5f3218953661ea81f6a25f166c8978516a11b1884846512180664482a6bc6a320a1535626486910de9534e1f285a920b553461e6867b201539663c08e58a99f21bc43a94cd90223eb4456815d82ba459aa65c1271a023fe496247a787f61e9aa64c16520ca0db4996482584ee2092a63c3d71f82437c35d54c58daa2112a61c4c90de9530606284b0a2ab362437a4f83a2aa3e0a3a3c7470bd552fe00d8076a97b007c03b54bb809a01da84fc62d213d52e614d8d3aa96f1eec3d68c68a1670f0c85952c58a9632ea2d5c3e70b564b1498b54b58f62327aa59c36f12f151862d39461253152c62c785810a1d52be6168719194952b64e3898b014a252a464c5a7119152ae2cd850e9fdb13b47f6415580260552a54c0c70525517e1e8945f0839529e1fc93eca94b05941f58312a20734048818206a947354c8818afaa15f0b6485754a1859e4cbaa4fc5a707860f9c2e588cd119e235c4948fad0fba4a643c684110e5a1c3c1b4877aa4c70b841bd9262a93b0f0c167867b250e4cba207c2cf081d526e20287a4a933159ca4bc65708e94a7694b8719253952561e38fbea4370fc4479519f92161d02849c37d24353b4e1be8ed2908f007c423469f83c61a7a6e4c1372125343e1308dc88a770f6468743b387a6467a1d0c06d0a75011e1d980470cde0e8414a482f80b620ba2e9c3f30ba549c61ed92709deb019477a549387da2f22a3ec3c128f9524649b854f140d34361f18d0ca09f169c82785c8a86b1c9c21a94350a25523e1f383e307c22f52a46c3cd0f19522e1e581f2a9134b547cc54878b4e16a45415485a1ae4172a41d05d1429520655d8cfd15a541ce1e19072a30b0e248c240118022002c068547f9a862e12a3ed2a303e542b609a90aca8f7169c2d485a515dd51e67ef905ca8ef0f9457d547580d642eaa39c8111a82026c1eb8295075a341a7d2cd071a820eb47d2507d87ca41f2a38d0150b9551be32185eaa8db2e149178b98a8d7446c48d4e1589563852a34d01b0a7d185e39282230c2d519e2d3905aa8cb163c2c08512a8c7) (ReplayFast.packedGroup 6 0x151a145c7330516154c71b82d11fd61e522a9c7850aa63b1c9a084c90889154e30d86cf228223ac7ff87950aa600840138cd901ea345a2a9c7950aa608b43098ec90a8e1b8a3e6d50f1b35154e01a84550aa51e5695a844500324742399ce691cda3894307946f1bfe2354026845919910a2e14582d11b5e183ca37891685a317cc8f48e3a85174e943c28595076e162c2c1828b1c6e40b43078cff28de1c240138df908aa1dd4a81877c851723ac7ff828b1d8e40b468d802708aa3abc45d85471d990a2e4758fff0be6186c36782d108aa11642a9860f062e0a2c24680210851154e7558cd91176154ca8d42d18d9e186c3c283b50b2a1e0c1db83a30b16160c168863f0e121a2430982951d9203d466c85530dc7115475542d18d9e23b442488e90d7e099c1da83ab0f021ccc15f86e31c360a9458a82d10f623b7a399c3b50f060e8c2c583ab0b2237ac3218ffd00de51bc344822508960a543f38455031a150a371c3b507560afc6d58781054a156458a879508b233a2279c7710dc511163c2944c862f1e149ea42ff8d96320a0e4c1c91b690a6683d86bf21fe427c39987390f8619cc5a441c98f0a1e0ca8e82ff039200ac08c82992a2a160c2c883170c26145c222861f0f9a3a8c2798b430cf240923e6d1a11fd6274a222ce9b1d7e12542798b42862f0bfc2fc81c900560a64a8a87850f061e0418b84451d3612545a48429168e19c42f5887b0d8e186435f8ebd0f86426431c8e0d1d861cc487f4445862e0bfc14c9515088a125436c8b46888b187c17f81c9053210f41d183ab0f0238b436d902508ea13cc222431785fe19bc14c86f885ff072414c95150f0a0e8c1d5878105fe3a7430786950d860c5c74d861f204a13bc2798e99088b3a8c3b887cc862f1e143c186ca85ff0a6421e87850f06111418b861305fd1b2e32985ea8b2f3aac8168cb0862f111414c843d062e191423a43178392046422292cb0532545421e859708ea2c7c18b444583920a64a8a8567088a1b2c2cb8b1f062e3ae258fc7850f0640b43078d130bd6195434a459782320e8c2c1809b092e07fc5a18a0109e604bc0938ebf163625bc1c485968d9707242228f2f29b6542c489444587460eac3c087710eda11147978b1f0d963b2a58fc3a307561e0481686cb1a4d11161d183ab0f021b2c76241c9888a47fc2c885830392159c28749d38c3e1b647da49139d9240b468f41c983920a646dd48dd804e40023e6cea70d97106c326c56d0935072622283a307561b2c24a84970392474c18b902d1a0633fc20d8d2708162cd218bc6090f0a1e0c71b85eb0c6e18c470781cb92323b1a0e4c495092e072c01f8299087a11d423c81c9062e193483788dd19e601643e648dda05a371a3e6d0e91a2519368ff803f0c990c5e2c192390c4a055a0e5c299087a496418b860f2472345c23a81cb0186055a365c2992a2a2d02326c3a30b060204a2080b103f9165e72b87850f060eac1d886090bd618dc319835f1c2e3b5c19d8b28888b0a64a8a843d1ade19342cb844516861b2c6b9847709da108c6bf46cb8f021dc46bf8719163615b41c3849b1b05165e14c8d6f2a2a160c2c884e70a2e4b2c309876d0b2e35da326c495092e17b66bc902d19dd165e3c2861f0b2e33bc6d286c30db21a546bc45978be640b46bc8d5f092a45d446e4445853254546b78597088a35cc6b183a3075617b43b68d831aee1b847978cef205a357c20d86f908162cf22f6c299087a1e143c183a307620c9c1178035007617ac659847919de472c3188d7c8b2f0e8c2c183b10b22183c30993291af235fc28b849516861c6458d4445853210f42a484450c1211d2222c549087a1e143c182ffa92e17aa14cc2990d96187c17f91ff1b6a41c448988e920f632646a884451b02406c8508d5a888b187ca7a42ff8d96187c14c85492a3e10f42c185910a1e53a42cb8e710c9a23a435f907b1932363c17f84f11ace17b423d42ff9ce215242c885830a1e0e8c1d8847b0bda359c22282ff1c8911161da83ab088a03cc69745978d960a642cb85490b22160c287861f0f9a13b42778ce11afe17b48388da111d241ec64c47cd8d96187c81390e885ff0c9c17f8b1e8dc70c64965872a8bdb00d41d18583038641bc07a81fc8a53148470d444580c20d3c07991ef1c150c560d787cc853311142f685290d96274c7318e4f1d6a17c430f917b11d623a47ff86bf20f634e43718d7319aa0a64704901b236a365a14cc05b062a0a6484f8d97065e146c1d749d38a521b2c2f8861f0c9a23a483d86e30ada11bc2f683a307561e04674841d883a126e865849a8daf23a483d86e28c531e043144529888a547c2948ea91d7e1d8c76145298bda14a436b8dce8dc7187c6b046d7888a1d8c6ea452987460eac3c08e4f1d6e38c420d86e308162cf42948b3e8bdb11142f68dd48c53275c3d789d28bdb1dac222951f1d523ad430f87651d66398c75485f31d6e17b46b98d391ffe23ac32386e31c6117b692c860f0f0e3aaa222c4cf0889126e24d8b3e8a53132c24dc7af167511163658529093618a43c285ed1d5e39b42f984451d8e40b430786951a3638ec24680270dc646f2222c5f30c521e0436b864711d623a483d846f088a33722f6c6290f0a1e0435e86b9053618f42f688e9195237fc2f986470dc637e2654c8c5218a))))) (q (q (q (ReplayFast.packedGroup 6 0x335c36c85ef0c321e0421e84cb197e091c31c864b19ca23a4063829889970c5c053841d19ae1b64002866f097253c430a87850f061e0484c86410de633746729513193d10760028d2b0cde0ed41d18295000a11a49bb8d2b0b06164406380b3010250d48fd4317800a029ca7886190c8a4e943188637062e11ac123cccd1982337465f8661054a444c85040a78cde029c20e8246888b344c67d8d2328b6340a20ec4b9000a53c420e93a50c761bca20ec00529e2194c03884b908f9091e053807109720014695826729e2091ca7f831708fa162c2c886310c6618dc29f841d088a132c7188e2906a238fa265c04d2a0111162c585910a7e380c7048529193510762c585910a7e3a247688eaf06a314845af43178dbe1b1c71a86311c75091e36c8b50846f496428940a7814e1b6411b8b50814f001411b8467014e38d211bc0050cde159c83191fa839308dc8fd40a78dbe2d42002c0050972072403880a7274a091c321806f0896158423f4247848e029c9d281c9000a0c5c36c85ef06a238946ff804d0c4e237c14d94f71cd90d4600282470392029c9d283170db254247ff88eb1b0a36aa18bce671c1a00842fc849505ff1ccc2144247814e4e940e487850f06091c7348eb900420bfc763863b0bd6184c76483171c1e1884026884a8637188437290b8862f091c3c18785014e0bfc763863b0bd6184c76481c91cd200849d28eb9000a23f471b8d450dca012403b87e106ca3ffc477910111e23aac7b8876b2a0d0bfe12380a7274a3ae400284b90d421b343798b50848f091c05393a50392001425c95150f0640b43078317088a1a24a37863b05fe125c6898d1b19fe33ec2f9888685ff029c307946f274a0724733841d1c4a23046ff4247814e001425c9515076a0eac1238e69083a183c350946f1c4a0afc18d8dfe848f029c9d281c9000a12e4a8a87830042091c75c860f062e1114344946f1c6a186431d8e0d1d7a0a2e15286e2848f07240108071014e4e9400284b908fe54542f99079110a3ffc3f488eb048e0c5c26586c32859091e2f982472432383a123c0a7039251bc3098ec911e23dc43b585350f9a39420e4c005097254540e487850f06091c30493a51cba0a2c1a88e85092a0bfa1a8c609000a12e4a8a87850f061b2c18b428b8392091c9d28e29000a12e4a8a86c30dbe0c5c7424247814e001425c951505160d441238cd9199240b418b84cb195a1b0c30d8da4848f091c20e8dc70997001425c95150f0a1e0c816860f062e17ac36186190c76369468d441d8f0a1e0c7348e6d0c1e106e31d85ea848f001425c95150d9a091c734860f088a51bc71282671bfe0a948d842478c36001436685f308ba191c4758fff1256106c45d8247122647fc2f6441b8b2a162c2c185910b2d091e30d80050d9a17cc32388eb1ffe24ac2a380011b8e40b4307946f19fe091c67d43518516001425c95150f0a0ed43c183ab1d72399c816860f1a2651bc2f58e35092e383431d8ebd057e0c6e1528b0a85170c6c6e18db508ba0a2c031946f0c263ff4321844b22be162c2c891491b790a2e00284950db219bc25c95150f0a1e0c2c18591051618ec2f5861306a2385c22e8e090a1e13b437c8c8886a3188431d86d90bde1e143c0864b11d63ffc8d0800129da423218dc66f000a12e4a8a8cd719921b6424a86f9168d0a2e3798b46800b00140e4828b2a3e3a0a145d3a51b8600166dd800503921e141d183ab0f0217bc145841d1cba39b418d84590c761b0c66486c11cee132c14d849b0c4e106c1a88dfe883b0a2c6dd841d039236e43c287830f02116466e863b0bd61ae430984cb19d2115467085830f021644287855319a913ce3d78b5a883b36ec00281c9083a193427986c48c9b0724038864508f60e8c1d587810836193474a441d851636ec00285ef083a372c3c287810c761b0435c829b0d860d446d58627809a423220ecdbb08aa0a2c6dd80050f0a1e0c20e86190c4218742f586130dda1b6c8bc8fff0c9e23bc1b286271c9e382475a950f2036365a376c0212a1a447220ec005083a3ffc47590ea883b00142f787850f060e8c1d587810f2a1b6c32588ef06ca189c757863b0bd61ae430984cb083a5462313c021220222ec37688370c4e373a3cac7850f0638ec718863b220217ac3098e3c8c4f184c8ff86268ddb39147278e57117647fc6b144f38f06184c8ff84f28d8b3a343c38e9486a3162c2c886431ffa01bc8a48351089611542a1428b9b76001436286450cde0a2c5a84627a8de356a145c6a10de1029e0e48db8800b07241458e5d1d0a1bb47418e29014e3a243678005199a48b4133914111da21248f080f31a79029e0028ccd245a099c8168d09004e1bb474185f30dd20c5c246907910fe3ffc3f888eb0c4e34f447e92191c0500168168d09004e1bb47418e290f0a1e0400291411d121ba418b80a7091a380c83c87338e8652ea053c6e926d100162f9902d1a12009c47588ef1ffe1fbc1b28795085601ec03b826709ce068c002804b014e364c0f5812726e235aa376c60f098a1bb2145c7850f064e941458e671d7240b43078d1328de17ac71a80271c1a186431d8ebd054a1b8c22c8cd68dc701348e3428b8f0a1e0c2c187810b220a2c31d85eb0d72183c3098e691d923b2c22a84cb1d56143c2a9c4ed16b61ebc5ab42d1a302) (q (ReplayFast.packedGroup 6 0x4c82668c1671e4533361e094d299930f0ca6948af87b622ba662c7bd2399237620288dc9983415c2084cbfa85e233a65cc4cf010e03fa659cff9251532c620392d0995b3ea46d94ca9873e4ae258fc12929912c4e2e38ff91aa50bd620083810e9e0bd49284353880216e4109887d06a610824e9c3ef2945245e04d948a9227001489d490187fe05fc8e448f18e4e15ac6d448af81863f4227cd383115e13e2476cfe5124e0e4c6f048e7818a37ba46ec6b30585221e1e8888691ab101c975489b8b3e49da24fcdad0cf2248c44d849e91a70b842008cbc9183021c0eb48bb9f9a3efa443c2e106f20c9a43dc3c3239d212e1fc92ac908b197c37c48259ff217323fcc3690eed1fc61f8904e8fcf057c39685448f9b0f441c392b88f2b233c399cfad252d1c2620090928ddb021ca2e46e382be3e5a366c5a729c11b2e1fc92088d8b0fdc840464d920217ee3fc80da854717ec151463388064baa314c57d082d189e2da85988c1316a41f594708bdb100c10a4597a8f2350a2cac3d129bd16461669034893b127472945538e1e40aa29ac407083f0f4420f452987ce1042290c3cf10223eb48ec8d408a0b1c3c08c902a8997026c222d1071ca510762fd88248677012c19d43b1809e007c81143518bea192a19dc01f035601e218cc3d5248d0c5e1e68fc4857f125c67142af8bf2237214ccf171e2a170c7914237846e3c4c2928f5c846f148c2908f20839717d46b441c9805a10aa053c043000a41dc9874005814e36ec0e5800526ee0724251872723f5072e0029377039234ac1da83a30e4e47ec2528294839307246df800526ee07240e5861524b2160c2c8851329ce119423191fb094a128c6e1844d197253ec11b8ec91d1a35fc2f790d0846f0e246aa8ddb09e206cc31441cb800a118c3bf81c98392029c6dd41c988c20012053c005039211a40028237014e072c32293770e4e1dfa145c3cf1f9e394a11bc0a70392001430a85830b22108c11b424786fa40e2053c1cb0c8a001469586150f0a1e0c8fd80a72132091a053c00523f6072c3228d2b014e091ea828f3116a1029e00291fb039211a422981cb014e53c49bb8d2b0b161e042c886390a7e091c73f8eab1c62382475a86910dca016c5af88e716ce1ce4727837d165d091e2c580050c2a072422984690b2253c431c853f23f6072c32280a71a562d2c145824723fe49643bd428b8b1600140e4845308d2164429f91fb039619140538d2b09e2548414542479ad6357c6bc82471b010a2e7468ec91c7a3b5c123c6910dca0d420e5c1c9000a11ac6e141c9800a18540e4824724b2072c14c94ff000a53c430c8e831ad618c431b801d1c523a241458e028533072c0028615048e49649bb8319039212e4a7886191a56099c3c2878305323a346b585f1003a38a4372831b1cf6380c47688ef213221241b28e8905a64784039829b1a7a364c1a792be8533001430a946f1b560014a78863b2a0a4ddc0e5861528de162c2c187850b2a0edc38482470632072405384b90c32013418b807706ca23bc89f424783920014a7886150f0a16541db858b0756160c1d88247199a3314a3787090c7632fc1af8ce506765442123c1c9000a53c412386431b71091e0e480051a56099ca78824729fe3a0c7148e030c620134a628e88848f0724053800529e21864123902d053234247148e491c06006c37286e3009a239c1528e910c723a2214cc645000a53c430c8d2b04ce185402187850b2a0edc2c585830e1218eca828299055e388472a828b1bf50abe1578df91c2653ac8d888ef054e0d9469a807b1ff6068c0d881b71b16356c70485331de90abe02688e71c7e21147684247800a34ac13394f11d0a38dc7288e0f0c76234c02688451d8d072621e84b9000a53c40e4863708fa072c027800529e207243c287830c2a426431b80a70c320afc1238ec7205a346c157801b1a59091e15f9505097200141238e6516a247fc28294fb1c2a1bca15fc0a71d723af481691cb1a25091e02780a7239642ac2f88912839712e40538cd9205a04020e4c00529e218540e481cb1982334436a8cd70c6233720e5c1c90d86029c0e586e50daa091c7638e13205a111400d8cc2848f0014a7886190f0218c475c8e0d205a344c00d90db0dc5072e02781c90d86029c00294f10f0238dc6fc902d19fe006c0e58e352a0a01dc3ef86bf29721af20e5c6311c761b4472041c9814e0014a7881cb048e072471b8e35205a18c467f91cb1c75072600294f10396091c21e80a7097218646958781057e18c431c8eb91c1a40b414c86e305361af434881c8857f107400286150f0a1e0c48c95171d79091e1da83ab198232fc66b8631057e3374152865517e1072e12381cb198232fc48c8cdc8397029c027841d23ea01dc00d8445205a072c71b444599fe246468d441d814e383c709902d239633ea123c645014e0014a788639048e013c20e8e0f205a0a648fb441d800a013ca788639014e0c5c8fa94ba862f19140028615003a0a648168f711af2239c92c8e508533001430a801b29f649642224247800a53c431c9377197e339402d88e7198a0c64670918b11e1029e25c800529e2185433780a7062e107466b86d90532091c666429999820ed41d5946f0c7632fc3798cdd057e2c4a123c0051a5619bc1da83a3052a53c40538317083a) (ReplayFast.packedGroup 6 0x41e62da90788cc7198c28f884ea1730f0c40e8fa91f5a21b446693e708261b7c2e550af878221b44378fa910223e5c0d48fbe85631324a60405780ae0ac2811c37d2045427e66d92709c0f166c703452d8a9614b2142c005050933561de8cd49b9f00146e7484b87a2212a849c1e523e1423602694bea1030db48575079830e438a83ac00523ad41ce00291c4a0e300148a54d518f66354282bc04d21c91d6e2db875a9cdb10147364015801e00526aac3f51aa9234e1be88d2838b07148f1504d800a468a1dac3a3076937963458de4862f1ee418b42b385920aca137c27b04dd409e1e7932a9cf3493473c4cf98b3633e26cec3fd1b3940961e39384a0470ff499f430f828a0c3a80dc3d9209940561d29452a0031ec4a224ff3877a4c027f5c3bd26053f3e1be91a49a1b1ec46864fc7804a48927e2d4f1240520ce2b58832861300141844fbb87124fba7d1c3811f451c36174870c9f6b0fec96843639bd60d8a724d0f31c92461a478d1851a5623c2163c34f058d330666085c89e9b031c8ae4de186d2378279dd07310dd3cc620283b89e5f500c4374d4587b6351278aced9054e4aea6d1c0251b460872789c1730a964a52776c36b05b20c12774c37d06493b9e1f387b728cd3b7e1c193929db7152c1894ed7824a201a76ac7af19f93b4640888cf1c893b361f28ecb8f765272764c32b0ee20c8a763c76b0ec60ca273fc8111aa539ee73f8eed1cf63b9c13b8ee89d8b3a341c993bc9d870b649de4ebf84ea351a75ec5a920c91036164840c9d730f0495192909d6f3b649aa92ba9d6b16a4208947d10da21d404d8fa9115a08242e580d31d6712e407d4eaf8412034c07d4eab92523aa62d3879c9d4f1dac43e4ea3a5c212ca750c5510b913a761e694dc9d371ebca464e9982ca3c8a40bc817247d381e2618e068d8f1e7436385ca89f3135427c4e95a8064e02748c3e70f623a3694b8fbb1ae53a260af93649b9b1f546e64e85878e4eda2a0c53f0a821cb40af92849d0716d49e844c18982174273fce7b1e7609d47a64e7b84f609e47964e7785b24f32738c36b27e903261fe82590586078c1ed83b905ce0ba46c980b7816e032400b4e6d8d661eaa31ac635228539a64e784bb1381399e1618ded0579398e74082c28b9f0b841ae8783000a0ed42e78324900f201c6804df39be6081a72ec3e30592503272bc3e707c6315c66c8bd29cab059c2a783129ca3100c073820e9c9f1a0c72046b78e961adca4d491d85922472724c0df1f611d6e271818b0a85005600a801328811d5e3ad87570bd539162a78cba9c830f0c94384129c7f1edc6b94e298f6e38a26c9c2591b2538f612c900f1b270af47e88d93051d193632686a891770f0445d85289aeb20447d6932a8a27144c6ba850e9c773ea47cb4e378b6a1e8a71ac3e7077a1ec49db4e31a65a081a716c8111f5a34047e3878c9c530f9c47944f9825e13e2712c16724f938861a78e0a850b0a1414483b89c3f52d459e42ff80420bfa70dc09100723ec270bc2151c270e6c0fe4805900a383e3de8b638f722cf2402cb630f762cea2f3c5e506fa0b842f385df1b391d0e1948d2b26bd16c63a785b08e57199c34e41c98c02370c3a181c88837199c20d44ffa0ea13fc39547fb82120ccc16f880502e9198e331808d0dbe124425e8839113d095e0ee8fa910ca2184104808d0cc612443fd82569c1b197c3ba4cab9a0232ac6a0452d89aa16942964e0982f2060c5ab4e038b5240542e34dff8f7e0c4a11dc621009a17d400f8dff0476380c03c836d21a64862701c5f521e137fe31085f522b137ee2da874d0f4537e61be90369b9f00fc8a5420b80d6082c1ac90189b971b948fc47d78b4e1f5a6e3c4d52539370e00f804b00f114c608681c3006614c26dfc9250fb6354a6dec36b26fd23960db88e49b770dbc9ac4db99b5a2a526dac637240d353e6a78743297d36be02694bc9b574f6c4374da98db617e401682772635368664e8bef0d46326a66ac37119a90d761fe825905c23f0c82f81e9008e4dbc00b835d2741366e1e780a51fe52d760218d2b2356448a5abc0b52871245605e891482a7448400b80b102a52d566cd8b5d16ae153c5aa4b5d8aa215345ae4d9b92e625dc6cbc54b12e926eea2389ba9b27183c6f6437786ee00da639c7eb0006421a636c00f21a926ee6368c730a9a26ea6c7c37b2365362e1b493e89b0b0b7c4304d8381ce4bba6c0c72d118535fe1f385a719ad35f667690570a5135e68cc88ce9aef039c201900e9ae70ef46b947e79f5224a47cb87e729c135ce1b884109adf0df488d480b8806202a6b5c7dd07fa4c841b493989acf0f0c77f4d63a5be3bfc153904e9abf16dc2f64d5b8cbe1bca294c3c10a511ea620087a89a9b1ecc6a64d2787ea349a6aac379206d35462d38d649a9b0fc4a6b4d4581860a3a69ec4cf1c5d34ee0b286089a6b3eb4697c7af20b934b61e5928a9a4f0de48e44d2387e62bea68fc65f0ef933961fd87a48faf1f5c3c743b5876a339268dc4d502524a7268bc6f90ee61082689ce9301f9342607381929a071edca2b4cff87da414267dc8251aa5066613b81988bdb039c2f64cf3a8024aea677c09b01f933a61f294a099c71ecc6714ce5800a0a42671c3f3209d33861cf90a299bb0f2c13c81f299b3039c8c34cd78786416266ad4771f56))) (q (ReplayFast.packedGroup 6 0x3b8c2bd86150086374c03080a7205a244c7ae8f710c7a3dd42c288ff111e453a20ec615008601747b78dd3083a3b8c3168061014e244c7ae863d00aa3dd48a78af311163bbc47c902d0b0a3dc2316c41d1dc601747b7857b9e8a3f6c41a888f08a6538c7ae441d80ba3dbc78380f3036206947aa8f21083a3d147ed883506ca52ea20ec34f229201ac122824b1eba0a6c30c8c7281e703cc7ae844d1b963d8a079d22b0fbe41eca71405d8a86017477b80551e0e10f46e9846b08ce3b8c7b5801d198606cc7a280750fc21f7c814907b088611042ea823700d6410483a8f55236e3cfa02ecf07083a019402e806900ce3c847718f5d1e8a007467380f2883b03cc2288f5d083a3cfc2358ee31ba641d47a28f0703660074885441d883a118c7b1441d883a3c1a2acc8fd1ee9107625c8f4f0052181c2338f6b08d6114477181011eba06cc0278e65083a3dd47b886670dce12ac34a411182223d52274c0251e9d0bfe8508f5c81e7119c7b5402585fe3b8c0128f5d01e6114c7ad40f385fe3b8c2748ef70ab203cc7b1455989d23bdc17f8ee3057e077a274c2ff1dc600947ae84e91ec63ccc22f8f6e89d30bfc77184e901ea3bba274c60105fe3b8c0128f5d04ea022c6d1849708b23d8a17fc4e91ede15647ad8601009a00947ae84571ec61d2417f90431eea123424a826712223dc2274c5591eb6180400f804d004a3d743108da909d2237c18d8f7105363dd46ca8f628ab3007c0128f5d0ab23dbc2fa844d06363d8a2acc0250a8711447ae44e9809a156435f854282231dcc7b5405b90560d948f2402580b63b8c088802480b7007c274862d00b624647ba8daf0c621f843ef90290d7e0a8c11c8f710536445a274c05b1ede17d42bd8ee3003e0c6c7e384e91ec515ee7b781111ec615ec8fe9189104500960128f628af73dbc274ceef00b613a477185430d7e46ec0788ef68a87007c3ef807689d317d48c182698d7e03bc7ed8ef6822318b44878ef702223dbc08181de8223243c77b811103bf03bc7774111857e11ac7ad41038dca337a012c62d01ea03cc7778ef704ea00940ef88d910623d6c814846b208a3dba047c01f1dee024404d8dd100ce005c8098e1b0206044470a8f211eb6012c3008077208639943f082691eba3ffc3e2910d1a7e120c047863508b6150c7b585a309d215ea3a4cdaf212a415a331c6cf0c3639948ef864b1eba012c4778f2106ca386c03d8f070b9f06cc8a885331ed50ad66a782b51dde386c78345b3836606b47838e1b1e4116c63a482e906c116b6108820f0afa384a263c5071c29003e007800b0339126e082833d034e05d212bc3cd0f760b3ca0f878e8193079c947804681670ff412c82bd047a4264064900f0b9e38f435080b3008e0ee41e982570b66064c263849b25de16b433185b112da25a426889768cc727fc50483e72922413a2d8c5b116322c8c59083e70a9e413a2d8ce351aa62cec7688b388b5b2c9c5068b6516c225ec2b7ced11aa513461f385a72785131e66c8256888b16945a6425787fa096415e823d1c7a4264059804707720f4c59a8a7b07fa096415e823d1c7a4264059804707720eec064900f0b9e111412b88dd140643f426385b1169d131e1f285a91f2e37cc40e90b927162c9212bc44507ca07741fe8259057a08f471e90990166011c1dc83bb0192403c2e786a104ae27ec50685af22524aec88d815f125a24c4436891b06c2208498b8d730e5a1d5476c8937140e1344504856f141603f46d684c7140113466818e290cc61e3a12bc44507fa096415e900f047a38f4350825707ca0cbc89492bb223624c49da880f10da20846a08d010a523b6404581050046069c1b9805122e5095e1f283fd04b20af411e8e3d213202cc02383b90776403c2e7823f164e3a144bd8cc716c2095c07b85e91fc2020c73389130525095e9dc8b5b07ca3a144bd856b008e099c14d86ad0ade4dcc5b28257023214547e282930d121b9c48f42578b5a0f9481591031f7e203c408881910de233c49384110b9632ec72982f30a3e095a222c3fd04b20af411e8e3d213202cc02383b907a61eec3d88e1f11ba2d4a146c59b22324f22143d377096102ce1fe900f01661ab412c88dd057a08f471e9099251e079c1dc828d07a6026c0648287093613442d986f916a61ec453b89ff1a82196440787531f523a241b0428787fa096415e823d21320324501825907fa403c35082bd047a426404d8e3d251e079c1dc83d3016623741438d412806203c496844516a64fa42d38a7b0b662d3a222c44516a51e5e1f28d72888b0ff49f487970f3a1cb41f38361031229da059c3fd04b20af411e8e3d21324a3c0f383b907a60a1c1dd80bf0166031c04d80c9201e173c35090d3197a43542d99339095220141b082170e5a168c2228a01141653745044445a8061114496879716ce19e45a450d59502277c53c87bb0cf2111265ed0d307ca08f465e90d50cf22d0286aca0b164a387c9dc8e8516b225e409b84df02f245a265ed0d3197a282c2228e1f900a16c470f4cbd87ca0ff43dd8445140227ec6d6891b124e4fa43ee8a0d1ae624dc0bc8cbca1a72cf459989ff0cf21114a5b85b1100942661fe8259057a403c3c087830f0a0ed484c868f1fc138f61fe839d05ce0ba49478e3c8b9f0f5c2e750d187824162865c6af0a11) (q (ReplayFast.packedGroup 6 0x14e0008f5b0036474c79f802d20823c840298ee308e63dac22f8f5d00b211044448fff0a8e01563b78f7880a7006c8e98f3f1ec601260008f5b005a410479087731efa1dbc7b585c31ef206b47f6404381a6223200dc01b1eaa010c7ae845b08ae3dac77181b71ec6476c3f28ff51efa170c2ab404380363b8c02780011eb6008445b807680370184019903f0536010c086845f002e03847ae80891dee015400d404380c240fc14d8637240e0ff46e9904d1e7e00cc0008f5b1e420d841738017011211c422f8f631eba016400d8ef701223d3c15f8eee8037449c220400180363b8c000846b1edd000600d8ee308ca3d8c0248f5d00023cfc021888f11de072c7a7404380023cfc00d8ee308ca3d8c0248f5d0c3e538c77b80ef1e9e040c7774041a18a3d72000c001008247fc7bc404180923d7430f801b1dc611a47b580411e42326444788ef08ca3d8c02191948083185400d8ee300923d7430f80010082374c6ea810d00be070c818808900a63d14116822f2402429c18683b906b2082c7058ef705361faa029c01b1dc6000408681c300a63de42f8805f009220bc7ae40538a1a20b2024c01b08a63b8a00dc0491ede150c00080491ede014c79f91d31eaa374c02080571e4241cc7a2804d021a119c7b581b7023237446ea805d1dee019470d8fb11dde022404b801b00f61f1c47292330fc21f7c28d851d0fde1afc87f832f066e0cc40d0810b041a14048fd848d015202ac1e58251073101760298f3f00923dbc6e980010082015c79090731e8a119c7b591d31eaa06dc7a791bb244620d202bc00100923dbc2338f6b00a63cfc8e98f55036e01c40af81d500ae151411b897480af01242288f6e80a701247b7854300923dbc2338f6b009e10f400f80531e4208dc0d688b700f1014e02b8f45000201247b784671ed6013c029848d003e0104086904100d63d5400b884701121f843ef87e30fde40a43fa889908c63d8c02e8ef7210e036c25e85d51e9e0b2c10e405d9c363d3c8ea8eee80af007c6614053803e01247b784511eba014c6618f4480a700040248f6f08ce3dac2288f5d094e3de40298f5520823c8411b81ad009e22dc6e140538bfe007c42382fd2415012600080531e8a015c7ae861f014e129c7bc805d08c23dac0248f3f0b2644f40db81ad11d23d54790907b00d60d3c413903280bb029c0298f4500ae1914038800108fa017428391fb1e7d029e0298f4500ae3d74000842f00ba3cfc053925900ce01ac7aa8ef71e42538c8418ffa80bb014c7a280571eba187c02e40538002188402980f30fc21f7c814907b047610b41268461089a12942518f6b1eba3bbc7b88c99216e3c840e28f3e849b08ec21780530002093492c8f3e849b3d8c079836511de18840218350847703cc1b288ef0002129c7bc85f1243103ce0248daf1e7d012602980490001014e7a78f550002014c77780f31e8a188411d908d1e7e0d948ff841c81e7006c02b8f5d009e487c79f80a700ce01ac77b8f21035603ca029c00100a60c5402bc06f0499014e7aa8f4504763cfc8ff902d1ef23dc42f886db00ae014c7908e1b1ded0c567ae8f55062a029c0358f21035610fc2278f6a862b3d7430f805d1e7d029e7a7824d1eba013c30f80011ba6375430a92591eaa0e847ba80a71dde006c46380771ee20d946f688ef22f63de42538ccf0e0e1c1425082850d221e8415c86bc814f3d7430f80710c8a029c79081ab089e3dac23e84a5062a139c8fd444f8c3e00042638f711ae201ea053c0010082043400b843f1ed6141c0e380a723f510fe7ae861f00e219140008549036e11f403d84a506ca129c20ec8ef22f63de21d0c3a11ed606dc823922311dd0e8602780010a0e11847b190ab239617bc7778e151ee109367a7844d1ec60e842278f6b0c86372c0008041036e06b47aa8f21021a34dc1a78017217e093474092f6874311347b1844f1ed6190c000841d1eaa3d3c6e581ad1e4234dc1a783a1217e3cac10a441d889a3d8c2278f6b036e372c7a742a389d23cfa053c69f20dd017600f908680b713a47a240498c2a4962000c0011e9d010e3708f7c804b538c77b400180ba3dbc00080491eba187c012851b08ca3d8c372843f111e45fa012c00108d200040128f3f008647ec7b5808709822d52021c05d1ede00042328f630dca01247ae8f6b0c3e009479f86150086016c211822d1ef2099c2f8864711d241ec64c8f210dca46c414d8e2100e742847a2405ba07208ba024c45300033b8c0008f45009a01747b78f07003a01247b186e523ed012602e8f6f1e0e00047a284611ed612dc1b28f7d11de2312000c0011dee156402e8f6f0d9e47d4783801d1cca01cc03d8f5d0b9e3c82012c0011dee01747b78f07005200942fa8f4500923b8c02d8f710c1a029c475902923fa4114777826709561cac3318f7483bf03c477740a7804a3d147b788fd014d016e0128f451ede00a436d82a3205223ac1a8861b0ab101267b78049205223ac2fa84651ec635a42298f5c809347f40ef400180ba3dbc0008f3f0bea0124771845308ca3d747b194e321ce35a2024c0011e7e01747b78f07005201248f2921f00b61f841b28eef1ee240a4477860d09564114133872b014f3dd430d86cf06a1016e0008f3f1e0e00a402d82a2800301747b78f07083a0004011801d1dde) (ReplayFast.packedGroup 6 0x8608280510f81006e028808b0f9100067a780271e8a009477180011eb6008401588ef06ca479477b8067003600d423c847f0c8600b201ac0251dc600047ad8021005623bc1b291e51dee23ac7ff8035055e077a01dc629042500d62678f71004e3d140128ee300023d6c010802b11de0d948f28ef700363dbc4758fff11d241ec01a8f750c3635847ae84551ed644047bc860b005623ac7ff80011eb6006c7b785f303c23c1c0128ee3004223bc1b291e51dee40a403d91db0b663d54777925924623cfa01ac63d05764422015c01b1ede00ac7b580350dca3d8c22a8f5d0c3e00047ad80251dc6008484340358036193c7b7402d80ee012c22585331e4100ae00d8f6f00023d6c8a08f7500563dc436d864e8057006c00080250a9211fc23d80271e8a18f4037844b0dd2365419c82b90589009e0008f5b00363dbc2f99219004a3b8c0008f5b0042006c7b785f306363d8c0138f5d08aa3dac02688e911de1afc1b28fdb23da423477b85b31ddd009e0128ee300363dbc36b801b00763dba012c01b1ede00047ad80251e8a485c0168f6300363dbc0128f450c423d3c0008f5b11d200ac13480271ddd00b67a780251e8a006c7b7862100023d6c3728da51e660122012cf4f00363dbc0008f5b1ba6018401286190c3e3d7422c845d1ec63dac3728035005a3dc424a81991e7e244c3098f790bae53ba016c01b1ede3d3c012861f1eba11647b186e508ba3dac30d8f7500023d6c333864f11d63ffc814892b1dde40b479f802d1a7e01f42a3848d04ce3de4305869c804b3d3c0008f5b00363dbc2f9802500861b947b1845900560102021c02500023d6c00d8f6f0be6192c474907b00563d8c6d28eef00aa11747ae94e3008501560008f5b00363dbc01285f30c9600ac7b18da51dde46f424a8f7111d63ffc21584e7205212346e98f6b08ea0b440f08f791e0e015c79f807d043e099c176858d010e01f4133860b00623ce40878ffd1bd60ff4848869c805700047ad801b1ede17cc4758fff0856139c474907b08de11647b58f5d05a2078464c8f791e0e3c840e18531021a20b479f402580023d6c013802d1dde3cfc8168f71004a125402a402580023d6c00d8f6f0be63d3c0138eef005a3cfc8168f710db6192c474907b11d63ffc0158f0723fe3de421384ed1b323dac330845d1eea3d7447e802480ab03d47b1403580023d6c0188033006a3bbc7838f3f09de3afa029c2e725810126777804381de3bda01dc001242e3d6a00dc01b1e8a0a8c01d8ee300a600ec771845f1eba006c7a280011eb6010c8e9842300923c1a021c03b1dc611c402140499ef2463469c40439eaa3d8c2a48f4f1efa10842e888a2807700ec7aa801b1e8a01340008f5b0042010c0248f0703660152024c04300763d5400d8f4523a63cfc3b780011eb63de488088850fd236ba021c1110077006c7a280011eb6008401d883506ca223c41b8f6b08b60bfa01dc01b1e8a01340008f5b00421bac01d8f3f00363d1402680011eb600840248f5d08b63dac22b91011ec63de402b85d50bf208e40218f7080af00047ad842903c2125424b8f071ee208c4777404980363d1402680011eb60084842801b00e5010e14d801b1e8a334c91a8f4e8077016c00dc04900863b8c0008f5b00363c1c0158f4f00763bdc02b88850fd248aa02bcf4f0076010c771801b1e0e00047ad80591ee2015c7aa86991e7e40b407b405980863b8c00d8f0700023d6c2fc92131ed61db469c8f78807700ec02480431dc600047ad801b1e0e00ac31b8e3908ae0cbc7ae804f00ea1f843f28fff10be01240218ee300ae3d5489b8f7c8077010c77180011eb6006c7838dd300b23d5434c8f3f00f2019c838803b020101e602180fe80bb15c40eb405980863b8c8208f21009600047ad804900363c1c015805580ea1f847ff8d3900a901260218ee300363c1c0d881a51eaa410479040438086012423880fc8093010c7778dd3209a3cfc47e8f4f1eea01242388f62809309d40008f5b0daa232c02c404381de3bdc021804900b3117c7ae40499e4201440008f5b1ba6413479f86010c6e481c197801b1e0e10f4024805388e63daa024c23711ed010e6e9904d1e7e006c78390411eaa00047ad84730fa63daa00dc6370002374c6ea801b0a36014c0218ee308e60184903803308be3dac81f83fd046e04340e18d3306aa005c77a821504be161c2be8589077202640fa8153063e41ba021c0531ec600047ad802100863c8402580491e7e474c8ff8f551ef206ac2fe80750fc23ffc2148495092e3dc48168eee8093010c79080531ec6006c02c80491ea901660008f5b0c02012c0108dd103560cec0e48d4f0fc21f7c3f184d51dde3ffc814907b11324bfc214821d1ee21234247826712223df47ba86d100b2447c25f85c10b8622cc295405980023d6c0108601043a099c214848d25fe3dc44888f7500723bdc0488f4f011e0342021c01b0a3618dc035804308963d72021cdd300d6373c79f90411eaa00047ad80531ec6013c15a80431ded014e00d863700023d6c2388ee3004211b422b8f6b1eba08dc027904100d63d5412581b7065e01e43f2885f06ea3df42058f4e8037006c029805908e23b8a02cc0011eb64104790805711023fd43b9876f1ed63de40d684ed0aa9015e0008f5b0ee61dbc7b591011ef1)))) (q (q (ReplayFast.packedGroup 6 0x17dc9b191348743188c9f38cc510f619cc38883a0900b312c0ac8c968fdf0f0c77347eb874e493485345638ac644b23f2c71915ad1f8e1b5871903491f8626d859b10651f7e3598e6082f705ec00b47d38f5e1f3e3dc8af08f93112423b47c79f6a27423e0c9290f4335444e7415986da3b0a009c013001605623c1c6510d5e33923b6c9db0eaf1544651474993b215446504747847a3f4a395c1130579042e1e0810a8e0f1944a4d470582ca30fa13ec83d077a0f8c128827d27b51bae1e083bd14691ba60ba832d865a0022252c4df09491b9e12f934f28811b961be91b28dc301ac2ea46d78b4e1472368c3c327164c8230cc5f70c31093646788d72716093201dc177026600ea367c3c703e51b1e33791188d5313c47df43a187421aa22f7c3e70bdd1afe21884b08beb0f8c2fa469d87b64eaa342c4b90965186630c86848d331f3c44a46638b963fdc82e464b8ad206c2323c8111f4919162d48ae08c8719e433d8ba28c6f0f9c1f08c548c6b17dc316c71b120e224a314c783207918861f383e515dd187e37d91308b1b0f942c6461991ea219a30ac25b2671184e1b78c468c170f941f18aa4869b0fdc1e98259069a3f52300d065188d120624084b2819b100c0f2869107ae09646c691ab1c560ed40668d8920be398a2fecfad0e1e1e220d6c42d0ace06b22fcc3e31d9517d61f08bd08be70dc459045ef87c62fea2ebd04907b20b841be928d269e005476e8e810171175682f8fc30339173e1f18e848b831a8467f45b3897206c22d7c3c929b916b62b381b08b5715442e6459386de38622c8c6b30a12311a2c6c3e1158508e611c878c8b0b3f7446744cb86f2132a2bdc69120c5156617090f68aaf0e7487b4245a57e0914035916e8a8f24a48dc45438e1e47320e5c689039514ce40e881f0faa216c9f04531a6121be2295d1e720c914761f382cd1f3e3592089c1130a0d14463eb807d209d02a616680a90385143616683e320b5141e035819c8a0315240d841b3879e06cc77384ff8d92340a277c05101aa138e4088fad09c508de387823689d34eb49ed44e3879e34040f98dad020a008c8e0434187e607747d4892906822182265c3d105c2341c23e44c78e1e1dea260c25907fa3f0c7d38e2b076a08fc34444bf901e246c66e8e52896f1c4c38b88da894b04ec9a844a381524c5a24bccbf1a4112561f9947d19e2513a23fc39b223511f640e892d1a164d94396815f1a4d11e62cd8b570872451a22dc63f08b50dd63ab8374844f089c84b4473901e233448d8d4123b2172a238cf9702be3a0a0fac56903e911be3aa8d2688cb1c9c99e44618e1e39aa22fc65b0df11176393888688b7112c8258069095111663bb86590e1a17aa22bd3730eee19649cf85ea88ab0e24393930a889f1d443a3444d899203f2220c75f1cd910fe1ed80c303fd10f62db92fb042d10ae79d8d728853197c3be93e320c5108e21681ac883b10b426294b1095d095e33d8256882f1ef41e188ed1989103e2038e4886730e2419442bf83f64b3c1ce839b017a02c419c40cb913603142cf80cb02660afa1d1c36b0349077e0a090ad256e24540c2807f039d01e603c92ed027e04cc19840938b6e184426d859d03c6077c7d784170a2207e4391839b074610d427f821301264bea0efc5b709b604ec0a683ab1af64bec00b844903bd0eae2db84db0b3a078c10882151c2e4bec1d5914488170f6c932407983024bac9768079074a0e6c0718417282a24521d0c8fb0e810dd697d855b27d50d6682e82c927e10d56271818b027245aa1a8c6af1bf50cee228850e830705e40c189148673372419890c3041d0cde19885ac857f07f41cd8331041e385c0be82bf21850cc60719160863f4bbc18691608637100c740820e862b0c341ff859d041e08540c48589122a0684162430d81c64ba217fc2a3230d0b463de85c8858b404c89242bf8b120682151c0e3054501de1fc807722e10aee3db841085730df48e442b5890e17aa157c1a91a010a8e06f901311350a46808801708721442134c5251a1509363ee852884932044749423b85c247aa0d8c42d03621c3c6d894b10cde132c83542398e1e1e3c11bc66f1b6108c63ee8ce8845f19e4720421f8f6214942d5420d8cde3fba105c087039d07d604381d283c319e472941df8b6e49a20ecc3e704a20efc6e641cb84b20e74173829103b23f420e4cfa912523c520e2c2cd0f7e33320e1c7bb0b2106de6a992271ced06ce1e7900a8363166c81591670232249490e9146835b197c261847e8357154494b929d124a15cc4568ea0834b0f0c6f191cc834324548cb8098833304cc48a4153877e103a088c17f25de073406f80e32021043e1ca827304da042e76081f2820734142a8882481eb0efc77340f385c250ca077c3db03f902ae16c92a0815321d4456886d12520f9c3da85a70d8e010a053c0e70581024639c8e28811f352410f4089860220a410f407d8cde436203cc1f703f20e6c03bc57d042501d63a68df080e71314080406787b21c0a030d0651f563e4a02dc86f00b33eb418b405787c23b2a02ac3cd20ba1a0c929404d8f7a3322020c9291f5216bc02082068097496c94b40498a964162021c7bd1c8101069448d0a806b4dcc2ce90131f5d00b67fe946880571bdc33386f8804f088472f4025802e097c85391ad0491) (q (ReplayFast.packedGroup 6 0xf8c2d580f11996169c68185cb0d4a1a9c46688d70fba34dc6e981c90fdd374e2d385cb11ae1f746b98ab10b4e172c46b87dd119e3eb4a30851b1ba6053c53c8a7d27ce473443d87110cfe44c26e9c5a70b96235c3ee88cf151e27b46e8c3d71a7214a2665c19516a5263e1e08f99034e4c8228cc0f1032a4b6c2d5851b0b9623344678fa91f5a332c1f8905111921a94353898f20ca14646e7cc5918120f243c7878d0cfe1c4c8984519999603c40ca92db0b9623347d4898f26ca057c2d5906518620df428c8deb0ac244aa665c19518d1263e0788aca80a7014c48a45ab81e226d428d8dcf12b506560ca85ab0b5237442e588cd1f52263c66590691611263e1f285a90b9623347d4820702be235c3ee88cf1f5a26541e1878d287e36b4387836913361d34741835120d238dc3bb898f0d56196427085ea9ba306542d585a90b9623347d48dd1199641a459542d785ae0d826e8c51b1b9f0f942d485cb119a3ea410388d70fba233c7d6941b01ae077402683c30f1a50fc14f88690dfa0bcc3fd45ab81e22b540788aa1032a03c46e1895b20d237ec1a886ab11d2372c2d54dcd8aa22b7a6e5c8d70fba21ec53a499987c626626dec3e31b79370e6e18ae307c636ba6e1c2cd15c536f61668daf8cf2010a2d5c5ab15bd36a60af88d29af716a42e588cd1f5236544678fad1af641946d2d05d170936564d99065185d06568348d948297078c200875f0b6a470c3c082e1233a052c09c94c7214e18f40ca83669b4727a46a98aac9b2b03c46c789b50b9623347d48c3120ca2b2a6c7c5a9159535ee4d98663130135c65ce8a510b2e31826a7c6831ee533c6164898a902f094440b49919a86354c5bb48c7a8fe28ea078ccf10f7a2d0467888c7132232c40788b6d17e6169c33140f187c603c46a74bbd877e473a4ccc2c90d06010a4c8ccf1118e503c1aa92f51962523c6a7898f132221d445685cb0b9a169ca2449919ae621ec5de498f9332263c3f189909a9f4bd41aa889d100a169c2e588d70fba35cc43d8c00918f32c44638d4f1ae2298450c82c90fdd35c672e8afc918f32c46b8899711be2fcc51485a70206231c2e54d7192e2280c1f18103118e172c6b4c5a716a5231e74283c1119e235c7d687dd27ce104443d866f06d251cc60e88c7180135861eb86469a9f2db42cb8a289a933b2c52f4d3f87c61044209836f059a312411d8c209a730da43234d3787c60b249974d33a166049c64b4cff87824dfa678c9b519e231646588c690b4e1ebc3318b95281e0d542bc40f181e23d92678c9b517b229246588c690b4e0fc43d790511192172c08186a50d4e233c4088fad1aa6459c72985f70df618b2422c4cf108922762db889d0756038c06f8d19058a0e6c05e8e9e913b0d5497a889d13520dac4cf489d86b226a44cf89cb130a1c6416c83db018622747f2491d877e2472078c5b709b60eac6bd80e301e20b121acc3c306b10eae2ce85b7075602f470b4ce798c630c40ac8c088af3318c604855100950d562db835519ce02f4058833125f60842094c71906da0b64094857899cf16dc1aa8cdf066e4bec198882c902f0f2c0ed82d9102d0d16155834499bf0f640a581f699a71a8c633482d842a0e9c4168e1680fb01f48a94ccf89c21c942f546078c0e145a664c3c92199331e1e18cc0839709640e546479f5a191a3f8c3cf29b9191e936864686ef1a8c3f842e98d46338a0e5c23d03960ddc1dc41cb85d208fc0e5430986120a3a313c7810c4d330e2be90ec997f0eb408b90a6997b272456e94a5188532666838a0c98e70a54379825d29e51bfe35086fe96cb017c031926896772cec6454053831a014a59dcc1b0356272259cc94b0aa22992591c57f0afa53e258cc7b90f5e2d9a583c3c9146d057640e8fa910223eb4466815c95e71ebc5414aa78dee00ac3604a09961e4a5c58349fb8f5e25ea237c15f08dd25de14a860f051d24ae11e81950a3102de00b80b701311a4e5548a99154e1a4c54f4919a0ca2f32489c7af18c124463d78c6891d34dcc474490f8f7a1ebc3dc8c7c920f203496448fd879e23f247fca4f18de34144de48fd925a533449848fb9d423fe468248f98786222a47bc2e10eaa0ff41be882923920c9c9b3906e91eb0b841be8d0691db1c9432c877e8cb7088c32d8e2690631ca441848eb89b614fc03690e091d315743a68e0c91cb0f9c1f08ac691bf0f9c1f18bf291b70f8462546d7992e2fb436b8c9491b30f841f18bcc91970dbc6244505a67a14149a948c789b6157498244418b6a1102419c55d0ea220ca462c8cf11ae1f7436848b7955a2b340d5895688f710d423d41e783ce4cc2459c78104b23cc2451c295052600fc85348998b525062245c38d0ef5025e33480970915223e2d48ad4911b23f41b3488b87ce233446b93630fba0aea11dc37d047522261f385a707864d946f9881d06d23eb49c68cc4910b0f6c0f183b921be0964360488187ce0f0ca4f84b90a21217e2bf91ae8d27169c2d7436785c20d9a345c6930d1617aa423c3e71c7d20f62449012906f0014914465d87ce0fc4a494225844a0a4a32bc6570cba17aa41ac36f06e23012402c805184506ae09481aa9067136c9b9844f106310dca55482f8d46320a416c581013120a60c38d8e904f0ef46de417b830a05ea412c9291a1633149f3943f0df6) (ReplayFast.packedGroup 6 0x529455441a79f7e069c1898a7891cb069c6bc40b7a14e02da3dac7b728c10aee1f382ba8a3b1ed428e441d8b36107246fc7bd260d20de1b88ec48f771eec4ca465b8d1e196a18ec31d106d1e0e2f287828a9b153468d489d8f6e35f20f8c90f03e122461f288e48bcf0ff42f343099faa09641fb804707a60c22159c3bf056522161e08e9491030f3c6ba48058bee36623f3c7bd293d1f5e1f28df28e83169c3f346d7879e533a2d5c3b51be9154e1f28dfe8a871ebc3eb45198f7a35fa1aec3d706b911c61e08d62868f0f8c1f08bca86773edc499409f9f3206d4294409387c60f9c1f28aa880fb0f8472b4041968201043de8561068e0104049809f097201f419d865f08e2150c1e185190a22154c0a785ab1b7619ac1b881af18021d54444466b87860f942d484b9055916ae1e183e50b522fcc611899906e210ac5d78df30cde030c1ed815f18e61bcc1da82950a8a0eb41d384471109154e2b0865f0a320f0c2d48a2914c234346dd93e7147e19bc3aa86f311121a840d791528a8716a41e185190aa2325c5f68d0d1b764f9c8e68c450cde1c3c3aa86f30ef61a841b491528a330f0c1f285a90b9252946608307119e312c1b48fad0eaa150c3bd44718cbe15842da874d0f461dd43be906906a21aac667838c86770f942b084bb17e20f0c2388c9f1a1a358c6dd91cd0aa2312438786d70eaa136c444877502be44ac42f833a88e30f0c1f285a9097611c452f85191d06053c0af8c2106e237ca28cc3e5055632542a88e8d062636a461044718b5212ec29088fb103a11c464a407d8ac212ec25c8aa115c60f8c1e1865f0a322b942d383070aa22b7c2a089ed029e01f45584541897212ec57183070aa22b7c1e185211c6a24b44378ab10d9a0aec3968369207114663a687750efa41a43878369034a2afa288c3c30a4242bc990881d035e3e5a1a3c0410126027c25c8e69132e256c4cc85a90f7a0f0c4c285610cbe0d1c4e88d0d27ce4734337870f0de61a8495d9153125a0da4290877b128a030c1ed8c72868f1d343ba877d20d21c3c1b481a513510aae5718c49192a09262a894a48127024c020809f0f7a158425c8cb104922f8c4e08c85078602a42d38c83097a197c18388a10aa231fc26d930518760dbc43d81a522a635b443685f70d4e1a9449491150e621b32124c3e307ce2faa0acc3c11981024e04f84bb008212e42b087bd04920d5497a809311b20aac0ac8cb10cbe20142d383c3060e154460e807d86e201f42154307878614420accc491842056464a42ab8f7a22744cb42498ac212ec25c8971055632c432f88df049229841e185a70a22154452d84db260a28fc1b782ad80fa35b2124c4bb055632c446f865f0ac20f04290892d10de21ec208836904921b34440872d036a154c3bd4249849208ec62542ab94be2fc41e083e30a423a144378d3e849329847428c2284370dbc67f4041813e26d4124804118b1058e28c8dfa808303c432f85610556363c56580410b8624442d590690e9a37ec1a88c310eea1aac6678b1f181101065ec83ef03ba197c2b0851b068e31a40208c6309b6053c60483c90a820d14335891b12423ea44948855040e3b6495d8d0b02c605840d781a901aa0ab435286a710c20b743a0890b222a1f1438b821b060d19ae60483c90b3a41743c7878d172a19bc38780c305264ddc287434587de07748ee816505b20db440e881f22521f5442d83448a830fbc2e494a52436413c46786a50d4e3eb46e7404197b20fbc2a881ab1d4252941898c09119a30c40af837d225637ac02043478e9a37ec1a890690eea1aac667937319cd0aae07885610cbe31646c780f10972146c5658bd914920fbc1e782ab18d22444288855118c61484496881d2576342c10390650d4a1a9c39681a9186234041238fdf1b9d0aae3a68dfb06a241a43ba86ab1862333c0b28c09054304948814249936a09241aa92f519621584049891119cd092604f80f1136a316432f8561196216dc25c891117b2292463481db079e165c2d383f1172a14442a88c6309b64c1461882491812354c16c836d101e206443083470a8224a4493872d0892401c3ce91d90eb60a84155928f1de5092632f856109c20f5c44884470d12196c37985eb0d4219ac3ce8295049224b2448c4db196216dc934853f031606449f2928f18e51fbe3e888908e2b350c5ca40f198ce12ec62c409f813e1ef404f891101e2027c4da8acb25a20f7c8348c3102ca380c2a885ab9bf6318c3dc8c670a330d4435588e8832b350c5ce409f81e2146c0ca85190b56027c3f78a710b520f942e588cd119e235c7d48fad0fba41946b98b151a0651843118715150a2f0238ad4611a06188c2d485cb119a3ea483288cf1f5a146c0a78a9917ca4f9c8e686610e2a1bec6cc919e9533518468186230b52172c4668fa920ca233c7d6851b150b4f9c8e6861f8ce619fc30f49958cf24f9a3f7c99d12a6169c68185cb0937233446788d71f5a1f74412409f813e126c2d483e50b96233446788d71f5220443ee8207131e27e224dca9f1552278c1f385a70cc63a142e58a851532233c46b87dd1ba1027e4ce895307ca16a44ca893b28c2172ca0d88cd119e235c7d488110fba081c7cc944f0a520414028849b0046027c1964699a2ce1bec6a08e530146027c339867f0d3116ae5ec85198a32))) (q (ReplayFast.packedGroup 6 0x1f7c6fa85418fbe1502585c8cf1b962c2a639c041040a1f7c2888c73159637d44f685418b92172c2a48ae507ce197c2a04c738fbe233c46b87dd1616277c231cfad10224a446a9944f1f32026c08c80471f9e2ae46398ab30a521484387855d0a2a06d43f384631ebd2c2e40889e921f6368a288c5a916163a742e485cb1d7e22442888ec3947e3b061e185929d7f29242d484731f5241946184e9d8b52233446788d71f5220443ee90651d3a3e5c4c789fc9d3b096461c8a3b277e0e6c7ee4b0b8b5209641fe8755057217242e58e9d0a2215245308b0b11130f0c4368889035e4c8274fcf99078242bc0da93209d3b16a46348a491d2b408423942b987fa233446788d71f52408440887dd1d260f947cb8d7302be263c15c8a389d2720445288d531fba0f5c6084e8d87ca35cc744ca1119d228da736c8d70fba233c40888cd1f5226444c78f969cc727b42cb8a8e832b065452847979cca29443cb8a38840b01041fb90050409347e13086b88613096468f80c306112c7e2d48b1e9c9323344678fa9102241946a98d4316e936fe40885fc9b37233ca178e48977723347d48995a0ca31223e7c8cd119e3ea44089065132917f66a98d43150d081602083f71f6a08142fe87af0f721f3c20f8c2d14da16a40928d53101e3ea48328c5707023f545dd92b11b36329438793d68bfb08140208fb50bfa36fc4fa89f30b4e53742ca8b149b7f3ed42d48dbf1cc63ea48328e6d07024fa45368e9d144139b66248e9d1425398e466891b1a42417450f4dbf8b523ed41fb82590b2a35f453685af147135f62d493bf119a348452f45fd8bfa3ed42ca8e630b4e35f46df8ab89cc717f41e794dd15c517f61e785971f6a0fdc2d494dd0bfa2eec23993bf26760eb45c78e3f8702446a239c3cf08e517f61e785a929ba3ed49cb8c9e840b01042fe87af040a3ed453042058f5e3ed457285951f6a16a47318e65101e3ea471f85a90b2a3ed41fb8755070249441ce839f06be0d8411f815f040a034c16186ad08ae2ebc61192b1192d39966a98d431705398e2d485951f6a4f3c713ce2718950a860b283eb0541395e46688cf1f5220448328c059aa630122fec0411cae49ac4f68fb50b52398c2e48a6107ee15242fe8a19147e34bc1e6934c9cc723344678fa91f5a419482e8a131b9e288272bcfb50b2e2c8c54785970b2a3ed42d48e490b92172c2a48521103a41942fe8b889c9323344678fa9102241946a98b831b9e2dd2591c3d3279e3f74496881d1c9237d45728abf07da2c8a724c5a9272e38fe8328c4a9c7b026c1844e3989762b8a585c9ed277e2982018c0fd01fe00c40684363a51e25da020c0411f6a2c2c1b18bf296cf12ec52f47c7a00a0e9c8588d1e86c701047da83630f8e2c2c5b34e1f9a86029480e4b678f722d9a3e3c7c700823ed45858e1f105d38de9ec8a829c3f0ecc7da8ae48f8f010458587c71f6a387c133882e9c3f0fbc2d48fb51c3e20bc8588e368f230f3c8818d410232026c1938791052938de7da8e39074e347c71b4e399f6a401471bcc4b141a16a4713d065103a38864088d531845387e7da83f5279e1d541c092511f4240141ce8b8314420d840928e1d82be440a58fc551163d347e1ea80c31a8a5024a6c4b0b8f5e0d8a417c4cf1c411e666a98b788bfb1d5468f43638bfa0d8c6a780408bfb0d8c5f183630bfa20bc3c987988bfb0d8c2fe8b0a97832f046a98a269bc7270456a8e1d1bc630ea70ec3f51b9e3e84802880f1826354c5294e1993822b5463f82491875378e0b28e1b225117f602083630bfa353e7da8c848bfb0fc42d387930ac2197c69e84cf108a2a9c350866f0ea21e743ba85fd1259347e1c08d1e86c70d8c1338de30d36353a6f1c04106c6099c6f184b91f6a38825b6c9291647386c3ce43639bc612ec1b18bf106c601045918fb517e52c8e3c9804106c6378c25c8b6d1c3a158470f8aa08dff111c59143639bc612ec02086ff1f6a327c37f8de3097612e40208e69175a0d8c1fc85b70d96493410980df0316386497d436387a612ec57183630a42297ca07925105550d8e1f885a7103a47741038c4902be0d8a37fc0410dfe3ed45a946ff8082378c25c8fb50dfe38761d98e208dff0fc40208de31f6a12e437f83d5200a42c41d38e210186351414a939b02011bfe2d380411f6a378c25c8e1d0a92388470f89ed0a421bfc69e4e218cbe1b7642286dd154d387e7da84b90cbe34f44228aa70d424f9422391a7225138768278e1b8d4234f270cd28f010a040270bd0b503ed384e82e8a969c17165c4a24de39bc62c326ffc55115d5378e0208de31f6a2d446a68b529beb169c5724df3a0ba2a525b9d05d16e5246648c899686c715843aa838106c644aa6f6d05d1bd72e24a5289849bc7133c7b24dd587a2374e1c386469b9f0fd41c09251073a446a6cccab113da354c4ad4d7f83562b7a542ca8512c535f655c93bb15e135e682e8bac960f0f3c5834d758d1e387269fca45294a253258ac3cf1629346e4fa81e115e133fe4678fad140607845a84ce7a0ba2bd2665c72902a24d22639d1670f1a2c561e489e4953341744c54a8593ea33ec55c4995948a350c5c8490b9a9a31244ca83f506f2242a32ac6550ded29c654a8d4313e526566108cfb14bd242e2e688cd193e297c5718cfb22360b8461048e997aa) (q (ReplayFast.packedGroup 6 0x378e0e589c11bc60c640204de38082357c02087df0396378c52c85951836354c4078fa915ba16a48328ec5a46e310a6f1c0411abe072c3d78de29d832a348328b869d2b2ffc6a98a3c8f3327ac6a98aae8cfb1e6450b42058cfa0b3c1024e6d981e07845184e1f86da06f20e5c1cb0b6e17b40204e0b97164a44509449b87865372102c3bf281a0e5470f41cb839608144ad41cb9cda08144e887af1d82072c2d48205093626fc4ee88259a421a664678fad0f75126e0e582051cd20814760869883973b0410289d1040a072c4c2905d079a246c4da8e0b21ae26a20e5c041040a072c24d88af0cde4f94412891b27ce26d2412c5610ca9126e0e585a9093611cc4a2449b8b52146c7d4892926ca3b6495d8d0b00a21cb424d85c90a9219520e5c1cb1049382e02083f327d20da44da9411130920962d48e0b128a3a544c246998a36209224dc8cd1f524d944678fad1022188c24d8941134a05ac34c4ec38782222a412c3f30b52172c46688d70fba233c7d69051104a26d2760c20513a201041fb90051d82382c1fb85a912720f3c239933b1b9e25fa760c309272e251274fc7b9189139b696980409a2b0f9ca5048c7a0ba2e5232ac9291f524d9475b815f229913061fe909c88c7198c5c8420580824b4c10242ab8d621952102c2ab040a11063de89108557118c02082ab0882130473692d311222b942d38ea1157e0dbc68a88c71ad91a561ed80c31fa21a54746c3db04b2030c4bb4d4584b23512736c4c108820aac6e546298cc62a22220c2ab08c6010431484c1088241a47624d1b89761732220c4410af22b942d383e71d4234565478adf0d06053c2158ab08c53233c7d682ab08c6010482e8a6f0af3078c1ed825901863f3c6a2897724ae07da260c2ab1d3d0e860f1905d15160f6c12c88af1f9e351468a88b6829b053409d80e101ca005a155c463040a16a41d084c10af23484624906507d63ea44368c671ae60aac0a78c208af313042d488cd1f52419459544c1874216a4231804109820f942bc8ea11a4218a464a8bad029e1a0c2158c208c53078c7e78ce7192915e626083e5074216a42318041119a235c7d487dd1f2e08246b9815f01a614dc3aa86e515ea528459244c1874216a42318205008239b431488cf1f5a16a40f180f109823f3c2bc46298b52053c3144ce787b609640618d111a8a19ae9378fd08c53319c2d78c088983319c18b8b948743118c10280410c520f943ef85a909820e84750866b19ce3b04628466b8b520e84750866b07ca3b04622466b8b520e842e5814f07ca16a41e185931802197c1b8866a87431f7c2d488cd119e3ea47d69065074241749f388c717210e864668fa907ca235c3ee8d730b5241944678fad12521b0c14d851b2576342c68d83a11889346e0a78c0089830f943ef85a90eaa346c75085cb0982325c673c7df029e308c215866f0d0622bc5d744c18982072c673891b20ba2ea2673d3e906d2197c33541cb87fa0f6c12c85371f4e35140708005039513061f2814f00a61304436891b1ae6339a68dc3e50b52233446788d71f523eb43ee8f97041235cc0af80d30dca14dc67346298b5218a47508e8d1a36318c761866f0d0622bc5ca4ec3829e30c4604906507924c92746c7df18d1346e68d8c6300a62e5448d905c9a37130463146298b5223347d490651862233c7d688cd0fbe078c3148fcf06fa4fa44c7d05d173918a64678fad0fbe18a4608905d07922e743c788c78cde22ba314c8cd00a630242a0c1ab18c514de1fe81e307b6096406188af0c5225dc73344c183c60f6c12c88af098234546a24511a0aa14da029c3fd0b3a3ea449493bf1d6e0e7c12f823d2026014c0ff446388c608143de804125a62442231c2050082118c2888541118e3b4446788111f5a1eec53848c7a8763fe468d45418082081423185110fbe37d44f68041040a118c28888c70a82233c4088fad131e2eee82e89e0931f350c53748c79516165c4f445118b521444463898f1a4217240d78a5e931f0f942d488cd119e235c7d488110fba41947cb8d7302be263c7468ec3177633a45094ec38eaa3b8c8d948c78b52231c736cd2118cd231e2d488cd119e3ea44089065118e0ff452488cf102223347368d4305c20df488d9069173914462d485110b923a842a4879707ca06bc77783e51d853bbe3aa8a1914b6197c1238683085628ca3cbcb950b2e2922288c7df0b52233446788d71f5220443ee90650a223e5c0af898f13fa0f946b987551dc64fa48d987969dc70da41be9321077e2842639d05d142514462d488cd1f52419446788110fbe065446393e906fa39b452444638082144463984631da34b4c762cdf51d7f34845714d1b95a2363c690446380824b4c63985111d7e118c46b87dd112235cc4678fad1a363b1443d89e69d8b235c3ee88cf1ba214a41b78aaa88c73afc63985110082235c3ee88cf1f5a346c2318ddb108e0d744f24ebf98e63a7e1028aca86bb0df41ae4c738a22081402092d318e535f60f08c6698e716a412c8c731a4217246be8c6714be0f942d483c10b2631226bec3fd18ce35f40d7c3c11d3e42bc990880f035e38ea6becd7d14d931ce2d488cd119e235c7d488110fba419475f8f97131e31cc51f4ebf8b5223347d49065186231ce3aa82b88a23010410287df0a2231cc5858acb13da) (ReplayFast.packedGroup 6 0x23343b989290dba33f425c866314250ede1db882e921b0abc67e89e6905f294452682af13d10edea3d8a5d0a9e172446688cf12523eb41db853d99fa0abc4f3905d279e2782157c3f31ca903ce01682af01e614f472288cf10222cfc402c84b0766399229ecc77076614f2079c02d055e03cc4028e45119a233c494881119fa354c6a18c3110960ecc5ba4805805a0abc63283b3105d03ce91b880518ee39141e78d71119e20447d68d531a021e3460881190e1e0df40794805a46e2014722854f119e20447d68d531a8624341e78b692996150c3c6921b0ce619fc39787350c59243691b8b791811201691b8c648eaf1d5c40245d395a62f841568c76855f51ec157890d0ba639142a788cf11d220447d682ad1aa6384c5698dd51571174ea3d8c550ba62bba486c90d1c8a233c40886011aa6395415683df17c2107c5e3490d98ee4f3c29e42af855e391446688cf1f5224a44088d2319fa354c6a1860115562a246ea8aba8c0320446a1835f15162de46d1435fa79e3e842fe42af86be0abc5678c3524c211ca157c601055e172c4868ac3154a11cc1f48b6c921b14844968e1b25750abe46788111aa6350c48688cf102223347d482af26c918062e488cf1022354c6a18601121b2a4c1e98dd3156918062e488cd1f5218021afc90d0b9617242a48c6507ea49441c0839d0a4224b41af872d1a161e6c1f88aa486bf1df41b0835f0ca63a2a486c8cd119e20446a98d43121a2e646068b7986fa3582486d3cf1b9e2a4a402cc55294a2bba2e9d0651f5211ca29ec597177112fe2d28c9c876f28bc4fa82ad87de3952087c3e703960f0c86b8341021e394a0e5c86d097e4cba016c1cb005a2702020cfcf076e0d72016c02d0f7a01040e585d3005a4b4c48940538e1e3312016c04125a6353c020802d1abe14f40e582ad00a624345d383bf1009243602081cb0ba600b429e8d4f055a014c6af85a71ab60efc5bc8a8d029e24347508ba09ab7072c016853d0082357c6a782ad00a630ec6dd8ad480a7357c6b58053174e3b2c648488986e22c6a029c92b16f2357c56a85a712562224423886d10ea22b47508052855b356c02081cb0a7a357c6b583c3055a20166b58add188616a42c942ad839614f4020802d1abe0ab40a78e188ea31bec402919e855b169c1e182710822454c43a86a1115a172c25c8751055909c61b882709ab701040e5853d005a357c6b5892b1ab535ae1f383e515b924ae3aa83fd03c60f641be85e705c21384372892b212217ac0c6902326524d2c00b832504be0c726adc1cb0a7a0f0c020802d1692169c4448371108e454c43a86a1115a1d42029c05318fd1d463a8842a9113169c3aa8d5f155e35ac6768ea10a92305402988889a9f01046af8041005a14f40e5825901860f6c14a866f0af2353c6b6836f16512de61df83bd16f1353e1f083e515790ae61f28592805b00b43de8041005a4b4c0e585d3122500b60208d4f0a7a00b40e580e703260ae4641889507c230ea15cc40301ce4c440c88193057122567658b9e89b3225426c92f89a9f14f40e58a5315aa23961e085a907ca06bc2e48cc111ca0c4a29ec5d3039631620d3cd53180d00b602087df0396174c0d38c8501ce064c2d3802d07ce0f0c29e8d7b14791d4633785cb0972356a29ec3e70b4e100c07393110322064c74282b90ea233b42e58ea10a9212e4156853d06de454ca3e86a101364bdc07d8085087914f6270840301ce4c440c88193187a197c29e42ad87ce169c5ff836f05591d461f388cf11ae20443ee8f990a52104c1b781b5170e33742a1427186de2ffa016c5a70806039c98881910326291c61788fb07da316c2ae82b9172600b42e584b90cbe09c460384e10a7b353c3a8853d08ea10cc2ed91ee9a9f1c9c32f855d0ee909c61e781db1aa60db416c880f10324dd4430892704e2394a016c55d09b6039c0c98c2f07da100c98885b7119a24a43ce86a1005a029a15cc25923dd069e02087df0396174c6a78dd11a9e072c15c83c31d3a0f9c2d381a7035e2af46bdc36f099e0ab632f82ac834f069c67642b98b4e353c15c81cb0ba6291c5648d95185e35ec40e816509723eb48948e530d423b063378d5a9a9f174c02087df03961d546a78add18c229641f281af1d0a0c4c60d815f0dc9353e62c83c31a9e28026b5c8cd1ad6235a6a7c3e70b4e1d547428ec1034f0f9c46788d710221f747cc8529036a069a15cc0410fbe072c2e982b91616353c6e8cadd18c229640d78cbc9a9f174c0e580410b4e353c1f383c319da374474ec9eb1b7628f26e8ce85035e2abc55e83d7278a21ea585ce9d1615353e5238ac91b2a20744088fdd1aa60f5c60342b98fbe1d546a78add18c229642d482b9035e17226a7ca011a9e0f9c2d38e851ba23b066768ea10a9206bc56b8aaf1bc7197c1234dd19a9e0f9c74288cf11ae0ae43ee8dd1155d353e1fe8259148e2b249df8fa7101e08f46a980c91f9e301a486c8cd11ae3ea43ee8d9520ca3b046748c408ba7072c4e080411abe072c6a7804107ee40143d781cb15aa169c02081cb1bc6294c2e9890d187641940b28e3f903a44a41e78fad272124361c093e9272e246c7ec8b9e8ba7169c2e585d3119e24345cf4de38b4e01046f181cb14ae38fc4078d530b2a306271fc3f71f524efc83283ad1c7e3102768cff7062d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228c2f9872d0d9a1ed449648a399da233c3dacfad105d19fe2d3867e8dd734845af467f99da34843a446158c2a140a314c4d901e600b45a686290a9e38a439c8b2a8ce73eb41e1878f198219bc1b4947313f918a65a6854f19da233c7d683e71c521cb42d3862901860f5c1e18cc50f1e3304387866f06d24a3400a829511460e9c8b2806b239118a667688cf1f5a0f9c2d383c30f1e3304337836928e6280a30fc87b165918062bc8b108be715246f18b548aef0f5c503837d0c8d1366079802d09b2153c2bb8ced11ae1f7442388cf1f5a1eec592457781e600b426c854f07ce413c35083c30a8619bc26786f489b30f9c26c85f30aee12ec614842b1d221a0c650940f176d15de60f85f30b4e0dc41de91530d420f9c25c85768be7169c3da85cb1a06188c46788d71f5a1f741e1887b0f1e187c3c644d989b217cc25d8a691c6a30a22f9c6eb09b212e42d386010dd613641f38a350a4221bc2f984108c030f9c1b891530d4215de760842a89b31bac2d387b50b96340c46788d70c4620447d687dd108e28d47cc928b03e6394c8b3811b092619cc33f86fb09b1118e467835f9f5a231a1a6c8ab0aed0c261c08fd481e703cc1a6835f18d200b418492a70c5232742d2854f193e12ec9668bae861300b4a3d92a70c0212ec486854f0b8a233c7d688e90612384c2a794a508c523a69538601097624342a788e9055a2a0a486caef1a763152300cc57194e2bc42a794a48b83153c9d4435f869a03cc01685a70b820d7c48684bb18ca153c2e288cd12521802486cc4918ea33f439c908102d224bc60787d90c223f246374857959e34ec61a435f8b82169c1a680f3005a0d7c0788c6718ca153c2e288cd119e24a47d68d5117b2039c29b88c68c530fe4061862529b215f442b924d2066084a2e0c34d07aa169c079802d0c524a9c48684bb1a42353446688d1125220342e0854f19fa2f342f68e51214615f40af83691f7a45c22e0c4bb1a9a0f545f785ed1ca2428c2be9171206601ac05385c1188d24369538c4907da2db464d46298b4e00b4953890d097634846a688cd1f5224a45d082af19fa2a6c1848628974312ec6a685a7005a2e841848bc529a22a4a5e2c4bb0b4e4194a688b8c97432f448328aa4921b169c62483ed121a2db62a78b3f8e7223ca486caed294a41943a4881d281e3eb4349d05d176d162e60790fb17350d360798693069a162c6348a610b4a153c2e488cf102224341fc8a6d1aa6107c616458b869a1a4c079858b164716942a785c9119e3eb46be8a488dc324a41d0458b87f2153c2d2802d0b9223344688929101a33f42c58c490dc2039c728890b02be003c70880d101ee01c40df85d306d23382370c5a50b9223344948d5119fa2f322c5c5a50b161b847d085af14651b862d2854f0b922434467458b94be16942a785c9119e20446a193cf17590d360168c9d0d260794079802d0b4e0d3463a8a4d0976125c2e58d4d1732233c5ee88110806039c2f68e5104b2354c2c582bd0dc230321a6c69301e600b42d3834d193612ec6908d4d119e20445f7890b16172eac6a18a5c92170fe43e7c2590ba50d362d38c9b0976353452e8d21119e20440f284971aa61f3c2f68e511f42162c1a68b7e8f9f3e845e2469381e600b4a3d86931216153c2e487cf119e294463e890d9f5a07823e7d47b121a066c3e78ac7150b05a479147cf8a9e172446788111caa0ab469f87cf1cae0e3c4748e3d03e52436a3d854f121a2bc425d8fa1150924362a785c9119e3eb44088e55071e36b45368d531f4230b2485d47b194e31dc5358aef1a4223344678fa9102241946a98c551f4230aa349c02d01e60d7c585802d28f6153c1578e390b8a23344948cfd1216153c2e288cd125233f44678fad055e1a4c48681e115891a4e2e288cf1f5a1a4c7d083810cc62c547ea8db88d273e843494b0b805a51ec4f3ca5d0fe2326a4c7d4a5188d238610883af01ed1b161ff8215041e15f4362482fa0ba2eaa2e9c0e7076f4cdc72843a199fa28fa079c02d01e60edc18c92f30ba6153c2e488cd119e24a47d683a101ce17b4728857d0c4a1b146d28cfd131d1b1618683150312245447080f7006607e21d0c3190d8a263c18c82af19fa0e8455d46c5863215e4457866f0f1e0e3c72a94808ba70c6463243b781e600b40ca92f3076e31942a785c9119e3eb446392f30a9e1724466892907b6030c31281f70afa174c59f860199fa30c22e9c3ff042a084c06f8fb1006614f62678100876f174c1afcc65055e2b2a040c08101f5065601683d5200a4f6492883df03363c8c5a68e5502d229d2079c02d01e60654524802d06be039c1db923722de3844267803086bf51ec52e854f0b92233446789291f5a14f4530419586be06546328e45119e204438a4195832a039c20181e504b2403c6328e45119e20446a986c51811065630086dd1c8a23344678fa9102250ec69181948dbb165c5cc46018dba391446688cf161618048108e928dbb4bcc63b8acf08e63ea481091dd18690d7e1fb835f01ce48dc7289247073e4cda1afc59528f62c8c36e8e45119e366c417881106bd20be4678e491b7d1b762cb8baa8d8b36341eb86b19c5636221dbce510bda162c073840303ca1b14807834d00d61ac412540f3805a03cc1db8a49246e0ecc2108a5d0b4a153c2e48f6d14c2) (q (ReplayFast.packedGroup 6 0x398a0ffcfa30e9e142417a863d0da63a2a0cfcbab0b2e2972076c19f119d019603280ed0646124c1eb809f005a030c0ff849da1ea461c0078ef503ed07fe01680c31bde511c0f1809f093a15d40ff8259080a3a3434a8e590bca391a24ecc650af207fe0ff94a51595124e03280ed064600b42498b23149a127463a4493813e124c2cec62b0d1e2112249c09f005a066c24985790aea162e5428cd1157515e63c0840520be09641eb88dd24fe0384064928f1106508a2bac857097631d2249c19b18ca2a140ff43238f9a027a184c4bb193503b6032809f005a0c241918c650b4a153c2e488cf1f5a0d7407684931862529441a8aac89270f6c0618fd10cde09642d2854f0b92233c7d688cd1f522374069878f1ab20f2455641ff97920ab455d40ed90e2030c2d2854f0b92234440683db0a9a03b42ce81ff023230c40b48e1e86bb030c1ed90f5281e003c70b432398ca0d742d2854f0b92233c4088fad064652946d18d770d661ed21aecc650b4a153c2e488cf10220c8c4668859112605a443e872d1812354c73b83e914490c8e5fe8d5314750c26385809e84873a84649419f90220e42032c09f033e01943c0835c80cb067c032809f08021e041eb82e103c60ee412d830906fa234c38483231d16090c76e4309818610043c083d705c2078c1dc825b21be088c3ac837d239240dc74582430c7a3b7476787aa80cb0c240cf802d18ca019404f40ed959a0ab45ed406580ca153c2d285c9119e3eb440882e107ae1e040768dc50926096c2ba88ff0cf21e243878ee88aeb0b842ba837d06450cae7d688110eb903b607681e117be0ab456840658a9e16942e488cf11520b841eb806506fa124c192832306561c3c08c940325ae292a195c78107ae371412d840105c2079486f857506561c843948e230eb21abc6f8457582a204f499c83310951124e3c083d71b8a096c20082e103ca437c11182210eb24ce46f8888d095101962a785a50b92234440688cf119a0b841eb80ed1a0e0da403240ed944a0ab44f4406583b63eb440882e107ae10047298d41280619bc249809b04462194023829521be096c3ac80010a4e06fc03880f701da3a940328366893b12ec0f083cf020619e449294dd18d61f6c45685751a02173424e81190a9210948b643099f42067e0cf8309254e15e42d2854f0b9223347d485378a6e339c06980e71ab222da2bcc02d181a339c0d58c6a8613067c04f802d061231942a785a50b92233c40888cd1f5215e406980e71ab2368a2bccfad1022096413388dd0ce628c40f0858a86130c240cfc09f0af21d3c0cf86248af3027c2bc93cf240a224e2d2854f0b92233c4088da310e20ab46a98a248af300b42bc4871955a0ab45df4835a7762b423dace6d0ce7354c9dd8a4e8c5327cc6a98ab68b072f0c0928a288af34f3c632439194ba354c60f40f38cde4f9a049c0931ae5027e1c8809f01e600b42bc85830ce632742d2854f0b92233446888d71f5220343ee94770c521f3c201854f01ce083c10a815f0afa364408c87b503791f3e54b8bbd158d18a62d2854f0b92235c3ee948f0f9e0dbc31447cf972234dc5ea46738ce620d464e85a50a9e236c66047578a9e3302339c3bf077a2e0a2c1c6730b0519fe20185d28ce719cc1ed80c30cfe395454186c5a49218940fb857d02720cc4470467f818637bc1ed8c5519461d5c1b78551249207dc43d8119027221c448383368b0719cc41a85828ce70f7ca4787cf1121160e2c186298b4a153c66345839856503c41b8ca28af30e4404f80f3005a15e42c18629193a16942a785c9119a233c7d48fad28ee384c31bc0e70bda0c34728857d0b1206240d0901a8c5315e464e85a50a9e172446788d71f5a1f745b98d371609160e01680f3013e0e442bc8c9d0b4a153c2e488cd119e235c7d48fad0fba51dc2c18e1301ce1b122c1cbf307c634dc6b98b828af332742d2854f0b9223347d494770af22a0c077c0c307b6492407781f7061a160c09c90a71b8915e62bc8c9d0b4a153c2e488d70fba308c6b983e3281e20dc5fb4391813e283404f80f3005a0e4464e85a50a9e17244678811013e350c58243918cfe18a45b085a50a9e172446688d71f5221643ee94770ce618dc4fa8a2f148a096420180e706de0f840b482bd26fe08cc1c847b586de2cc231bc3c10b92233c1eb86371fba523a31bc5c911ae1f7431b46738b4a153c33983c1141919ce2e488d70fba0f8c31bc8cf08220dbc3394629906a18a42d2854f0b92233c408863707c2301452246378b92235c3ee8d7319820f0451c46298c6e18a233fc67f193a16942a785c9119a3ea4a3b87b5119e3eb4170889313ea28bc84983c30f1e19bc1da48938b4a153c2e48b79119d1ed617083e3141a172446783d7078233041b48c988cff327453085a50a9e172471088ce8c5330ac7428a6a813f03cc04f854f19da233c7d6905d0c522bf2309c3ad073e0c9a2f9c7cb1125027e31480f3005a027c3da85f3077e184c15d45f390f62e3226cc5971485027e26c80f3005a027c2f988a310ea22b429d867e9147136407983e7005a228c2a888c7294214ec3a448c78a762ec204fc5a70be6027c4378875102222b46908a691a862eda04fc3e7118e23a404f8a1d294229a2474c5a71022233c37548c799da233c4088b0a8f6b1ed443745f38b7a) (ReplayFast.packedGroup 6 0xecc29a918721ea0d4c21080df012e003c77a8e790eca03442d086510ed61da411485150c1a1be425c8e7b088a27dc5808af50a9e2c4a00ec02d005203b416a852b1da648f42498acb0a9e48f461883eb003a1cb494a8c7918c6134c04f401d8a9e0fac701865f1b66207c3ec880d103a22a40ee85a50a661aac357820318c6135494a852d109e1cec241848f09ea007438787f8803b06f40df801d023a013c3f784428a6712e4717452ba47a319216ac02d005203b491e8c6505aa48f456585a5181230c42958b1f0e5a318c32f8567071a1df216ad23d18ca4a7c3a785090d561abc16a8aca87774dcc2b38e0c85ab2f6460483ef15f62074454865f08c6318c101d373077503b60168029040603b43e6819b18ca124c2a78f170d8614cc14d86b30da63c743b187671e1e3c7c78c861b0be20b5484786488a6700a407682030f9a00b40cd8c650926153c78b85a517b2292456583ef2206159c0938c62840703b41018028892705a40b38aba872316a41504203805a080c0cd83150a9e16941c884b909262ac44f680f3157d124e2498bc3179a160ca64449382ce07741f78afb103a22a42498a3f1466118c1e4836d05b2296c29985671e4d124e57d881d1022528c6a18b7b0cbe34f44228d0500561abc3448c1d26e61d141ddc5670ee90e462a785a50b8e233c40888cd1f5216946cc940b1231080e10183158d6634f2101ca5d0722311c5708c1f17de0f3c407816506da0b6410140ed805200b476981ff0e9e1b4c6328a49159630244e98bd8811f23744718ca8802b0f649b380152882245419881fd0afa20b2014c0ed00524f640474301861a0c5406f8d19058a404c1ce80bd122a4ce493d409f8ace33aa047c91100c900a6032809f01da2444858802d00ca07bca3d87af254e066c2a783d5200a10841ef93fb06d238dc0b38f171c623c343b587730ee200a40008f191e3e18742f88301011d03b603280ed12220194016884b246e10841b481ef0a9e1ebc6258169141a2014409880d037a049461141ef8f5e2d82076c09f00ca2444032802d0f5e51ec64e83bb07a216541c3841f1f420e940768a9713ea2aa434180a504a2493c38781ee81db03b440e8fad175e34c4422870f26390eee57283bb0b22124c40e45919b66312a1ddc54f24a20eec5d78a6102ce399440788151f5220fc57d839518460a0e0528683249e0a0c09282fd100d124e4088e6514c107be1e583d128be0c9c10c811903de205441f828288c71c649ee434d901e204c1a68864813f019404f83b3122103be1ed80c301de1b12121c3d703ca0ffc1be82e1251a4d9c19290df21ba0c743a9861481e705a40d7409f805a019404f87c71221027e3d7947b01e6027a0d7c36d1dad03ce3d780f312224f3c2ca8ae51c4e2982079c7af12220f4c9e78ae514c22fcc713816701da0fbc20f8387103a0e941d388111f5a1e42076d06528862bea04fd47b18ee29ac57793cf18aa0fac0b29103024a049c32f8c2b19460e1c3938e4c80cb00b404f806501da03cc0d784631c8a233c7d687bb1af106be016809f00ca03b407981af01e617f44678fad0f761a4a079c24301e6481465b84931c8a233c7d6887b20ba2e22249c5f5078621ec2098b8d05922f42079c0f3048721bc43a8fad115a391441740f381e6391446688cf1f523eb4a3b905d151d03ce43d859110f60f0c322860b188e10441b4824281db00b404f80ed092603ca231c5b90bda118a249d205033d03ce0768065005a124c07945fd8c8a1baa079c0f3035f16942a785c9119a3ea4a3b88cf1f5a1eec54040f381860f6c32286eb119e3eb40d785fd01e63f422fec7bb17f1124e0768065013e00b42fe849310dd17f675685fd0c0216942a785c9119a3ea4a3b8aa08c0321ec3008c468bfb0f8c2fe85a50a9e0ab42e48dcb0b4a153c2e488cf1f5a1d3c95485090b0e1aac35783c3198a1044387836908b117f61f18645078610441b4861f04871d3c95485090b0e1aac357845708b21c3c8e68925115a090a2bbca81059e29ba24ec4bb059e534a0cfc3db01861272076c0ed00ca027c01683c30aee067c2d2854f0b92233446788d71f523eb43ee94771776473c9028c728bab0b3450f457781da019404f802d033e15dc72288cf10220f0c46b87dd1a86473c9028af68aef0f0c0cf8e4511ae1f748e788cf1022350c7d688e50bfa2a243dd8ed31529141e203872b09510a5e20381e50f02096482f80e71f8612a428382bc81db019404f802d01da0a5c2d2854f19fe172214bc02d013e01942bb80ec844718ac392868f0cb2088c30b924b052e103a2cec3e31ae515de2d280650a9e172446784939f5a4f9c3378844832b0f8c66040ed8f0203b40ca81e5080e118c12c80e709520af403585d519360e447ef87ba88c72fbc0d7cdbd1935065632283c329ba0652076c59d01da19141688ae1035e29720caca6911ca2bb2076c8d70fba21ec4678c470aee03b2032c065005a065423143239b662e120cac3230329118e2318c64832b19cc0328493032a118e2d2854f08c61722339c02d09260654632449380ca00b42498673013e00b40cf854f084221f43b58f6c8927019401684930ce719cc2d2854f0b92233c4088fad1322520a339c6dd1499124e032802d092515d6a6e8a5e8927067c2d2854f0b92233c7d692371bda))) (q (ReplayFast.packedGroup 6 0xab45eb41bf980e51dc3cc408f8e9e37c4384863d05c207942008781298d019600a9205005a0074640806506f20b841e88e45119e341c4f590a3055a289a032c02d003a00546408e45119e3eb440888cd1f521e6472a82ad1ab20e3c5e080d3011e01940df81f301360c5c3c7820d0cf906fe00e8317279e285a032c0651aa63062047c6b3011d019694f8a56802b007400a8c84809f153c1f68b3e802b019400e804f0f5e00b4640854f1c8a233446789291f5a33f40df8319065600743d78e45119a24a42a788cf1f5a235c3ee80151aa23ea418b834517262f5c31b8536802b1ebc2d38c5f07ce0f0c7148cc1198a211c39683690e1e005460c4319805a00740278c810f5e3914466892919fa233c7d683191892354418b8bcb24d62e1a18cd2a7037f00b400e804f00ca32043d78e45119a24a467e88cf1f5a153c18c81bf065730bc1a28c40837f3eb440881e50f5e06fc6a88317068a291c0d38bd717260b847e183d7000a0caa0dfc7af18be295c1e18e35037e331460c8ba50e1e090a18cc02d003a013c64087af1c8a23344948cfd119e3eb44088319147a31046a08fd91ca6354404d8b870cde3fbc5e54319803a013c0168c810f5e39144678fad1022233449485a707020c646a88317279e2daca2a867c8633295c47d8d531a02322460c811908b9019600e804f0f5e01940c7854f055e391456d88cf1f5a0c64564834587ce128c9f3831d8d92413a18cc2af003a39144668929119e3eb418b8a8d07b633f49288abc831f00740168b4480cb013c00e818f00ca0abc7228adb119a233c49488111f5a33f43cc8fd9157a2de4546418f8b4e00740168a5515b232341e788fb11ca321c62e818f0a920b546a98d01182e046422e838703363bea16ac5a7101e204440c8929119e249c95d93910b95063e1e78ce30a861a8c321939717cd013e00e8b490f5e013c0f1801d005a0b540c78c8f1c8a0f0c46688cf11ae3ea47d687dd28ee33148e78add0e1e310c1ff831907b20df41708243251a4d9c1928ba7063a34dc3738bea863300741e191cf1886013c1808b3a831f0b54027801d005a0c641a28b450a9e391471488cf0e723eb4714872d07ce169c00e83c3198a33043878369165200561708503031e00521a2c319003a00b41a282af14f10d161f385a715b20f0c2c98c3f06fa14ec64385510b92358c46693e917cd0c661f3801d0632391446b87dd078622242084319805a0074361831907ce169c2048c17078620dc1b88847190e3304436886f060215244948fad0d9a331432f872d0e1e122a18cc319055e391455788d70fba211a18cc3e70b4e305c56c83c306e2211c2158cc122a61f5c43688750cc206a449488ad082e1b342e587170e26188c3e185be85ab007416a8c61009e4f6402783d5005a0074647854f15ba32f4156838121462faa16ac04f05aa007401683190a9e391415788cd119e24a47d68cfd072a00b45648abd0b2a4f3c54f8a8d24365234396870f1a4e3554a3a8886863342c462e42d5803a00b416a8e45119a24a467e82af063230bc9ec8abc86334a9c62c42d598ba305c1ea83c9063249445f393d9187e0d1456c404f809e1ef4027801d005a28041e182d516920f0c72288cf1022354c9488fad0a9e0f9c714904f0e5e1cd42a1878d0887198431a42d5991e169c1f38e3511f60b5461f836f10f606948a9828b10da17dc33089290d9a103639887370c590b5671a8c170b4e23ec643872707ce239456c82431746072c49486cd0e5a06fc2a48de2837f0f9c2d39059023b33b42a188cf10223372027c2d5009e007408e884b1225047616a811d003a244c00e81bf0a9e1ebc60d80f31d890b56027801d05aa0e564258c5886a70fc490d88690e5e1cd42f942d5823a39144678811119a24a400e81a705aa296467e923714790b566a98c1b19fa48dc5ff420384be005a0d3c1a7148d0476027801d005a323c62e87af005a007452a811d1aa6212c60b411d9032249c9368844809f013c00e811c837f1ebc52c411d8f5e2d22027c04f003a391403288cd119e3ea449488111aa604740df8ac915ba0f4447a8cfd157906fe72288cd1f52348c1568c610b2a2faa08ec7991a46306a032ca59055e27aa027c02d28f600746478a5518ba1ebc016801d15b2013c60b8fa107a20e1c20f8c3f074a3fc475e404f87e6354c092880f2206373c382401d80ca1ef400e4029877e0f8c206401d80ca1ee400e8c67009e4f6403287b90052013c00e802d023a326c2a781bf240a212c87a8c2116ce31240af81ae837f153c2d2884b037e297a08ec3b3009f01943dc801d0052013c91e8c66809f00a400e8065009e2d8a076c7b915a1013e076802d00ca013c2a785a5023a080c40888cf1c72171a101c7b914e1047602782030f9a0472141c5090e123a3c469411d8976059c2a78b67023a2eb461083cb102a528c41f83950505080e3dc87cd0a9e16940b38e03071e15d40dfc5c7119e20445898d43170103b60168065009e153c2d293cf0f9a03b40df8811119e171c25d89f3156e03cc56241bf8f7218a2076c54f02ce03b42d284bb132a2074408811d89762d9c6a98c2081db380c1f58e9e809f013c2d489e6809f1ee45764029803a2c64032401d805200740278b34813f1c54524404fa7b200b443e906d0d5616e420387810b7a) (q (ReplayFast.packedGroup 6 0x325a3b9c6c30e2906d62d3904f22a63aa40da94888ee333749f347638b4e2eba38ac9990e291d767d682388eb31ce467e88b511851d5e39c88c88e7b3b2c5bd473b87ae0e240f283ff05c2240486e90df0ea51cde1c4856b0e4e3eec931877f0ef20b949be47358c8e233a398ccfd125211ca230c461260d1ca63df805b1a6d1c86765898c8a5f0df4297471b8e4e4cd238bcea1192914be3a7852e8e2b0f8c3de8d37059221b443a88df00861c1649488ad0e091c262d283e107861ef41b787568e0b17dc3de85a70d9a172c75086fb0e3646fc48246eb8992031c34882871e9900e68648039006603da374d3f91fcd09be1e283ef04dd1b9e7309387267907c690281f0812b07943c0840720da21f48c3809521e919f61e280a50cfa417448d892510c21f6c95246dd8992031407e46c58d661bda34bc4cf26b91a4e0e5828b274e51f2344c4cf28b1174e1fc8d830ba649ca148c59b0521174e1cf85d28cff382430f8b568cfb1a0c052934320b919ce26494068cab09b43ea46179e2217d2277d1090bbe3f9a0bcc179276109fe2b3842d04fe41aa177c3e5206a21b44378fa9041213bc103427f890e12c434b841c84df094433d827f05de09bc30b43b987fa446a1d5c2a3075509fe41d82f3218e09fa15ac4b1207610dc15a40d984ca0f741dc4095812a4fda042c08501b1192605f8e008aff003c864422185260a5411083a704b6430c109820f0b0e038c09a8cbe84234bb48568330822f430c2bf857d042608441d280e3066239f408b402180421fb231bc3cb04a234dc43683410c6b0f2c436886f1f52204476c9365289e3efc02880a1013a16fa316d35b0399034600880d12022455a314c0e125ed187e173813724f5187612782bc8b8f2d5c2e3460187fe0c34107860101f9186e1c181868c2f0b2c90a46158aba136c289460183122d5a2fec4c50ad236c2135c26b10c117d669492ab096917c62a48ea28b8f12c425984390912005a13ec81104fa07b22dfc1210dd115661288d3710e64db21bdc37b07fe15622d8c3ad05ca399a2c8d011039d14de12c909e866f096429b40b781860cc419b817d016d07e609f81f88aeb0f9c43b41838706060c0ea4187830e15d22c1c1810aeb15940ea45478a8e19522a9c56b259e050c0c181d08a6f360c33f45358ad62302299c07f002d14be200903723923a3c3d5452d810e017209ac135028a005a1b1c15f24410d863a7840504b216c41b08de7073a0b9c1b1452b903636ca281c93502e624fa27ac1731351135e1e783cd1271134e1e483cf127900263e58008891f1a0c247905c85f7015417d929c891f3704491448b8d4633ca241c85d06e5117622e8cf11379117616682cb13010eee35986d30e96391a1d9c9a90e7227321d4c6590d1e1be21cac3cf1c590e461f3880f10220724887438f9a86203c1f38d8b1a390d761ec8d9102720d5e48a81fc868b0b244b2432b877e1ec4a4240ef86aa03ba014c3e306d60b646d5802883b30b241b582d903b10c666d989d884e30dac49f40c98192002c12c83a9019241dc93c4235931a165c4a64229820a32aa106c2c907c6393a0d3c1e307b622ca0cfcfd703c1007600e8065034e067a0d7c6590bd5069e00a923d02d3019400e8169033f1ef462c416982d2212c0b4801521ea0fec2dc924d003a00b41ab810d168a153c43e84210ed63c0c5008125163505a600a83fb083e00b400e801500ca067c2a781a702d2294c0d78c12834f0074594801d002a01940ff87b9168d067e1fd8a5515b21ee42d48c8d083e083460b850905ea0494359815f22060fbc5f3418f8f02101c2dc819f21ea49348c38e11001e509404a906c80cb063c04480651c8a235c3ee801d10f62cca032c01d00ca2ca2044c0890f9a0052044c065002a00b418c85b901120d7487a85ed02be019400a8793003a00b49ec81a70b4a153c62c8271068e331a0d3cc3f182e31745d18be706da0fa46b683a31fd60b2434086750e2608d439e8ff28113005418c8065003a00b419585a50a9e391446688cf11ae22c440887dd0112069c43d8e94811316e420387a7230e43d4926872d07663db406f815f001e53f47e4852f04521d8c0688f0909ae3d047bd8ef1004617fc044432b805a00740328319002a295460b8125230e43d4784800f1de90c66032802d0336007418c8f2302d2059c55e4319987e3a6456c420d987e295456c8391182d06fe87a830d230e062448a8cdf0661019600a9205063206fc03281e3002a1e0400e802d041a0cac56c8ac915b6391446788d71f5a1f7418b81c3151a3f0c54f432b841a0c640df8065002a0074016853b11a6057c1958e5507ca3162195cc5d191a321c2a88552863306fc03283d924a1083618c81bf805a007403281bf19024a9c72288cd119e235c7d48fad0fba0cac18b820d155e2b24546854d03862b5c6738a9e841b39144668fa9003a51dc62c41bf802a007401681bf068a153c2d28e45119a3ea43a786d3041a2abc54f8ac9032b0f241b88194868b317460b8837190e1d3c28486ab0d5e0eea0dfc065247a0052032c015003a00b40328c81037e291c72288cd1f5251dc90289ea837f0054902802d003a01946408e45119e20446a98fad119a3ea40df8e5306320cac33d88f507ae2a34a3b8b9286572b6ca3b8c5e86333b4c00a420da8ee) (ReplayFast.packedGroup 6 0xca2121c0750486212c35d46bf938241744c246bb936a00540338a488b03354452f424380ea160412146a58b36381c2168cf71d6118667d68811079e3504680878f013604643378742848701d412180150c31090e03a82430c33212c4da424380ea18642d3884b0d4a212c393846518ca013c35d8c3104862e5235dc54f020d1a9647d8c628d3b4bd46324619909631a22c0c84b1221103e4c285510a0a2ea2205c5a70b92233c7d6904f079e150c30c878c87bb532c5da43538a9e152c4eb410787e209441e581db1976413c90d8543119a233c46b86a50e721a04430881106a6041c7df4375818a226c2078033020104ce21c843706e902561ee8094816f102c312869d0266160405b407580ea2c7223cc0e301be3724808847906611a3669a892c89fb038c9b5435590223eb43b8407580ea2c32113c8f107ae1cda09ed17d027a045489c422399ea40243a941bf96ce294a0c7c5a51935042e166897881df169c28e408f8b4e298203ac0ef00ea43d48c380df2186020c20385b9249a04d41c4805c80eb088c03a802d031e05a41f18979059a36bc4e040758216088c0df807507861ef47cd83e3011e25244a585a5059a070c286905910de12e47d68338811f1ef40478f9b044e070c43a88ad068b391452e422798921c245344075837e1ef41f180751f36297a0dfc7bd011e0f8c0df822712f20b340e190b311be04643878d9f06161b5c4e542278f7a089c0e18875115a39145a6422796be1c2459741bf8f7a0f8c0df8075139d06fe3de83e3037e01d61668e410cde01d20dfc4650f7a023c1f18b5911963ae2085c223044e00b40c787bd00ca042c4a2418f837e063a085c40908ba0f8c1e0810b082621bc7d687bb1d96260a113c7bd00ce089c1aa83e309fa0f0c81a886f10ea3eb4456868d068a335c2d28a1d1d9629a2346c68d0b96175625c846086ab089c1f183551a9228621a2cb39068a3b2c49c44fd859217521a2cb390aa23b2c50d422787c60d1434684fd044d1a362d28bab1d96326a27ec4fd0a43152428ac4c5036113f61f190d105920b34581422787820f8c204822708ba4c1c859905909e212c64c38ecb13a9089e1f188fb0962089c86844b18a9e1d247658bb0868b0f8c11d846504c60d144c284339d96273a1a2c3e3024e3ae4859836f05920b345c74263992a3b2c5d4407580ea1d3426285610eb60994254819116ae12c421892fb091243bc13184b30dfe1aea132c4c501c60cc45ab86be844f0b241668bb284471ef411185b9080e09948c390f5249a037c09a90c30c560e2411342658d1a0194016830b07c648140c7834504ca24da185c5a5139909961e1841310de42cc08c806520b2416c2a484b904ca148436b89c284cb4814315887d005a1c942f085b9080e1e040f290f528ca38441328659061613f4763860f0df10c2e39288ed061610cc28a46a7831245f2346c4c90c56196434686f8844329742a58a5a841b0efc1649314821707ac1f1840900ca52b422e810a81df1ef410680ef16a6045c1108a0288d70e8452e42218e7608441c483d70c8e24b45a68cfd1655084e06383d70d220882077c20d042611ac353801d01de2532353cf9b14c111ae109846b003a25ea263c3c10216390424c905a88d7084c10683b308d611944e887270486131c0e188750c7322b47228c9c898f315c3848ca688d727441f18d33059a327a234c25b21dd0ece1eb86910992495412e94d50d8218c437c4213841a084c07783b3003a25121d9c0a907c6297c1e185a707ae495412e94d50d421b04754904f22a618e4318892d0a920da47d684c719890e9e2cd902684270834109801d060e00b42d383d7138211cc49486cd0766090c47a8727119e4b144e54307805a2732109c20d0b4e0f0428e83d70d4e084c35e8f771b42273c722804f119e23d46244213818e0f5c1f185bd0d22132492a84b121f2192408083a70fd6084c086811508d24d442358b55060d1a9e1f1820d0b4e0f0428e848d25ea1a9c62489cf10f60dbc43688751ada1c140d24701a96626ba353c3d70d22495432483a704b64fb2230c56704710ce62a4854b0472251a106c7bd041908462b28210841b083419c81179f724adc05e80b1022d0ce610683c306722bf42308a611cba321219cc33915f9084610881450e410ce610683c307c60b2469b886f1022118453090b3289e046404d93071c821c3c33783391d96327c2eec4c926ad118669b886d1252094416483e30b4e147475486cd0d4a1a9c39685dd14be0e2423045dd90da24a436685a710de20440d181db2166513c4308023020e1c049838e410dae17dc09888010bb91c8610881810106073a106c72106aa0f643088703003a261400e820d1a6e21d44568ced1b2e272a106c20d13911c861f1872114321dfc3b187a70f551dfe361877394c21c544a247639d9629b2390c3c30ee61e643908763175e14745d6472187c61dfc3d5872113b91eae69b87c110d91dfe3bf87a79a6e21b44948d510e291e661e183e30812007422e841310de2044a2794ad01521c823b9c773003a261472e89c08ee7132457e82c91a6e1dcc3c489d08f231524435478990de2044a27809b10ea22b41f190b30232169c67685492002390436b870f0cde21ac4e547738ee61dfe69b8875115a39141f182c92166049c08c8c9d0e36)))) (q (q (ReplayFast.packedGroup 6 0x172406988d70fba34dc0ef84eb018e11320efd06904b637aa0a7c14b05de053c59a81c5091a1b0c586825d03be13ae2758ba9192e1c544e544eb86a20fbc2d481dd0aa20f0c4c289d11a6e0b24773900110da21d402184bd09d63ea44318675113e0824046883886a316a42e488cd11ae1f7469b8baf0392146212ec4e10e9a0d441908dfb0a921aac2f586591cb60da42d483ef198d06161eb869124aa031c3248d75214e132412e8185089e1a2a238c5a90b92235c3ee8d3707de28642388bae838b01d40e287bd1595071603a8ae100ea2c340a581c50e4e157445e813d0ac61c6c08c814f159613b4140456387ae1a4492a80c7214e132487c8b65020113b643788111f3227b20e2c1c502950c3e96e9034838b01d45868acb00ce190c2a48321038a42b41c4830f15be37d436b89ec838b13243618075038a2c3403a849f1a6e0b243b984ed1b9a1e22187c28107ae1a4492a80c71aea0c3c853825d089e158a321cacb0992190c6fa85c911ae1f7414081c587ae495406381c48c87158419044ed9bfe274224fc9510aa22a42190c4e10e9a0d446fd86ab199e17ac32c877485df03141ec8f3d0d2249546ba829304ba37a42b0865f0642113c3bd42819a6e2a3a12dc3d724aa031c26481c584b603f492e81008297383c0a540ed8f7a03b20a5c14b038a326a117c06513b107160a58b0d00ea1fe440a83ef045e0a0416681c507120bbc6d78a54850316a462e87f1149908be1f785a905020b341178cdb0c86010a117c065045e2712140cc5d0fb212ec66d92b7195e19e45cc809b18d6094416583cd259a127c276828085df0b341f785a9078242cc86884130232152417741c580ca25244e284bb038920565678dbd15b1201e032895e8ff3052c586807515c20fbc63282cd0ff2359c2a488010712114452e48059b6e3e5a400ca5d11ca27323fcc2cd11ce429464987f913991fee04387ea8dc715242de81b1137514be3fd886088a30f04859841302320bbe43680871f521b8c0e9414b96a22c3403a814b08a214bc3e385a9059a0f8c4008267009a0bbc0df48018786534c25d88948f8f077c016452f859a0f8c3e3448189762b52228ca7b0b520b341f184810fc2114440081df038602a436b8a6088a315942d4804d11be010c85c84b90e1e19bc7cb815f08a1120653d84810a5e1194400c0a9192d14be16680a91ace15444e844818b520b341f185b508ca20040638481139601842978c4489030b342d484810386359c36b8551128912062d481dd059a0f8c2cf81c31ace013446f804310de12e4275866f0902213a400c2631d9626143fcc5511acd1fbe18b89e08fdb24d47ec8950829701d4565814b005a077c2d48a490fe23162174c4bb0cc5052e03a8b0d159616a40a582e903be1f846318a4918d223f495e42e988ca26d46318c690aa20ba20a5c3ef0b5213843a6814b215a077c1c485650fc2318c52487cb098a021c2b18b570fd63f648b38b9509e2387434547eb923624947d487db040e0d8c680414b8f2616a423287eb07ae26d463188fb0aa229240a58f3c8fd716a44da8b9518c63b44750448b8cf60f3424547cb87de16a418993130b92014406a88cf1f5a1f2a3ecc06513711f2e7ec84e28f8f36bc56a40ef878203ba0a5c9b5294a0f64634814b18610dce1b982cd05922a521b9cad105962a2a051c3c107ca16a469084bb119a233c46b941b1f5220443ee8f971b66513c208805102da0dcc04580a322e51f0602885be8f6b20442df4073810e01ca3d5c6d50dbe33ca3d3c88b21ae128c2e586df27cd1d262a587488d171594970885f24ce12cc223868a82df0fac2d485c906264c4c467816f1022138c0458d408e6b0f5c39a82d08f330f941e185a903ba152c9628eff198e0c4c46688cf02e605b47d68373198a4f9c42e871104da36123b8c5a90a86172446688cf068220441398d4088a30e243a692670ef64b8442f845109591d8e1f285a9119a233c7d488111f2e08243b18f988ed3197c3444763a89e04b4090801a8eb7046485941df8aca077a3a8c22904111d261eb83e50b5217240ac8d39119d08a602882291f7d05ae2d48fa926c63e5c104947d117605ac3a445bf8796522c04e8fbf004616fa3a4c02300351d0e33a87508e7723d4467431d863a150a272c4b90eb9045e44088ce80eb01d44258117178501d608b807517b10e2e87a81770b72101c92691870f0207949ec9061071631eca0280970b42139239bd0f5230e037c861808302ee16e4203924d09922d5c08045578f722c92298c5b910fa10842648c7b0d5e41843b4853086eb13241ba44198aae106208bc11716391c8618082a30276083c7f180f88e0b1ebc61144298ac210a222dc45b232237c208bc11700ea1f3459a46ffa0da21f48828e788d8f293c63a94cb18dd1b062a4841c870b3414631437b970a34b4619433f99663a82121d4dd1305089e6a08e5301361b1a109c4c308bd045e03a8243070a045c63442118a96318a08bc211044e045c35e8c6518ce318c3d986a30a9615c47c7411798d22444360811704224bcc1bd8227067e084c6188c6318b233f426a854b125a24c497c8fad115a394c24885c4867f0e241bd83f103b630c46318b950e7233f41e58251125a24bc3ea87d911860cfc1998f831f191b061088c64822f045c52446bba6ae) (q (ReplayFast.packedGroup 6 0x77e574831715210126562804f15e100ae19c87bd0672077c024814b161a0e1427a872700560f0c27d844d06fa14ec1d983d7251a04644bd83911a0225121d9c549078616941d98d0d0722087c49c865f0a2a513c3f391d91305087e1f182c91a6e087c845444d82962c340ef8339070a00ac02484f509f615241e185a5089a18442c589b1127e34341c8865f0a2a4f9ca2787e7093210a22c5c3d7078648bc6d98173129a207469c87d6889b2c340a581df06720e1403a858b00910ece4c6844d129900ae0248075161a052c0ef8339070a13d428d8ed303360ecc2c78f230a4a000432f84cf0cb600ac328458f829601d4586804903be0ce41c28ed30b1713d428d819b0c223c8c0b98503089a25fa27ac4f50c8e13ee1e183e31ac625ea27ac5a51da60f0c1d985490a9626ac6d981730cbe20743eb8fad06d24c9c8e643b387c613d4189438583be01d44a7433983be26d215ad2d504510a664d2922f137d077e024814b161a01d40ef87bd003a077c2a78acb07de059c57d881d10220ce470184b905321a443938385079e350467c809b086e0ecc81d84870b1e43e439386510f4639d435782b48533153c1f78167003a380c25c8afb103a20442d2851b0f5e1c9c1c291031a82046404d912f18d210dc3938ed303360a6478f84fb0f0e3c6c34386511cea4c2435787a5074a0e6c6958ec8870b1844524433995960ce41f78afb103a20442c583851495162e57d881d10223414524433995960fbc00e906702322cdc57d881f101a20744548e250e5a170496b83690e1e0c3e32f877683bf0ab431a83e30a9e169418786111c8a235c3ee81df038a277a187c63507c6153c00e85a51c8a233c46b88110fba077c7cd830f038a27ba187d29113bd077e18786348217146c76980ed8336162a024c14b161a01d407681df0c9226d4085804912f20f8c2d282cd1ace152c1e181c3217201346d7886f1bbe081c25c88111f5a08a419c89428093169449a896100920f040e1850d29ba21bc25c89590b673eb4230410b936a192430880490b6627542a5810b1acd16ce2d986478a96272a2d9c2cd1acd01261f185a512c2257416683c30091077e70786350b660ab41f18e4511ae1f740e181df13e518d61568a768b673e6c00e44f792ae36cc4d240ed82961694586807501da13dc22e86490b660f8c1e1841310da21bc43a8fa910223eb445692c50c6a377c10380d702da191c655894a8c8f0f8c1e1841310ea22b4962886f10223b2c11489388c6b1fb44b045b38c92169428d85bd1282255c4de89810b2e1f2ca6889b30a9216cc4dd44f79c1e0ab427b40ed81da191c31a890f0559191e32386498f7a1ee44de464788ba03b41f785a50a36190c32386110961191e2a58d668c8716f44de898129a212ec18b89b3124a239c45689bb0b9118d607683d90c220ab414187bd003a059c2a783ef055a2bec41081dd0b4a3cf408c8e310f7231246378b9b079a38941288335073103b6076895712a21ca44b040ed81da13de1b98e45119e235c7d687dd206a2b4418b8a8a8853269c91789c8884b2aec0278ad2881f103c00e85971311052e858814a86f316a476885c88353052c92f814b084a10a458681a91f6a2c620d4c02d10a23ed435e83790352379427b8549070e1c9c419877889ef16a427b83d1070e18d227bc55109ee251231aca5b192a325c323892d257906a601684650b5206a44a289cb09ef23f42b941a987de16a42a884f714b6325464b8207079e06a42b1c2d51f7d13de4108931103a20442a88563257a32521bcc5a90b922334467892906f213dca52857286f30f441fa82e106f2446c64c45738f4227422b1cc9714c234b45d744f798921f2c51f44258296497c21244eb89d62b92276c7ef13e510960a58b0d00ea1094214c02d070e10a224fc6f50dee194c98444259f6a1f4c7da802d10a20e1c0818ae306ee35444968fad062e11941e8849f0c8e24d42a889ee820700b4578896313ea040c2a8846515d5040e0818aeb0b3622046fa907e8207341409388fb0206204c40c8573097222ac49384f7062e394c2128a970cde46a2275c6a315c5052e0a58b4c889b1ef41e085a907c634dc0e5886f0dae3ea440887511f2d103e00e89c4829f01944e2414b829e052c5868075166a1ef459a83e3168200b42b2832114f616a43e38b53140611cc0e484c685df0f3c2d49313062617247fc822883bf0f5c1e188cf11ae378432341c582b20da439a414f82962c340e2814f18ca1ef463281df11ce115440041df85de077c2d4822119261b5c69b857b17550bbe1e185bd214a2d541f783131ac6057c64e89cd11a6263a12ec65f0ae2021ca2c877d2096074a12dc5a911f60f3c2e487710f6a233a0aec3cf02b9077e1f785a91ace331c164836917561cd452e414f829e06163de8b34829f053c59a84e10296071458681df04b642b43f081850346152419085a907863b7c12e8d0d07221e341778ba90d522862177c2511a6e21b41a08c450c6a28fa12ecc9714c22ebc36b8d3684b7052c0ef85490642053c59a8b0d038a0fbc24686c300ea096c275871b0232097485982c9081d09763bf8a1883bf053c59a814b038a2c340ef90ad0aca0c8496f847101a60f5c3489255018e192485384c900fe03ea0efc46500ea2cd40a581c50b5212343618b0d25be) (ReplayFast.packedGroup 6 0x288447d8465176909262d482ed00560fdc1c383d104920b841ad847d223639cc7d688cd0e1e1c9c750916714350926232824886370f3c2b142498636286c1248a12863716a447d8b8b02ca3af471f8608806f138408182ed00560c6c1d685e70eaa0d6c2f58785006d0eb623285a9062e246c4928fa9115a3af47508c5086370c6c1bdc05908f90c6e2328317079a19ec48d85431f52154475e8c4482070f44005831b02060dec54989e10e7639121bdd47b061d0d6e3aa82e1070e0f44392860511ee157481c431b8016040ca3d830f15262a240278a96861f0c5ca688925097222b47508e450b922b9c28089f08207040c2d3800b08ca0c3a081c00b02050c3e4f688fb15bd053e032802d0852053a172c00b12b50a6614c89b8858730c42d48ebd1f5223347508c62858330d41578c38852f299c9178a40848328eca318b8480c316a41208ea118c623945208a1b059e0182120c8cd119e235c7d488110fba3af411f8ce91c1508fe1bd8a3a845b2244a504213934e41744bf41f192b241744a84191803a00b440389c5045e26242d482e8831b0f941f589a481031314040415184be038424480b50131049e262808501fe04040728b5681d7131483540cd81ca16c2007c0e5001d029e2d2864480bf19042a2403785c20fdc1e88d551a4e08fc11e818d1c862d5c01b40318b3e1a7c80d40119db22cc2007d245058209042ed400b85da00ac008800b001e32dc066801513f5003e00582ed005613ec176802b0b2a004400e864880170044176802b00be0044176802b001632dc2ca84408017002c2cd80110e4e0bb401584030b7a107c48781f120da39bc6f38151086e461c74084df286d002e00882ed0056017c176802b0022029c03384c901ce100c005837d001e4834093400f81ce019c05384c91abe002c1be81911ca2003c83780312851002e0c8840301d60b0c356800b061e33d422f875282ab0b8426080050649002e8f7800b02aa00c419441918e4a1c7c6c4849e814f165466c890e80bf212c00e87af0c9232dc3de89be806308b43078212804f179c392871f2046176c9848d890cd90046176802b004e004402f802d0806079412c80e7052e18d46bb82bd0c7a00c480f85aa806307947e7840307ae096471591770e4e159c3bc4011814e0df4013805f05da00ac20180e70c22085c2d28011076e12e412f861101ce00c2053c2ed0056039c176802b1ca20b9417082ed00564d3c05380270d4e179c39384030322005c12f8629057a1ab41ad84568323332c32d82bd05860d6c0c842e580be029c0138611042e1694176802b196e1c9c2018011073e19d41724191a152362202fc2ed0056009c2ca805f06fa06441d642158b3652aca588215095905462cd843902a2400c28b800f2475017e176802b004e1654393840301ce064402f831b075b0eb44b841b587ce06d21d6cb4d16561c2459a421589ba4c22053c0a704290d769bd88ce814f0bb40158cd9014d044e21684c508e9029e089837d05da00ac013819101ce100c2858567085a131423a84771b6a029a193c5a7097d044e176802b004e064403380e70e4e100c02f831b022612a428382ed00564cdc1cf8e87064e4c746958119140611141e78fbf1022233c2e485cb0a9212e4a5892e28227100c39380e700be0c6c0c8859b02250c6e07382e10d4e4d3c27a801682270c6c40583ad073e044a18dc4670635017e2cd843902a2332c32d805f0a2e137473341918aba11340c8431ba3361dda089ce7308da0ecc72d405f88720544999935e802347bc90683b700223aca013c2ed0056044c0738403004e083c2f6857d06ba017c26780fe804f009c03282ed005600b408986350616103c18d85c8881f16f45aa43b780ca172c18dc8cf1022163a172c065005a0c2c176802b08060b943bd8549047717a42e4421780ca00b4207894882270bb40158027042e100c0f2825907ae38ac0738d771b2602fc7e7802d052e0af431e86b90f0a437c82f81130635085e013821580ca00b41858626824f039c26480fe81d70eb41cf8e870ca64c74695821681d3158497e402785da00ac66c82ed0056009c11d80eb0b7a11145a58a0316aa17241e788cf102203a2075c2e1080607941ec85d72122408a013c2ed0056212c01383691ca2019c6af800f20de3c242de8b4b14062d54093896d113a25ea074d28b12e1009e6ed82ed0056009c07380670429009e20181e504b20f5c7e0905f076e03a40758e81004e4f1a1dbc403076d08562018215041e16dc99b839f0bc5029e0738403014e0af43188d1e8323039c20193110322062c21e84f596ae13d2172c3b31ce60eb41729177058519d61d6839f08d9196e1d6839f26cd11b63028e7288cf18c465a919b0d721de423684671f29194e9b39344842f330c10b46358806079412c8d8d07ae1ac46bb42ab89860aac984821322a9080e10191ee8b1f24dc4b78d4312c9142e285858f0581189e00e8e690b9617a64678fad0d7d141e1d682e10a0d178e0079345075a1caa099c4db03ca166c31384870265163e15e85e91fc218ec2ed44fb81ce100c0f2825907ae35dc0638e2b1b25116e12c83d7110501b6036845a89eb097c877444d89b64d821d9c5e30bbe1d821c2c9c90a02253219cc8cd119e3ea488d8811040e377c4a6817102da32aa015d0b10055))) (q (ReplayFast.packedGroup 6 0x2b040aa8ae682170f9c2d3836f10f606946b6915310da17dc3308929081a4a62076c0250aa20184076861118c503b60058061004a153c2a880670a920004176802b02160644076816103764a7c2828c76837730e43ef8c3481db15442a481651d7a182440e84b91f5a06c40764191949a0c8452840ed98e21acc076410b80c200942a785510002002c03385a90a920bb4015879302160584393819107fa0b841be85e7223623342e584b9085a08520c8ca3b0a0a0b020b0c5490b7a26ec61981558cbe04e61be802722bd042e03080250a9e1544000800b00ce15240b28ebd0c1244a440e84b90d423eb407681b108ca2932076ca4b1d82394a033cacd08ca2b3a012c00105da00ac01285a901da23941f282d1294a39544678fad27ce3314081806702164a7c506410b948a1f7c52141038bee38a482786230df644ca076c0250b520184000800b05da00aca5285c9119a22c407681030c22419c09c929f0d6639840858c3482730f640f18c3918e20df4495802707fa055463b825f02ce3b74461823d0e5a37e2081c0ed004a16a42e488cf1f5a2044a52806100020bb4015810318d24a7c09c4103800208fc7698a5111f631c2076c0250b5217244678fad119a3ea4a5281dd00c20bb401583f3055e413c47993651db21cb4311815f02c2034c081861120ce02e476e80ed170a30cc1e68e9b0e86150a081c72d05da1b940814139970a28ec120948d1a82394c08c870f013619bc66e827b26be34ac79641039f5a20445c28a3b006e35041398e5281db0ff411e8366804b0184000800b05da00ac01280ed02061f7c76980a71b961722081c2ed0056002c0008061004a03b40819067027218448248aeb032237d42e4419180162a5c1ec81e305da00ac46688cf11ae22c47d687dd291a1f3c38783fd05c20df4495815515de097c0c8801682070094030800100160bb4015810301da2b943ef87271da6029c3698f6d0b921dac4678f5706de18644fe40ed95a61f7c76980ed159d040e00582ed0056040c0cbc4050d661b4c7b68e6f0e961d9c9849318820727d45758df511f5009603080010016065c537800b20ce04e482483d903c6169c2e488d70fba233c7d682ed00565234387810307ce331c714887b209e0da439686a114ea0ff41708155206e0c949a380248207002c833861107b2078c2d385c9119a22c4176802b159a040c55d83fd05c20df44958155159e097c76e8191847a42f46fc815f1b01040e83381190b4e1724468880d05da00ac1f688f3020601c40a880c50992064407d419780c2123400086c300162b2c2d385c9119e3eb4408800b07ce146471493e7198a413c31186610df6277c66e840a8323039476e41038376070201bc6231f5a459c37d8fad079e394c8b388610bee19842f9400180160bb4000801d00c219240c88037138e25844de898b1532165c3cc891b129627547d4853b1b66312201bc00b0002018400e86490322169401680370206190c1f283c31d96090a081c4d729ba260c76689b280c30bb42ca802a806f00744ac82e912a100060338000801f0c5c493823118610006176802b00021654707400180160bb4015800f006e01844b0898b129626f41e683e503963ea47cb815f0206277446989af0632057c2d4874d1d0600044ea86d7067a4c82081c3e50396043c08189ae80c300dc0078249032e01845348a4f07ca3952030c8e50d8e31d4393854f1c8a52944678061186d065e005800f0492029c01b89f315a22bb447d87091c8a2ba45628197119d092601b800f0492282c2d488e511f61194637424980162b8a01bc037001e002c4ad89851d9a26d201bc00f001600dc053830f06b6092450a8a1d07ca42e4a3b435b8016029c47288fb06b62e645cb854f1c8a1c9ca5288cf00c22e121adc31729a2249425c88ad0dc61722187c00b001e00dc053830f15262a2c4f08e4529961c244678a911512065e393806186fa186201bc00f006e16a403081970492285451083c307ca164c85c8f971b52284a124c317124e1f746748a48832f16a447288fb032e11945cb419791f60c5c49287db1a02046438d8c6280c300dc007806113ee0fcc7658a4880c316a4176802b11ca0c6c47d81190e3601845cb83fd05c20df4a35831682070ff41708d6e806f002c23289ed151e0c5c4928adf0fb634b2007c037139e00dc00587cd07a2003ca3d8103032e29b4653854f1c8a529446788f518ad065e1578a6911f6132c6508c530a425292081c9f315da391439d8048801f00dc00587cd020616a40078a6d11f61194652400f80161f3401b810307e6003c0cb84651671065ea52831308de3122007c00b0f9a040c27084cb08ca16a447d838707a2002c176802b189e059475e94a52252433c40e85490d421cb46838f2320a60b8c0078196820727cc57885a711f6119457440378f9a00dc4c2800b12b62744176802b07ee135c18b891b1f5a11f499d89a8806f0f44081803704920d6c1bd8bb91442153c72294a5119e23d45c8437b8e4e0abc50e831b0232367a1adc5a906b60abc1ee8a2086b7287447d8bb0849300dc12483170c722492124c037020609241bd83f305da00ac1fb8317079a19ec72a891b0a864cec2a4851514850926176802b07ee0dec1f98e55062e0f3433d891b0a864cec2a88c4c806f040c2d480370492) (q (ReplayFast.packedGroup 6 0x4176802b004a15e412c83d724aa00b4005804900c20a640c6814f28f626b449f89b108e64e540e240918b1625d2024c02d28f62564403896312aa1cc449a402580c20004176802b003a0f5c0058049004e00b4734830b0b9623344678fa9004a1a540d385e50d6a4052012cfad005a028c01280911f2e36cc06685028093018400082ed005600741eb82590016040c016804928f6030c34a82950bca199c3378e4707be253c0a78299078635b4a6e870082070bb4015815500020bb401583d704b2031c14a866f00c20074005894f020600744da410392d624dc4bd83c121ae4f9a076cdb31351012601680ed0206053c14c804902e648bc30484bb13b9040e076895912c2258c4ab895509760f9c3ab40ed805a51ec40389c50fb226b411789db12923b0c69040cd935e07844d340a39fba2522048c9590f762582033c96301222552024c93f014626ba018d0b91b65009627b89411fba207200ec00105da00ac0128061003a0f5c12c9255004e243a012c2ed005600040328025004f1e04202905f07ae031c01380471165009e1eb8259018e054422d829512ee033400b402580ca00041eb82ed0056096492a800105da00ac6ec802705da00ac000806507ae096406382950cde009402486110e4e1b040184049804a000403282ed00560f5c12c80c7052a19bc013815511ca00c42a88a0480632394a528a450786150a012c00105da00ac1eb8065018e009c2ca80310c221c9c360802480630bb401580270b2a0b0a013c2ed0056165400580270b4a153c024842511221c241e18ac7063a4162013c2ed005600042ca806507ae096400580c7052a19bc01384e700ce2244a0e8a74804f0194176802b02aa002c4ef8a7d290e23ea012c5a9294a17242c28a3a800300043de8025003a0bb401585951369000600082ed00560c540768025003a00c429d8027046a2722013c001004a03b4018853b042e009c2a4800b003a040c0ee837d05c20bb401583fd005a51ec27383f322360ce4407891b0b96135c3c7865f048e1cb48678d0b1aae05c428f816d1262218c2488cab1285009e0058025003a03b4018853b02060bb4015859509ce009c09e410392b225442cb893480630bb40158595004a007400580310206053c09c898d136214ac82e4139804a007491789a8820707c44b1924312a900c60168807138a276c01889b881db009400e80ed0c8e0c1a076c02d061608ea018c989065626b2013c2ed00561654012802d001651ec00e85c9119a233c4948fad03e20fcc1898d0b02be1cb4372829911f2084a012c00105da00ac2de80250b2a040c2a4802713f610143ef8e6f258e1b4c2c3874b2612343c328883101d9009e00082ed0056009c0818001004a123401886110272130c1c2413980020094081803100160bb401586110272152439384c3085a06c410a8949126a179c917893e82730004012800b05da00ac2ca80310c22040c2a484e109b620c40b089d112b604e44da41619b120b841be85e71b3a4c242ed866c827325144d4810f1309049e1a9876c8063040c2de803116a904764ae854b12bd00c600082ed0056040c2a4811d0b3e0f64270865f098607f4018844908ea10bc70a8d890ddd047608e802512f6040c2a4800105da00ac32f813905da00ac00080250b2a040c4da854902c2049c4c34161824e251c08789aa824f130c32f82ed0056049c379866f27ce151c48d41278b521a8495d88fd126d047601282e482070004176802b004a040c01389fa82070004176802b004e0bb4015800b0b2a0584053802502061844273848d023a049c09e41618002009400582ed0056165408186110e4e139c27087df09b615744188f691b123d9c26b811d027a0fcc47985430c461bec221410380020bb4015819705da00ac00585950206029c012848d129e049c4eb89bf13b61e644c641278b92233c7d688cd1f520bb401583f311e64d94396815f0dca0a641e193e7198a222c2fb89ad021707742e488cd1f520fcc82788f31db24d9433086230e5e149c4338903011a2132081c02500020bb401585950016146c3ef810b1256253c0ee85a9031a172418988cf1f5a040c4df898d13620f0c6b38127198d040e2d485c9119e3eb40c6851b136a0f0c9f38cc51116040a085c4d7023a16a42e488cf10223eb43c7810b129a26fc4c683e519ba4162085c5a90b9223347d4810b26ca3b644c089b71282014412d411d89ae25444b18957126a047428c415582a2419c0628edd01ca020209ec9bf129a0f941774127a7ce0ccc32a410b8b5217244668fa926ca3b6402883f3119e20441e18cc111160da49f4893f135616fc4bf40ed8f7a26ea012c00105da00ac0128027880a1acc3698e6f0e964c2468786510cb21bc2012c2ed00561654220800105da00ac01285490a9e154407681270c22042c2d483e50786164c09e83d903c631341fe82e106fa009c06284c90cbe4244111877a827b24ac622410b8aa2153c00582ed005605840c883c30215049e07680250aa2153c2a4800105da00ac1e1813d0b5223941f28593024e29040aa8a62827b15442a7800b05da00ac09e819108ca2bbc4f881a51da62b0a0d2c3e106de21ec0d28d6d10de1c3c33788110d49064657587df15cd04f6005854f0aa21524176802b02160584093c727027a054409341618a92) (ReplayFast.packedGroup 6 0x37cc56d419183ae07342a4943c831b0fac91781731db631c20b5c31302e62e220b0d22f02e604e418941558b523234184866280bb2edc24d8ba2801f0bb4000800f071205041ec92b7016202f49088e5f00fe01720a2c3e5077e16a42e48cc1028a362c4664145877e16a42e48eff11160b3c624413d8a9648bc5c54139976a152c5dc4109972e152c5cc41039a422e7a06dd46d17390246574854b15d901be6a1820510222bc44678cec80930f940b5403787ca16a416794a1216621b44378fa910223e5c104948b00a20414050809d0262036c3fa87fc801f003c01b8049151d00de0078a19006e16a4007829b05da00040d183cf02060f9402b854901222ed4037872d071204d2048c2ed0002068c14d800f006e040c02b854907ca16a447e86d7287e0da40488bae820716a4176800125662e745cb83f311fa057468593650e5a057c1c491b3170a36cc5cc8565026903363d584a2812305146854037801e0bb400080372566024450d8a1507ca1f7c94f86d3143a284c3968f1281230bb400092b3080a0a6c0d1809100ae15241c486d31cde23b43a585db019902462d48b9702ba1f7c94f8323173100de0078a19001e0a6c1768001034600dc02b8ba905da00041c4854907ca0f3c2d486d70a96104c02f88cf0b9604f45db86df010e1fac729405f879e20447d691f31f7d015e1f283cf0b52172496f8313119e20443b18228806f003c176800125662e52007c049006e27b401b800f0092015c02f8103012237d4168409185da00041c485970796012446788111f5a522ca3180910f1e026c13c81190e1e19bc28c83290bba2b72081c05f00ae0bb400092b30b2e0f2c01b800f00922b2456992db09920e242a185c90cde233c4088fad2916518c048809b02321c3c35d405f80ae00dc007804905da00041c487df014e172446788111f5a518c04881190e1e184c06640578092003c01b82ed00024acc565805f05da00042d28ae102062b8c02b8abe80bf01242e488cf1f5a0c5c5714037801e0bb400081a303ba16a42e488cd119e3ea47d6805f006e0f34a46878f20ba1c3c959838902720f9477f8cc71f2e09b443086fd02120ccc16f8482827319bc52384c9023a29441f988f30e5a39aa08ec6b30de900de02f800f0b5217244678fad102223347d481dd05da00041e5948b28c6350c04d8119291a1e3c387866f19ba09cc77f92b307120ca430980cd023a04e41f988f3209e4d9408280368273177463040098b52172446681dd06264c4c4308051001104761e585a90b92233c4088fad0f1e337477f948b04e623347d481dd07d61dc46d9831310c231dc19985651f0d0336202929f0775017e00785a90b92233c7d688cd1f520774176800103460f34a4683170f1e017c53292b30e22293c1f28eff25be331c7cb879904da0144297405f879a16a42e488cf10223eb43c78cdd1dfe0c5c17680012566319a007c049001e27b402f800f00922b7c2cb85490a9629fc1768001010e133c32f9163215a112409c8a7880bf003c02482ed0002017c06681df15d22bac49392b30fba345456640cd8092003c02f82ed0002152c95980cd28f62b3c57686d70c425282066c2ed00024acc02481031bea1b5c565822d1501017e56f82ed00020e242a4854b019a2b82007ca03001e04742a4805f02aa16a41f281cb12520bb40008389026a1cb46858b5a82ab1654176800107120f2c2d48549034631c41f9814f80de05163968135810e1de43f5929a80df433c6ab82b51a15017e2cb82ed00020e241e585a903ba15240d1854b11fa057436b81550b2a0e2432f80870d12017c63b8c5d26ca3adc0a8815f00de04d40e9405f810e197c3448595215a040c224813918c24d9475b815f00bd04e60a892fd002d049e267825c823b0bb4000800f256610142a48597023a0e243ef929f1cde1b4c476874b0ca2176c8c98145190e30f41f28cad039504762cb82ed00024acc20281a30a96043c3ef8e6f05563172087c5a90dae05741e581dd07ca072c7cb932f08220824028814f01a6249446e87db049e218419985be801f049c09c82ed00020e240078c6307ca3b340e58ca5021e0474627400f85da00041c485490a96003c17083fd020605847668c6482c331d465383e52236072a007c5a902c23f6400783eb0ff505862d486d702ba0f2c0ee81a318ce05561f281cb1f2e4cbc208820900a21fec0a7c3cb22ce394c388826d0a5d04e60938138828b31742a58c5a82731524176800102720f9476681cb1f523e5c0af88d3027a05146508db3189d05162a58b5e827b0e24066413985da00041c4854918c6152c0668c64824f0bb49598000823b0b841dc41038eaa20a2066c4e10e9a39848298de681474d9400d8ed88123459ca4689e080cf05cc3eb405f9ffa017c125404985da000401283891ca205f40bb8d830806039c02481d7028a080a024c2ed0ae20002012ce5102fa05dc6c180e70806020c101400b98e628f2000c02b0002007400585950c9215e44fd400b80020bb40158041003a00041eb82ed005609640058061004a49542bc802d28f6012430888af0cde019c0c682991ada0f0c3c7891b124a3ea449488ad1f2e17248c78d0b024d019e016880712ae0474033404980020bb401580250af2002c12c83d724aa00b4a3d8061003a012414c8091003a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0d08191179a05ac007819117b20f541fc803b17e61d640af807722de04fc198416b801e074c5d481a1032201d4065807902d631345fa8c8706d60d620b5c1a1032201d40658b0f188a0b241de836b02d60d6464541d395fa003c0d0819100ea01e40e981f90143028462341f9832201e45f741d38342064403a80cb0a9613540e982c904a2028461d82fb06b1074e0d0819101962fcc5f18bcd0d1a33f20d0c1911f660c341ff83830afa43dc1ce82e706ad06462f68e5101ce15f42c4817d02ee24540d081f9002d05861f08c0082930f9c1e081db119a233c46b892910221f7436681f30a524cbc19a826a82830024611408fa7e628fa007c00f029205840478409230e037c87a90c3010623540a08190811f003c0a488d5192605840a4800f18c6336403a8fcb03a6023c5d481f19cba31fa047cb6f179e023c5f241d38b4a336403a83c7230e037c87a90c3010623540368fcb0e6e2fb41f181d30a1a0b3425c90d10a9210c423b41d383b6313c0148bb282c3296c0a4c00f19b201d49dc8a02801f05240e983ff001e0dfc20c410b87fe042a007c1d302c205240078c6303b62fb497780d3175234dc436886f10820e0c15941d3801e05240b0925f03a6318c03a8c97020e0dac62241078b4e4bac1ef83a503024bb445d8159023215249608107039d074e03a8c6303b6074c6518c4d176207645fa41d3992e31140e6ccfd1f3a209a0b0c00f14b5052600780090c6600940738327140a307407f80f70972026c2e58ff90d9d023e1f0836b1a39003e04780752772003a083c0830661003e92f810714ba292497583df011e01d40a48a0f001e04220a4c08f00ea27e416481098e324c1a083c08f00ea036e3ca92c4811f18cc01280e7064e023c06d81070212058407f938309724b9a06dc08f1ca205dc0be86331b06039c01280db029207340a79383102221bc4138c46839b4b14467881128a203da047c6331b06039c012808e832f002451941918b7a0e2c631418d84a20fa433e4173925233f4622416b86d615d20b0cd25029f002460f41098a961354084854b1a4a0c9c0048075004a39440738d8302be03fc25c814f0eb230020a7c00917064b3460d4149829231a40b0869d0012053c62c8b950cba30c440b8bd882c318cc632414f80ea18cc60641498012302409784d50a9616940ed814918b22e541a6923e829317144678c59172a204491f408f94ba023c2a580ff097217144668929074229820a0cb4b1a4a2d340838075027304bc05e410b82fe075487b808305ce0c7a084c12f2539041e0128e5101ce05f40bb80db96ae03da05ec54b1b8d028616493f280ab0dac48e40538b4a3192018c5a514b9003e16489f68013002417680010712003c0a585a500ea2c34018821300a615242a580550dda028202ac2ed001e052c029854904262c3401882510012169403a800102921c9c8c2946508aa08641b9805507c60efc69b905b0ab207c443784b90cde026c7d6903b1d96065a02ac0551bfa2b22050cacd13de0f341f182c92166416c765811909720974574405384260bb40078b0d006200240a585a500ea172446b87dd1a6e2b2a018c00905da003c0a58075161a00041098a8b006223c45484031a58a235c3ee828080130bb40008009071200c42a486ec80630bb4000800902820f640078b0d07de0e24189815f256e18b405880bd03220b8c299400985da003c58683ef00020e240a5803100a600242a580a111e2292c1648ecb260e2994387930a8013014c004803105da003c58683ef0296169418985c902be05cc46b88d30fba34dc618405385da0004961800980620bb40078b0d07de052c2d280010346084c029832f001215242a580a1079a292416494d3043e266472093070972299c11b8a5881430bb4007814b0a962c3400081a3079e036c176800111e2318a004c5a50b92233c46b8fad0fba34dc0048a5129060f342a18681021500262d285c9119e3eb440888cd07de0c4c0b6931301aa09441e78d4103fa02848b387110011014e176800f02962c34018821300a6152c00081a3041a0f3c478818d01b734dc7e681d280a70fbc2d283130b9205cc46b87dd1a6e30e40838a3a8063003c018828305da003c58683ef00020e240a585a50a36036c2a58053078623c42a481a30272053c50d405385da003c0a580db0062014c000851b11e2042206dc03100a60bb40078b0d00020e240a585a50b9211c446788cd05c228545ce847f11e9014e17082ed00020e24007814b0a360f447dd805319764b1409c84cb1435014e1fa83d105c22334467911b11ea2882018c2ed001e2c341f780010712052c2d2851b034600c422a925f01b6152c0848a1b07864c2c0e6805281b70fbc0b5403181b60bb40078b0d07de052c000813d02c223c42a585a50a3604245c58031176505861f785a5062617240b988d7171e2e143ee81c2827b0bb4961800081b70bb4007814b0a362c34000821301b60f0c47883ef0a3604f40b08d631721084e176925f00010836176800f029600044788296831b0634619413d8a3604f409c41fd879e06ea0f8cd3710e608320e6c91b124a3ea43ed81cc83c3528450541d387ca16a40e581bb1c75073610381bb9f521d420d3c8cd119e3ea47d68317186e36cc63a400f85da0004478800e834b233c7d68ed1032f) (q (ReplayFast.packedGroup 6 0x2f92087c1dd07ca043c5ad80d7a53e311204ec0a5023a04b4024c04907820f942d48d3705920e4443690b303e63ea4494812b023e02747cb82090f36149406b832d0a7104b608e93b9014a04b4587404983ba0764024412d85360f0436183e50b52068c9da81cb0f363ea47cb8209024314940ba4049904e0124436411d891a4ee41e086c307ca16a40ee811d17da34dc164886d10de33348598fa904fa082404e80d72746229425e411d89922d6c46e82610d661b1408e86030e0d043e1e082d9027d02961e083e50b52077486881590b92233446788111f7e07cc178826a804b280c0048121004a165c60a402583460024012854b021e052431b85a90b961b0c586812d014a0e3c24a8c00825b12e41e081a303ad043e004810f161a3974609410f834600240878b268243280c0048c1d091a1b0c1f285a9028234dc164886d199a42cc25e8fa9024204b44508f970412014406a87c4828300942a584c9091a0f0436185a903462c3408781410292172c0ebc1d7101e07cc04d808701f5075e7d48049000d05261f285a9119a233c0a48fa910223e5c3e08208804b0f041f285a9004a4342033c36b00cd05d6494805103ba1e743cd862303ae21840ba834105ba20220ebc25304aa1932003c3e50b523e5c003820882eb07741a0886105b605d203bc11100ee075c0f081eda7722ea20f0c11100ee075c9dc8c95078233a4167886f199a204425c8cef03e5001e02884bd113e1fd4401800683af00245bd80091d9a30820e9c3e50012235c3ee932f038f2bd41678b2480ef28640888a5b032e01dc0e341cd8a3a29820e3c3e503c10686005817915c62b541028a8e83232adc5438aaf040a27920bec00b13e627ac0be8d1a831b0f8c3059069153504460058111001605e40bfd3b915bd00962e488cf1f5a2044012417d8016233c7d687ee82f3002c4ef416b8b521724085c8d70fba042a088c00914e5042e1f281e113ed041e1c193fd07fa05e400b40d1a41e011204fc09f18b102869c3906c8133446480640958b361664244829080f310dc6f3403ba7160aea012ccdd0f1d003e15b8311201900360a384391bed002e00590f5230e037c8618083001e032c15f80090b7a00341c58094801b002c87a918701be430c04184070b724934007901102ee2d5c21c8045202250141158df68017009400580790076003c06582bf0ad6015461f8c55171a290c00680a0804b002c03c803b001e032c15f802525de360c186817f064e037c2f7861f2022005c0418111039e0da42a48cc6804b30fc26c8b8c8017002c00680790076003c2b58055004a026461d80a124be2e12050c07524be076c32e81071791026601d8079001a002c007856b00aa01d4a4780990b2e2e2204cc1db07922f2c5c382510592072c43090b305f24c1a012cb910b2e310a005c0790076003c15f856b00aa291400586e112350036007803b0bda161c6c1840301ce0afc728817d02ee15f4012800c80f3003c065803b013201e403a82bf14ba03441f685a703b60f2416c80a117462dc492f8b9908e613449ef84c681430fb40ed80750142042c33e825124be2f72085d25f18b903460ed8bb9191e06345fd4099a4be026403a810b19fa24b406882d907da0d7c03a800f057e00ec7d6816b03b6497c5c993db17ad05ae0b5925f290505ae92f8a468217026403a80d10076003c15f8a6124be076c5ce8c61031a2f82083c2510cf9026604c80d10ba631a2068c5a50076003c15f807900ea07341b582d907c20f0c06881db104e1a4ca3e828b10ea2e9c24c942081a3288452c8359145d01e6007832f007601e2065d2ed01c6037c80881810abe082a02acd8300a902860ed83ed0b4e0dac08381d928fa34740a4809b17ce172c07380251d65026605082d919fa24bc42d892d10221ce41f6800f0ad617b472880e7032200942c4815f02fa21e41a483690ba6075ca02811904be026404d89ff078e07b2050c32f0076003c03a8079880617b472880e7032200942c3857d02fa05dc00640558706042a006c56b01ee034400682028077002400780a10ad605ac03c8c470342032c004800f007601d4050816b0ad601e464e925f175601540ed802918c901562358a4d00aa24ca0d0c00f0ad601e40b5800900762fba03cc4c500f105ce2b58087084505ae0b5800f00120284595416b801e032c004803b014201d41e4816b034233f44968fad22ce05cc3c741a18a3611ac4968fad0f1e1e340b9c66f0e1e17f20b5c00f0ad614540658a60827f0dac34940a18b363ecc977830d02fe162406f867f0c3e185c00b901101064f4a01dc59b0bda39440128151007616240be81772186071c5ab84390bea011203cd2eb25da0e9423c403b8bda39440a8858702fa05dc148400f82d6003c01d8fcb00f2064403a90f502ee461c198813f080e16e4926891529b202846318c4506d60d6457f416b801e032c03c8c7e8143003c0c88bed00f300ec00793d900f201d47e588d502d62fbc63280a1175505ae01d90f500f201d40af9297123622c484d88c280ab1f7402a407999b200ea03bc73310dd00ee007807900762ea4649800f02d600ec0d080cb192e01dc0b9891a80ef34bc92f8c5a807705ac00780790076497c632403b82d6003c0d0803b00ee30c41ea927280ef152c03b8739243501de92f8c688077) (ReplayFast.packedGroup 6 0x6c06b856b028604fa046c05b07ca077400d808d01ae027c00480e1028a305c09681fb187e0e6c1cf802907762f9a070c05b0036035c04f80090b520efc0968c1300ce30ea02dc01b011a035c0a1809f0016002402d8ad9156a04b482e81fb224a1634561892707360e7c04d836b0fba123c0a98aa507762bb202dc0e10012002c00d80d7156204b46eb805a81c30234202800b0036035c2d2810b013e04b40fd839f0776069475f40d78282023404f815901ae03844cc8bee81c30efc24e831502a9035e00480d701c226645f640e1877e152c9628eff119e0b247d68a0881af00240d1816b077e127414d80e102e61b4c3968e7101ad05ce1f2826281c3068c070416b81c230720acc14107ca023404f800902b2321c60b81450e320e8c46f8c3f05924a7c5f34159813e068c0708c7e8283002c570800b00122ac406d8ade821f2ba406d8ab68217027c087408d811a042c005801b025a22440a1809f0ad62d0409fd05d0d06246c6b68fa906d22012088c67b1921042e00d809f001604fa046c00b28f60efc04f81a30012042c1f281410d8602345a28c9d1332417448d8fa91f2e08240ba8b20811b0efc0468159022241720acc1a301c2325a046c1a302b202345a1415981c2322a0a0c10b07ca002ca3d809f0d363dcc0a08683028b3b2c64641418d0605042e492c51912322c674809d10d9050646688d70fba33a469b8c9117d202740a2410b8016027c004810b15c24b1453e413f825a29e482e891b12522b845728ed5157d04b61c185528217233c7d6905d198a1f9455740f190de3eb45bd92971751035e5f680d71929038606d8798811b0f942d481dd258a152c26a88cd25be0d44189904f10ca014404686650bf61212068c3e71981027e00d80c500e501be2758aa08037006c09f810a8037027c0b9806f027e050400d80d30012038406893b918c50386004813f0282006c0698cc901e20384098809e81e3076c00483f31db24c4c40e8fa910223eb46a080f127062e5c9d6931f0f1d03c602f8c0a81c331c49dc8c1081a316a46058b0d02ba422204fc13f0016363c06880f1013d034609f8c67025a01bc09f81410036034c0048c092772318c0a4889901c20fac1f78b8501a22da20a4c4b90c95038609f800b1b1e5342068c0e101ca19fc80880d0825b01bc09f8c67027e002c6c781410036034c0048c092772052425c812c8293534444c83f3173901be09f806e8283292409fca03003604dc2d480d307ca082440e8fa910da04fc00486d116f504fe1f283c10b52034c1048fa910da104c1aa881c826f002c53d413189921acc3698745093d027e2e588cf1022027a096c64b18c5048616c93231b650446341891b013a150a085c79718b1041ea0d94d3054e340a052c0091825028e0af87d680b72a3c5508029157d006e65c801a804b157c088401b8036319c012805b0036041c052402581461234012805b00360294085812118cd042e2d485c9119e20440048b7716d21b3ca4a83ef00464c4c18980d50041009600d8c67014a016c00d8025020f2e542d4849718b1009601280a382160292012c0a500b616a400d85c9119e204401280a31736350c62f40a3804a016c2d4801b00120de45c985af16ed009605180a500b616a42e488cf1022006c0128009025a303c5cd86cf292a026c08c86e7020d04b605180a500b616a42e488cf1022006c012800902422ddc3679495013604640b780d1170904861bc805a820f069c068c1510e9e041c041843901a20032051c01b00b60a6c05280a30b5217240048cc9119e20446a08fbf00463eb44668c09023e0c5c09040a38b5217244678811119a3ea40048c0f18fa1b3ca4a812b023e028a090cb9d02073ea405140a580362922037c00b1595016e0058acb0037016c5d6802500de006c02d8a5f0a422fc472e8c8280b70294037802500b604842908102812b021c262842d08ee1e0426d85b526a60444224813703d20252090cecd014900de0e68a288037006c0908037175a165c5a34121806e01bc085c521004900de52f801b814a009427380370216006c081c3c10b52040c46688cf11ae3ea440887dd1f2e3e64990811d82be047200dc29b07ca16a40d1801a821716a40908a1702163482090c5a919d221d44568d2114a500de03780250a42048200dc037059e33a4859886d10de04ac08f8fa910223e5c104801b289d0486052805b9432016c6744111810e10b4262935308ee112480840a583420094037852102f101be052802500de16a42e488d70fba233c40883e50626057c96f84e7034604441de816b19823e6408ec369023207d2037c00b001206440be811d152a2b6c0378d43102221bc467882719762b1483c8aec823b002c08e8a8d09761a642e6411d82fa0814087c00b15a90296012810f0b52123427385c9023a04840b580a51605048600481d3170104762d485c911ae1f74467881107ca0c4c96f81a319d204440b58f99289e04ac0458020822301440048e891f32513c01181050262022c3ff410f804a05e42b4851480ef002c5474025804a01dc631409d9f5224a4134936480ef0094524800927723022012c11100ee280c01281ed009300245bd4025940600949dc80a5013a043c02483c10d860f942d481a31686350c4078fa912523e5c10481210f35043e08781f10b2e))) (q (ReplayFast.packedGroup 6 0x11ec3b78df6801b020c08084b90032001c03b82ed03ca003c039800d00fa0f8c06185cb0b4a02569dc8c9280fb025446780c310220f849c18bce80e7003c25c800700ee0f1c0d1807300fa0b340518f431e923b842d2923280fb01f404ac5cb0b4a2fba03ec00f078e233c0528fad27760d1a039c00f000e01dc1e3818f00fa02940844055800e0154063807280ab0124007800700aa0bb403b8acb0782026202ac049001e001c02a8095078e2b2c04cd487154213ac572851d1a0638e456d409581322c3202ac00700ee021c2b88055017e049c06580950b0604641b48c63015630c2093c0bf0ae20154007800700ee0f1c35e81db024e051462f8c61185e3174351879f0e723e2414f829d1f223be439f8f84828b31a40078145125a3eb46be412797c22f5c5ef819f028903de1088c64817f15c402a8087001e001c03b83c7291e029408485a7064e2fcc64f8095059a1d6a052c00f119e235c40887dd1f32104408c83690a590126003857b00920e24026c0a5261501260038049009a003c05f8087007a15c432f8769099e211469e83a90836247c9bb8a7714ea0da444240ef87c6030a05fd2a907061d3c28490cb0b0e1aac22c80a5810e00f425381268093012400382ed00ee29ea024c0070dd603bc0528acb000e021c01e85710cbe133c08080f7017e01220a2cc651daa30c2052c00f000e523c043803d26ee051455883c1014a3cbc2084145801e001c03b80c31ad2042600780070b96172425c854901fe040406f809b017e430ca13947c81ef03fc08080df01c602fc861859081df15c402a8a7a819b358488740c3878e233c9d988d6816f01741b18312813301dc55b8aad01de2ae204ac181039d023e1f181c4801f001c50180c3001e361c29e404d8c56461c87a80e301be1a3c0bb90c3251e0892024c43b1c2a177c2f090c080831a447a68129018e46aa007d25f000e003c05b8cdb1f3601040248b3d0b5230242d78c5880932ab45688ac91b1e16ba020c00f000e030c7cd90170a6e336c6c38041009a30845f880490061013602680950976506c069808e812b0f945f182cd021231fa026c5a90936304a020c00f000e405c66d80b71b0e010455b810f15d22bb438c83a301ed010600380c307b607dc08c8f9b202e14dc66d80b71b0e010404a8dbd000e405c04c4041961a36f4557400f801e2922018c3e50b5207741de941b29a6172c14f88cf11ae1f547d687dd239a0bcc990400f94be010400785a9077a013401880cd037e028a066c5af144d00c6026803109720f941de8a29059a070c77f930710de152438c8fad0472296a018c5a9077a00c2026c5a9077a001c02681bf2836172c06988d70fba4c844138369016616bc51e404d800e0f942d480c7009a12e4043809f1d5d013600385a9077a506c2e580d311ae1f74990882706d202cc4fe4031814627e2007c041077a013405489ed230e43d446a84071f96037c0bb90c30062003c0df80a329ba289a007c08301c6001c94781e505da003400740a9815228a2026c007066e27b2020ca5f028a01042d48824808301045194043878616a425180cd09fe402a020c14500822c3408582cd07ca013452984b900864c1c09685710cde1c3c6d88220815302a45304041800e01040138a008083001c02085a914c228fc1e187a6828b001c03b89ec81ef186c624409995464a5c38c80bd12422a9442a861b1dda2a6a04aca9f15ae02f416693f315b2186c55e408f810e03da022c56b0129003e0038f9b00ee0cdc0478a5e801b15ac0a38439001a011404c800f0509023e51482cd011e296a0a1c7ad091503a632f80e882831ecc1bb413f8b36171a09bc7b109a104b63de8d6682531bac3394111817e116a085c51b035102260d1808881fb1ef49f340f18bbe1e0a070c267000d00760d1801c80570bb4015400185da000206bc2ed029502ee05d8468802b068c00a406583460192068c1a302d102c61f18d62815f0f0475a40ad879204a2051c7bf0a19027e3dc90b8811b1edc4454003815e000c0564077866e01d2033c3c7025e01762d4835d0b91016e50289fd05b20f1494b891b10c209444fc4007a4be001a024c4b90201001e0038b34807b197c34b401b87e64c4c2928d56800f006c00380090092016c043803d0c3601745c580f1104d01763f18af680b700240038b7a80930f0c00d805b0b52001c04f80490ae2021c03b806700ba2ec4267871907462e340c1810080ef021c0a18535039e0da405140678786016c2d480070092019c043857107ca01dc1c181d502be0c4c2a58afe80ef036c5c5405b80ee001e003805b003604dc1f285a90aca4174341808d0cc6246c6b684b91f520da47cb820902be034c0ea80fd00fe0662052c36b14e9002e2d380d0800f016c00d803d013e002c02d8ad507ca077405280070b6a02c47658c8925521f7c61e802917c902c62da83e501624aa43ef871911be0e8c1648bca81630f947658b46800f027c02d800b15aa02940588b430d86159428d83bf0346197c5a492970fce246c68690d71f52001a058c09f00b6002c56a80a50d363dcc08880870aca16a41df80b10fae4c847ab886d070624a43a08ffd18760d0c36640b186d20dac0c38c3a807b050c2af8d5d224a00f4058817b041502361f2905d027e24942a488ad05a1016e046805b07ca) (q (ReplayFast.packedGroup 6 0x1f636a84a280ef036c02085a5001e00344ee89d507ce030c29082d080e725144e883e7276a1e844cb406d81ce1802020c03b00ae0104036801d001e04c458682ad14e501b601d8057008200742a7800f0b4a17244668fa900da21440398aad1a463042036c03b00ae01042a785a50b92233c7d68811119a3ea400e800f0992146c039807714722ae447d83cf1a82459c7298d590dd6309c04d870f0cde034c5c18cf901f609ec03640778076015c020854f0b4a17244678fad1022007400784c9009e0abc55689e5162a2aac47d8d4122ce394c9e78ab30e1e19bc5438cf919ba09ec6948f7e80e7153c2d285c9119a3ea400e947714e50106007805700ea00ec2a785a50b92233c40880e70992344c02b800f00ea012c020819680db34a406e40578076153c00784c90b4a146c00682ed0792015c03680c5247a0dd42e488cf11ae3eb43ee878f0f1a19bc15890f902621bac9548d29071a066c03984931e4a0bf4794407386e23354a09841480db01b41e4803b0a9e16942e488cf1f5a1e3438788d1101a15bc176800f02523d4c7a0811905fa17044ef406d879200ec2a785a50b92233c7d6878d0e1e1e3c337805705da003c31586590252369a02bc03b0a9a153c00785a50a36172446b87dd00da214402b807318d2335454140738a3600ec2a7854d0b4a172446b87dd00da015c0078851055e211c5654057801e1324006804b00aa015c4238d7307c62fda036c3c90076153c2d285c9119e3eb43c7866f001e13240368d171ed901b601d856f141a00ec2a785a50b92235c3ee856f00d3211c524405f810a06b202bc00f10a213240068c6300ab1c0c1cd889b018a1c82029c1db125a24a42744051801a24da026ce1105d60362025c0e70db9012600689b4808f00344c240458012267a01ec00f0e060e7c1cd889b0232031428d800d017a00f4877820f01f20ebc0199338807b0a8c4e5403b801a25c2018c3bd0a39009e09b89d0804b233c46b87dd004a009c4df80ef1299009e1e48945007626d2012c8d70fba233c1e48993127600ec4ce4023801a256a010c5b90f51006608c80bd1395005e9e7890a801f00340328970801b497c002cb35001a0f942d4800f000e001400b80c700423ab401380550972014c00c881d1f5221b4466907d0b921524022938b00be027c6124019880a09641f285a91f2e08240af80d300324a4a010c0e1001e00340028017091a001c01084b9018e0f941e085a900a6009401180870ae202bc07d80b701a6082440e8fa910da104c58682cd2716017c6b08c24804b0034070800f000a005c2468149004316a40104017800e005c75680690b52003c2e588cd119e235c7d488110fba3e5c7cc907d02be04641b48048803303ec03f83612419005e1f2800f002e12e40298571009a114458682cd16a1005e2d485cb119a3ea400b80d7050636cc59540178b52003c2e581a300a200c458e4005801a0f9400785a90402001c0d185bd004a012c14d8019018e010401e84b900a6021c2b880af01f6034c104881d10223e6408c8049000a057404f938b18490016063808701f60394023815104b20f5c08891ab051e005c0bd8005022a16ec25092f0807b16a402885ca8033001c0258259004a00341f285a9001e021c057836900ae172c034803d0032001c0258087001a15c400783e5015e0da42d480570b96009425c80690ed2032401e91fb0b7a07ac2d0865f026a1fac31f904b27ce0124337815b076a1bcc1498511089501a65a884bb1681015e46688cf1f5220447cb8f9902be04640244051919e20447cc88cd1f523e5c7d683e5078216a4061916700a213c40dd4055801e16a42e588d70fba41f41b488cf10223e6408c88cd1f523e5c0af829b034607442a4805187ca030c02b404b804a012c0064023810e031c348865f0ed203ec37980692322146c06b86ea8043506c2e588cd119e3ea44088f97289e3e6404580230041012e025851b01ae0142025c3e5001e0f0402584b900a6021c2b880b700a2035c2a58b4a80a32c7400793b91695012e00783c10b52001c0d1941b0b9623344678fa910223e5ca278f9900a2022c0828023118a2c340838c9d1a961d246114049810e4442012c04900da012c0a88024809701b4024800d00aa2d4402584b900aa014c14d851b0ad6139c1f2800f078203840d180870cbe02dc2aa88b9117e229c42487e911de0b4c03d864f1dc901b60068049001e0f9404380af0a36035c76f8b1d06d62caa02ac04b0976010c642405387ca003c1e085a906d2505c96c947c809300340038049163a2d345a983d70e4e498c9178b2a809315ac1f2800f0782021c0578369016e2d345a9809d0091012e2d4800f0b96233446788d71f5220443ee8f971f32047483e4049901e246c9c48f98801b001c006833714f501162cd80c710223eb47ee9403072a0a245ae822680330f5c6c69282801b012402a800d1596003c00c804b0b4a029c06b804502fe2ac2025c0070032003c1e08aa107c615c4025805315620b341c480cc80a715c40078007156e023c28a810b0121012e9dc851515bd006600c888f1b862a8200cc00f07822a845718481014500360038077230e43d446a84071f963a5c06f80e300da05dc861928f010604040068053097243d4861806d003203dc0258c62803315c48089405086a) (ReplayFast.packedGroup 6 0x249c18b8baa811301e40388cd90022003c7da80a710a2023c0d580891c8a17245348521194102260088079001e214446788111aa6280a03ccfb50022003c428800d139a01e425c894501b616b44e540798022003400780711f6a273403c885119b2024405380090b9623344678fa910223eb46d983c901b61e3c33d893912fe261c9c5902507021e2c7c040798022003c428800d00e2023c03c894a808b00440224071802201c40d180890056214404f8075161a28cc7da8c1f0022022404782ad2996391455b8ab3119e20447d68d011a82459c72983170232026c387866f150e4de4a54409f802201c40448851013e028c7da8a5c81470044038808910a2068c01581251f6a028c90290f50afe3c22051cfb5002201c46a98819124e394c3378811119e027c0d1802b0112023c64d8fd91f6a00440538bab0b96031ca5484b9050d027e0088071011221440d1808f07f61e0428d856f0a9a027c2dc920520da38143348e790b36281204fc07100223914047807100220224428856f013e153c4678fad062e028c4f18a0f294a4f3c51140a3802215bc15689de813f004451682ad13e501c60388970813306c44a44071a4ea01c49ec809d0022001c00484d300e201d404c8019128a076c04f8fb51311027e0088019062e094448d9241139a4bd44d440998022001c04780191f6a276204bc011012d01c67da8011000e0024048809d008e094404c83cd139a4a9c038899e813300440038009133e023c0088007128a024404e83cf1f6a27340238251013201c42778381013d011e0088046813f07744e7867b059609bc7c54099813a3ed467285090e5a026204ec011000e265a04cc011000e25141e38091139a03b4038881d072e09449c5928112fd01c61f780711351025e428800e81230044003895a811f48f4008808f0a62003a047c08f1f6a04f400880a7008207fc04b408f80221c2c0034087996e01d203fc8110d9d01c60ee812080a30fe4421402d824a04bc4b940118022021c58c4011830a497c00080870e0a061491b818500a2497c0168851010e01fc4fd8125000204a4264808f0022170c2a880911a8e13cc2168f5880230614210836900a2497c0168851010e01fc4fd8d53102620344078fa9024a132476b81c100e203fc08080d3016a0304a538af302ca0042048c051030a497c016885109920004094808700fe27ec092808f1e023d2c0ab827704ea136c2ae859b1ec23bac34393e30956030428790c9255e4dca047c0011e6a170c79b8efd0aba055a028c08700a207ba043c051030a3ed40488087030a023c42883fb1f6a0144298841f014e48dc04bcc1f140e29fc59682a112e902463dc8b5e811f021c0c2923d01a206147da80511399021e92f818480c301844da8c31163e318a030c957153a2a2c5668abb04a21544056405180c22c643dc809700a210140308087083e3082028c097010e0144030808f01221ee403cccd905da146c04c83810a124aa43a7925105ea1ad42c3857d073a31b4864809d013e4e1c9ce80790a2d027e5a5854b09f21c3c38686570eed02666248099139d027606889ce811f1ee4047409780c22c6404b8087012201840289205279e0e0428492a90e9e15f42c480a5161a00ac2d2809d013e028c374854f01a2059c1f782071c06207425c8b7b1022245c25940a58f72014403080870122025c0529205279e1d3c28483810dd24aa42c489cf01a202ac4e98bf08157354c40988ab0b4a153c58984b908c63aec57440a58f72297a04bc097012200ac030855681471ee455b409f8f72268a04ec7b9146d025e048806100a2027404b809100c201443dc8a0b12f2274c540409781220184028887d21ea1cb40af8097013b1ee45e9899b145a02662a780f2812f1ee462483e9141606dc4bc4091a4be021a045c7190115023e030805114bd022e2a584f8810f383c030c18524be018404387af16a5021e043870b0309021e18a84cf011616f428d8185246e497c0288087011e024404b8b0913a62c5a04bc54f01e62c72048c54f14ea03cc539408f83b6253c076881d13520fac4b3896527fe25a2043d23701e20fec3c0925f0b7221f4836862b0a62461c87a90610842025c2bf8765010e3a9c73c860d2781022e0288a02810f1bd437c86ab035d01fe3d78a0c80a3014403f8851088101fe028801513f6497c028844080c7197c26480c5035a10b42b3906b0226018c41e915a80a31ef491e8b34806f006403a83bd007215bc2d280368073010400c80750ade297a00cc00d003201d44cf800f09f6002200cc00f001a009c01c82ff0032226a01cc02719b2014401c8139007b00344e54039801e166c01384070b721e04020851b001a1bfc9028027804e003c262803c804f009c1e482ed00821694007800d00a2076c09c807f01ce17b47288587010e012400b8039011602444c2808f13510246007800d13ae159c9a8408fa4860c5a045c00f098a01b2043ce5102be039c20189bd13ba275404189af05b20fb467e8739069624b4119861d0fa9020e00b85ed0b1215f47288151061a49440c49339073e2d5c21c880b1fd212d203fc02700a2076c1e48041001e003403f89b513a2265c2b9892d1f5a0c5c3c789850cde0f4c9e780c7052a26a4127879e80ff010403bc00d139d009e2d2800d128a01dc4e880270366)))) (q (q (ReplayFast.packedGroup 6 0x7742d4802111ca00a451b83c3055a0ae46148c490e9a00d42008c250aa23a84663812d25be0c4c4568369053e057c16b83988053004400f8007161a00340158021002223940038a33059a00440078007025a0ab42a88c1f006a3072010c011001a267a00fc00700120044006802b1811001e00f80110042019409880110042019400f81a3000e0bb4004878100520794203906d1962481443e90f50d561bac0264029807e008400880290ade239474283e1031900a600880210356007c0038dd7007e019417680570dd629748348163148228ac0148a1a807f007c008802100ca04c4008802100ca007c0d182ed00121bac0558cb125a241a40b18060803f00440108065007e15bc6a98819124e011c1b888e51d0a38cc1c99375043206ac729866f04ee01dc0a8801f29522a545db80711765007e00880211c660dc4742839326ea354c40c89271ca609dc092881310aa0c1438985ff102221bc41388e50ade1e4c36486db0ce229ec07384a902be06e400f83b1043a208c41589090f860d942ec94bb0c5d01de01f80210022011c74288e507c623649028aa0808f008401f80110ade011c0048cb118c9011e010803f1aa6203c7d480110ade00840048acb18ca3af48348c30807f00440108065000e011c1b880770112039c0a884a902be06ac01f8a65014201c4534854f1c8a1c2446788d118923eb440684fd03124ce407e81bd16ae10e4337828c807f004401080650112054403b8047000e027401f8a5d00e300841b8801100ca157426d8070807f01dc044809d0142011c010837104ae039c0088065000e391438488cf1f5a03f43378a19007e28fa04ec011004206ac0038a5a8113001c03b8cb114ba011c0108007002216942a78195145101de03b800713d901de0038047077a00841b880110356296c2d48cd505721f5c0af80a280af00442d28cd50a9e06544f1403f817612a4063933908724d7c01f829280430044010801900ae32c44e640578012004400240478012001c5244021802200344ad8011004216a402393b9118a0b442a48011001e003428a89ca808f00440068007128900860048048800f0044007800700c6004402381ab0042003c003813100ae0dd42cf80c5016e1d340428ade808f0044007800700ae003403b802100220034007800706ea04c417686eb008e257404489530e320b24a15404780420044006800f000e0dd402b82ed0992167c06285a907ca27343a6906925a226a41cd836b1e7a35b46638013203219bc2f840078022003c01080070356011c2dc82ff0bda3e6c5f683e304c5011e01080070022003c06282ed008e00d404e80a7017a02b2053c0a706e2004400780c5077a182c6b98cc710de15247d6878d0e1e107204ec0110042001c1b88cd5016a391446b87dd0aee1052023c011000e06ac010804715be004400381ab0042003c2cf80c519261d34042c371077a00442d483e526421f5c2158cc710ea057c3378549115a4b8434285ca808f00440d5837105da335405a80af021d001e008800f001a008400480070b720bfc2f68f9b013a0f8c22e84b10e32237a003c011001e0034003804700ef00d44e64047800e0044007859f018a00340108781008e05443128091139a16a41f285b50e9a12c494b891b124a3ea445682071bba0b442e5815f01a6152425c92e101f6079c0424047939e256c00883e513961c6498382cd132d001e008800f001a0084176800700ee02f404883e50866011a05ec0c507b634443358d4480ef008403b8059013a17e40234077802201da003c01101b6003c2cf800d004225743128006816f0dc41de8011014e182c6608551192502d62d283bd002201941b8854f1c8a392c0678cc7119e04641c988531f5a0c0c3c78219279502be12b8a90800f00440038cd507ca12c2010c011001e008405780358e9a16d40f1878109b640bc2ae853f090e12244758035202618eca188f3c80c30f7c03040af80120296008854100910086008800f001a02942dc84070bda43d48c3924d1f360dd444d810d033a00842778264814b02ac05240ad898a09fa055c0110012015c63240a5801202946328009002200344da8e45119e3eb40558317167902ae0048af8814b002463280090022003c06283c907b6012472288cf1f5a1e3c3378fd100222b2c1568bd88093004402440a3947e29742da875f275d01e606284b901d6122403c8ae0811f03ac244807881130044003895080f34d4c2ad842d094a02143e4901280e307942da8781205e04cca58900d02321c3c20b405980223e6c007400980e249ac0088009001e21440068fb500f20114044809f1c8a023c46780591421027e008814e811f00440388cd9001e3ed4053800d00f2002402288fb079e022435b854f1c8a233c4088fad1a823efc18b878f0f1a026c08c8a8716fa19bc387935f02de343c21b8b750ca21fdc2f5408980e23364008800f1f6a029c428808f156e28dc6148b071caa23ec2a783eb184a0174601859b0232494495485090e9e0e041ce85870d6a4e1c05140799f6a0044007885100f202241e481ab013e0d147da8011001e21440388cd9001a023c46688cf1f523eb418b878f0f1a13b450d866f0e1e3af42cd8d0f142649447d182f525521d3c1c0839d047a42ec2c380a38fee1ddc3038d9c813f00442b78d531032) (q (ReplayFast.packedGroup 6 0x3a841f88c631d0a296a017c8cf11ae20443ee8d5300d100b60118005003600540d180030062008c002801b002a068c01485a7000601d400880410e06226c34f839b005a3a8464993ed006603a2016c01111ae1f7442385408047001400d80150052000c03a8011004600b401780351aa6203c4948d510a0a326a01ac5a70b0224b44988fad115a001400a80110b9612e41e48460805f006c00180290022153c0a08038805b001435e801b034600a42d3800300ea0bb40088157006a354c09288111e0a233c35187168047008c002801b004b214400a4023803600a40018075004600942c089330fba01a2012c3f10022354c742880f19a63aaa011c0050d7a006c00a81a300520fc4001807500223e6c7bb86a319a62eb40d582c901ea098c25c803e8037006c017802907e2000c03a82ed0022008c00780250dd648dc1228f511e8e2594152893700a63aa2012c00300ea0f240088029005e008c012800f0b4e1e844a2892d126220447d688ad0d9e52543c6878f0b96172404d81190e1e19bc25c8790804b008c00d802f00520fc4001807505da00440ab800f004a1bac91b8dd71e122594016805a804b00443d0892d1f5a4a5c4e5401b805e00a40018075000a00440248023003600946768549006e009c022894503b627344c284db260a07644d440458022000c03a800500e60bb43754037802200a4002802f000601d4024802300e6006c17686eb006d00be04b8029000601d4008800d001e3e6c01784c9136a00dc01fc3ab00a900de4e589850e320b24800402f80221e844da845d067500a6014802f0022000c03a803f0356001400a81a305da325c2cd8037000e0494815870f008a18540284037800601d401f802f000a00442b78a60805300bc00180750792004401f81ab000a0054035803700de132401483e30b3a3a144378a6b0aba1d72037c00300ea00fc008800500520f8c74280a914d900de03a8005002215bc01b8a5080d700140088c710b9e299a017c005007e0054428802e80630eac2648054805f00bc002803f002a000c03a80110052167443a88ad1c8a0eac64e402f8022000c03a803f035600ae0028c9680470044006401b8022003a001cb0d00060044006802b1562000c008800d005600c458a802f0046003c00d84c913da00446a980579032249c230401b8062008c00d83f100060014008806f1d5224b473f89ec8063000c008800d00562ac4008800f018a025c017802300360fc42d38003000a0f2456583710856454c3378eb100dd00be0118003002200340158ab1002235fa011c0030022008a00dc00900072c342d48011001a00ac007802f0036000c15788fb0062015c2828c1e80af00bc00d8003002216a447d8031079e003c092852100b900c60f58011001a00ac0ab8c1d1aa6049440781c91e15000e008800d0056003c4cf93b91396000c02085051399000e008800f001a267c9dc89cb0b360f3c24680050ae6273c4968d4d00060b547d684b9204e07ac008800f001a27643e585490131006e008802f001a00ac02b8031003601ac00882af14ba003c26480050aba10b432f92e5154d01ae008800d005600bc02b803100360044031800e8037004400d8a33008706ac52d401b80220abc0078097018a167c0218c1d1812154400d40438b5200441e481ab1926318c15c80850eaa3112018c011005e015c157800d0056003c0358043006228cc0238c1e806300bc008800d0056015c0358043055e003c1e4803114be160452e8d4d125a1574272403180220abc2d4800d0056003c04b804700623192035c0110aa206ac0a08c208087004452d8c95012e010c6314057802216a4006802b001e25144cf8097018a167c1e489b51a1a02c402b878d0f1e4a5c2a484c900821c3c33789cb139a3ebc158903b21f204ec21b8487027e113c47540658a9208e2017c5a900220034015800f000a00bc1e7803f11f601846a988111032233c49385cb0baa325a017c005005e2982030c005184500d652f803514b500c664d8031183d015e4e78031133d00d62a88140805f0044006802b006a00bc008800f009b0114023c0c5098a023a022c005193900be008800d00560014017803f184600442d48005012621d44568ea1192d00fe008800d000a274201ac005005e308c008800d000a33544e8402f812e00a60028c68803f0494784401b878602c2004c00515c9001e0028a608007004415780db07920fbc2d481dd1aca1a8c0a18d4d028224b44978931125244a467985250a46147c7d6817102da006c33b86710db2218c3c680d5090a213438984e30fd21fcc3e8887f10ce000c213889705521f5403d82f905ee00ba002c011000a001c0048087003d00260038ab10052004400f8041001e003400380090b521bac866899f0572307c8348c00803f004400f800580120014000401f800e30840148007008e007c0b0873c803f007c0148007007e011c008800d008a00d40738193013e39144678fad062e2dea01acab107ca3b2c01a4047803e011c20280e70952096415e806b23de039c1a780b2808f00440068007007e00a44cf8ab100222394519403f803e001c01f8cd9156100fe0038011001e3e6c01483e50e7900d6008897d11ca2842014c0070012302200fc00700220034015807515620044006802b001e001c586801f07c6) (ReplayFast.packedGroup 6 0x145400a80070022354c40c89271ca619bc42280070022003c00585490a2a006c003800b00224ee46a9801d005638d440c89271ca619bc092800f0006318c6af802d03be0c6c64a401d8a9e004404a401b800e0044007800b0a92145400ac00700224ee401e40078016008c2a8854f0a92005400383c90022003c0048003098a10b411c891b124e1f744238031267a006c52487230e3a0fdc6af85db277e27b200dc447293100560048a5a802700442a780188017000c008800b002600942d3801503b60f1c2e488cd119e20446a9801b003a0fb416c904f10c21a84127880b00650076008800d000a25540138d5f1359006e2d380110b92233c40893831aa63eb4007800d000a00bc9c58027113a26dc1d389b8802b00942d380130016004400780090006006c014801507da013c0188d5f0792150c2e4904f0cde233c350802d1f5a530c276401b802200340058025002600d42d383ed003a0db401c80030806013c01b80e7262200241e4800f0b92233c00d8fad0b36136c2ae801f0f1900e60048011198e27a201bc0090022331c526401d8012004400e8940806b169c004801114760f9c00ec01d198d00c60048a5c804b00440018005000e00946a98811119e17242d185ed290d00960098011001a000c0028963004e357c4ed40138016004c018802500620fcc2d48011001a0024001893f0b92413c98983c9119a023435080d3068225041279244806316a4001829b00220f1c02e85c90256047c46688cf020601fa012c0110012529451f40138b52002c008800f001a00240028013078e019c02e85c9024a233c4eb80250b3622044ed4013800a004469f400b8022004c2d3800b0b9248dc01840338022003c00185430cde00b404840318022000c14d88cd119e204436794950256047c0818d53001a001401780271a1209344dc402f849a255a005d237001500b60638fee8053004400680090006001449a80271abe2522005c0110026003400540238022003401140138022000c0028007078e004c0148011001e166c0068003000a00944ed8d09290e045c2e44025802200340018005008232ec00c89dd119e258c4088fad118a1b3c7298fd9137e026c3378fef1319004e00383c70022003c0068003002600940928cfb00ba12e4036802c8053354c092881100ba233c2e484451a122b92012c011001a00144eb89db00ce34244b140238012251200ac009147d002e0058014800f0024003401d86e209c2005c3bd001200440058371126d00560048a4880270014008856f0116275a004c005004600540098063000a008c00a801d0012004c014854f004a00bc1f3805900623b2c0238c288063011c5bf402f808e30aa009c009004600740098029804a00140118015012e002400e801100b2433401784c900520f9c82786a11d82150a017c097004600740048059219a009400880290b4e0f9c0e39058804b025c01240298012008c00e8060804b008c00e80091811004e2a88c1c8013001401180150006004c025802f002600a401283bd00460dc40028015002213246fa800907ce211c4378fad00ca331a017c0030046004c3618025077a0dc414d8011005e169c1f3884722a621b443789291f5a4a643118d6d096e4732017c005002206ac64b402d800a00440d58aea802700a4011802506e2102400280150022004c016802f0b4e211c43a88ad0062146c03c85ca80630094011802f108e21d44568011000a00542048371002600b401480111c8a2b82017c011000a008c00a802508120dc40098009005b0c0444d930d1ead00260148008802700a401280230006004401685a7108e21d44568ea10026357c56f40138022009401685a700460dc41de91530d42007400280150346000c017840301ce083c381889b1eae04341cf8013058e0672017c011004600b42d38025108e21d44568ea110de3eb40148ae7016a077a016c023004a0dc40028015005a32947cd8257176900b60118011035500a60088023004a0dc41de932110da24a42d48005002a167c01692990e5a03140428011004a008c1de85a9057233546238005004600540628011004a0dc41de932110da24a42d4802d25321cb48a986a107ca00a4001941701a602e43eb815f0e8e0b12016c0290022008c0128cd5000a013400a4029800a008c00a80c5002200941b883bd264221b449485a900524a643968875115a3a841f2941701a61f5c0af8cd50b3e324c01685490e824b8426284af08a603e2016c011077a4c8443a88ad0b521722014c011004616a40128371077a4c8443a88ad1d420ae466a8005002a167c6288ca30eaa03140424025812e009401180110356001400a806318c500960118005002a031405280ad000a008c00a80c5000605442cf843f029a02048094023802200ea00fc70f0a25000e0018b0c8037004446788d710221f746a988470356292a001c0050036005400180750052008c01284c9003e00440168d53078e015a016c00300ea00a400d8023005a00940028015003e00440208a5d00a21b2c0c580df00bd007e2d38011005e3a840d182ed02ae004400f8a5a805f004446788111aa6010a012c01b005a0014012402d8046001400d80150052000c03a8011005a13240178031077a211c2d9886e806300bc0028015002201046328505149100be00885a7005e))) (q (ReplayFast.packedGroup 3 0xb45be808316e90066008800d0032268200ac00b0b4e00241e7801f0022003c0038003003a008c00a8c0f184a06d42cd86a11aee2e0400d8c291a122204601886f0435005600e800b0b4e00241e7801100420052012c007183d008e008833e803f001c558801d0016007c0048011000e000c9cb8c21002200242d388fb079e003c003800305360c6c16a81190246046c6a081030136233448d85c90b960c5c2a484b9271e2df2010c1b300fa06d200fc007003a2ac40048011000e2394604401d800e008200dc0110a9e391428c8355119d00560038c08801300240038a328017001461180078022002c2a4800f000e) (q (ReplayFast.packedGroup 2 0xc00785050022002400585a7003a23ec0038c1c8007004400180410049000e0048011001e001c0018005003e0f3c00585a7002a357c00c802300263094614804f0106300a009c003003e005400b8d5f000e027c004800b0b4e0f3c003801f000600546af80190046004400780050026013c2a1866f0cf6) (ReplayFast.packedGroup 1 0x3000a174400040058ada0002001c4cd00032d3c0088003001a0002001c0110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40603 : (runProg 6 (evenMask 217) (s40603,get4 s40603 0) p40603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h72 h80 h84 h88 h100 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s40603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R (R Z5079 u20 20) u84 84),Z724,Z724⟩,⟨(R u93 Z1592 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),Z6414,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3637,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1119,(R (R Z5204 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1871,(R (R Z5790 u39 39) u103 103),Z1871,Z1871⟩,⟨(R u62 Z2752 62),Z6578,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3825,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1327,(R (R Z5321 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨(R u49 Z2908 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z545,Z4955,Z545,Z545⟩,⟨(R u124 Z1446 124),Z5439,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z6228,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7521 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z5101,Z926,Z926⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5628 u39 39) u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6452 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,Z3690,Z264,Z264⟩,⟨Z1152,(R (R Z5227 u39 39) u103 103),Z1152,Z1152⟩,⟨Z1956,Z5839,Z1956,Z1956⟩,⟨Z2787,Z6616,Z2787,Z2787⟩⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,⟨Z1353,(R (R Z5346 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2197,Z6094,Z2197,Z2197⟩,⟨Z2982,(R (R Z7305 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z564,Z4985,Z564,Z564⟩,⟨(R u93 Z1487 93),Z5474,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u126 126),Z6284,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,Z5131,Z981,Z981⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z5676,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6492 u88 88) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3733,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1197 u88 88),Z5251,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u100 Z2067 100),(R Z5984 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2839 u103 103),Z6666,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z497,Z4910,Z497,Z497⟩,⟨Z1376,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1376,Z1376⟩,⟨Z2237,Z6142,Z2237,Z2237⟩,⟨(R Z3023 u60 60),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5021 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1503 29),Z5512,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2443,(R (R Z6326 u16 16) u80 80),Z2443,Z2443⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1855 100),Z5724,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2682 49),Z6542,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3773,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1281 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2857,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z513,Z4933,Z513,Z513⟩,⟨Z1409,(R (R Z5407 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6190,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3051,(R (R Z7463 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5058,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),Z5541,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6358,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3430,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z748 u16 16),(R (R Z5083 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R (R Z5600 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6424,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3644,Z194,Z194⟩,⟨Z1139,Z5210,Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z5798,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z6588,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z420 1),Z3850,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,(R (R Z5328 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2179,Z6068,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4960,Z550,Z550⟩,⟨(R u124 Z1455 124),(R (R Z5446 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R (R Z7684 u88 88) u128 128),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5107 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1735 u33 33) u36 36),Z5639,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u49 Z2589 49),(R Z6460 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3708,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨Z1967,Z5865,Z1967,Z1967⟩,⟨(R Z2810 u39 39),Z6632,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1357,(R (R Z5354 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2209,Z6102,Z2209,Z2209⟩,⟨Z2992,(R Z7352 u128 128),Z2992,Z2992⟩⟩,⟨⟨Z569,(R (R Z4994 u39 39) u103 103),Z569,Z569⟩,⟨(R u93 Z1491 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5140 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u100 Z1800 100),(R (R Z5683 u39 39) u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6500,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z290,Z3741,Z290,Z290⟩,⟨Z1203,Z5259,Z1203,Z1203⟩,⟨(R u72 Z2072 72),Z5992,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2844,Z6680,Z2844,Z2844⟩⟩,⟨⟨Z501,Z4915,Z501,Z501⟩,⟨Z1383,(R (R Z5389 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,⟨(R u124 Z3029 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z606,Z5028,Z606,Z606⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5521,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z6334 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,Z5179,Z1096,Z1096⟩,⟨(R u100 Z1859 100),(R (R Z5731 u39 39) u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z3793,Z340,Z340⟩,⟨(R u93 Z1293 93),Z5294,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2138,(R Z6028 u128 128),Z2138,Z2138⟩,⟨Z2869,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z522,(R (R Z4939 u20 20) u84 84),Z522,Z522⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨(R u100 Z2283 100),Z6198,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u124 Z3087 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5555,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6374,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z5089,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1629 u16 16),Z5607,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2556 113),Z6434,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z5215,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1927,Z5813,Z1927,Z1927⟩,⟨Z2776,Z6596,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5334 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2184,Z6078,Z2184,Z2184⟩,⟨(R u62 Z2952 62),(R (R Z7296 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z556,Z4967,Z556,Z556⟩,⟨(R u29 Z1469 29),Z5453,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6258,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7851 u128 128),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z934 u81 81),Z5116,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u100 Z1751 100),(R (R Z5655 u39 39) u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2602 113),(R Z6468 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3716,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1167,(R (R Z5239 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨Z2820,Z6642,Z2820,Z2820⟩⟩,⟨⟨Z483,Z3885,Z483,Z483⟩,⟨Z1362,(R (R Z5362 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨Z3012,(R (R Z7401 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z579,Z5001,Z579,Z579⟩,⟨(R u93 Z1495 93),Z5488,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u62 Z3268 62)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z5147,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1847 100),Z5692,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),Z6516,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z298,Z3760,Z298,Z298⟩,⟨(R Z1223 u20 20),Z5264,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u72 Z2076 72),Z6000,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2848,Z6696,Z2848,Z2848⟩⟩,⟨⟨Z505,Z4922,Z505,Z505⟩,⟨Z1395,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z1395,Z1395⟩,⟨Z2255,Z6172,Z2255,Z2255⟩,⟨(R u124 Z3033 124),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5035 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),Z5526,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6341 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3327⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1102,(R (R Z5194 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u100 Z1863 100),Z5737,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 Z2736 62),Z6560,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u72 Z383 72),Z3800,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1310,Z5309,Z1310,Z1310⟩,⟨Z2152,Z6038,Z2152,Z2152⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z530,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z530,Z530⟩,⟨Z1425,Z5425,Z1425,Z1425⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6206,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u124 Z3094 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5067,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6390,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨Z883,(R (R Z5094 u39 39) u103 103),Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),Z5621,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,Z6442,Z2575,Z2575⟩⟩,⟨⟨Z244,Z3670,Z244,Z244⟩,⟨(R Z1147 u88 88),Z5222,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,(R (R Z5823 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2783,Z6604,Z2783,Z2783⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1348,(R (R Z5341 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2188,Z6086,Z2188,Z2188⟩,⟨(R u62 Z2965 62),(R (R Z7301 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z560,Z4972,Z560,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),Z5458,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),Z6270,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3233 u61 61)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z5126,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1756,Z5662,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z6478 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z282,Z3727,Z282,Z282⟩,⟨Z1192,Z5246,Z1192,Z1192⟩,⟨Z2030,(R (R Z5972 u16 16) u80 80),Z2030,Z2030⟩,⟨(R Z2834 u103 103),Z6656,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z491,Z4906,Z491,Z491⟩,⟨Z1368,(R (R Z5367 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2232,Z6130,Z2232,Z2232⟩,⟨Z3018,(R (R Z7405 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z586 u16 16),Z5006,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1499 93),Z5498,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u62 Z3278 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z5164,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1851 100),(R (R Z5717 u39 39) u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u124 Z2665 124),(R Z6530 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z321 u8 8),Z3765,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),Z5279,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2107 u33 33),Z6012,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2852,(R Z6706 u128 128),Z2852,Z2852⟩⟩,⟨⟨Z509,Z4928,Z509,Z509⟩,⟨Z1403,(R (R Z5399 u20 20) u84 84),Z1403,Z1403⟩,⟨(R (R Z2268 u36 36) u60 60),Z6182,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3038,(R (R Z7445 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨(R u93 Z1532 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3333⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3620,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1111,(R (R Z5199 u20 20) u84 84),Z1111,Z1111⟩,⟨(R u100 Z1867 100),Z5743,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2748 62),Z6570,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3821,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1317,(R (R Z5316 u20 20) u84 84),Z1317,Z1317⟩,⟨(R Z2159 u46 46),Z6050,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7169 u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z541,(R (R Z4948 u20 20) u84 84),Z541,Z541⟩,⟨Z1440,Z5434,Z1440,Z1440⟩,⟨(R u45 Z2308 45),Z6216,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7486 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5074 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z5573,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R Z6404 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z745 u16 16),(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z5594,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3639,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1120,(R (R Z5207 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u45 Z1880 45),(R (R Z5792 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u62 Z2754 62),Z6580,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨Z1328,(R (R Z5323 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2175,Z6060,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z546,Z4957,Z546,Z546⟩,⟨(R u124 Z1449 124),Z5442,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),(R Z6232 u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7587 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,Z5103,Z927,Z927⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5631 u39 39) u103 103),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2586 49),(R Z6454 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z265,Z3691,Z265,Z265⟩,⟨Z1154,Z5228,Z1154,Z1154⟩,⟨Z1962,Z5842,Z1962,Z1962⟩,⟨Z2796,Z6620,Z2796,Z2796⟩⟩,⟨⟨Z470,Z3877,Z470,Z470⟩,⟨Z1354,(R (R Z5347 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2198,Z6096,Z2198,Z2198⟩,⟨(R u124 Z2986 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z565,Z4987,Z565,Z565⟩,⟨(R u93 Z1488 93),Z5475,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R Z6290 u128 128),Z2382,Z2382⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z5132,Z982,Z982⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z5679,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2617 113),Z6494,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3735,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1198 u88 88),Z5252,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u100 Z2068 100),Z5986,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2840,Z6668,Z2840,Z2840⟩⟩,⟨⟨Z498,Z4912,Z498,Z498⟩,⟨Z1380,(R (R Z5383 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨(R Z3024 u60 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z593,Z5022,Z593,Z593⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5513 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2452,(R (R Z6328 u16 16) u80 80),Z2452,Z2452⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z5172,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1856 100),(R (R Z5725 u39 39) u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2687 49),Z6544,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3774,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1286 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6022,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2858,(R (R Z6791 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z517,Z4936,Z517,Z517⟩,⟨Z1410,(R (R Z5408 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u100 Z2277 100),Z6192,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 Z3081 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5059,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6362,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,(R (R Z5084 u20 20) u84 84),Z767,Z767⟩,⟨Z1624,Z5601,Z1624,Z1624⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨(R (R Z1920 u97 97) u103 103),Z5801,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2770,Z6590,Z2770,Z2770⟩⟩,⟨⟨Z429,Z3852,Z429,Z429⟩,⟨Z1336,(R (R Z5331 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2180,Z6070,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z7237 u88 88) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,Z4962,Z551,Z551⟩,⟨(R u124 Z1458 124),Z5447,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7726 u128 128),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5108,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1736 u33 33) u36 36),Z5642,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2590 49),(R Z6462 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3710,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1161,Z5235,Z1161,Z1161⟩,⟨Z1969,Z5954,Z1969,Z1969⟩,⟨Z2815,Z6636,Z2815,Z2815⟩⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,⟨Z1358,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1358,Z1358⟩,⟨Z2210,Z6106,Z2210,Z2210⟩,⟨(R Z2997 u126 126),(R (R Z7398 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z573,Z4995,Z573,Z573⟩,⟨(R u93 Z1492 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5141,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5686 u39 39) u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6502,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨Z1205,(R (R Z5260 u39 39) u103 103),Z1205,Z1205⟩,⟨(R u100 Z2073 100),Z5994,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2845,(R Z6688 u128 128),Z2845,Z2845⟩⟩,⟨⟨Z502,Z4917,Z502,Z502⟩,⟨Z1386,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1386,Z1386⟩,⟨Z2243,Z6162,Z2243,Z2243⟩,⟨(R u124 Z3030 124),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z607,(R (R Z5029 u39 39) u103 103),Z607,Z607⟩,⟨(R u29 Z1508 29),Z5523,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z6336 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,Z5182,Z1098,Z1098⟩,⟨(R u100 Z1860 100),Z5732,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2720 113),Z6554,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z3794,Z343,Z343⟩,⟨(R Z1304 u81 81),Z5297,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2139,Z6030,Z2139,Z2139⟩,⟨Z2872,(R (R Z6938 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z524,(R (R Z4940 u20 20) u84 84),Z524,Z524⟩,⟨Z1414,Z5422,Z1414,Z1414⟩,⟨(R u124 Z2284 124),Z6200,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3088 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R u29 Z1565 29),Z5558,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6378,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z5090,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1630 u16 16),(R (R Z5617 u39 39) u103 103),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3661,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5216,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1934,(R (R Z5817 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2779,(R Z6598 u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5336 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2185,Z6080,Z2185,Z2185⟩,⟨(R u62 Z2953 62),(R (R Z7298 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z557,Z4968,Z557,Z557⟩,⟨(R u29 Z1473 29),Z5455,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6260,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z5119 u39 39) u103 103),Z936,Z936⟩,⟨(R u100 Z1752 100),Z5656,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2603 113),(R Z6470 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3719,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1169,Z5240,Z1169,Z1169⟩,⟨Z1974,Z5964,Z1974,Z1974⟩,⟨Z2822,Z6644,Z2822,Z2822⟩⟩,⟨⟨Z486,Z3886,Z486,Z486⟩,⟨Z1363,(R (R Z5364 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨Z3015,(R (R Z7402 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z580,Z5003,Z580,Z580⟩,⟨(R u93 Z1496 93),Z5490,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u100 Z1848 100),Z5694,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u124 Z2659 124),Z6518,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u20 20),Z5267,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨Z2849,(R Z6698 u128 128),Z2849,Z2849⟩⟩,⟨⟨Z506,Z4923,Z506,Z506⟩,⟨Z1396,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z1396,Z1396⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6174 u16 16) u80 80),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3034 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z615,Z5037,Z615,Z615⟩,⟨(R u93 Z1528 93),Z5528,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6342 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3617,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1105,(R (R Z5195 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u100 Z1864 100),Z5738,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2742 62),Z6562,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z386 72),Z3811,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1311,(R (R Z5313 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2156,Z6040,Z2156,Z2156⟩,⟨(R Z2889 u88 88),(R Z6959 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z531,(R (R Z4945 u20 20) u84 84),Z531,Z531⟩,⟨(R (R Z1437 u20 20) u60 60),Z5430,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2302 45),Z6208,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3098 124),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5069,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1569 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z6394,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z903,Z5095,Z903,Z903⟩,⟨(R (R Z1654 u88 88) u128 128),Z5624,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨Z1148,Z5223,Z1148,Z1148⟩,⟨Z1943,(R (R Z5824 u39 39) u103 103),Z1943,Z1943⟩,⟨(R Z2784 u126 126),Z6608,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,⟨Z1349,(R (R Z5343 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨(R Z2970 u60 60),(R (R Z7302 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z561,Z4975,Z561,Z561⟩,⟨(R u93 Z1484 93),Z5460,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6276,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3234 u61 61)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5127,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1763 u97 97),(R (R Z5672 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2613 113),(R Z6480 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3729,Z283,Z283⟩,⟨Z1193,Z5247,Z1193,Z1193⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨(R Z2836 u103 103),Z6658,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z492,Z4907,Z492,Z492⟩,⟨Z1369,(R (R Z5368 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2233,Z6134,Z2233,Z2233⟩,⟨Z3019,(R (R Z7406 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R Z587 u16 16),Z5007,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1500,Z5505,Z1500,Z1500⟩,⟨(R Z2433 u103 103),(R (R Z6320 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u62 Z3279 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1852 100),Z5718,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2666 100),Z6534,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3767,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1260 29),Z5281,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),Z6014,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2853,(R Z6708 u128 128),Z2853,Z2853⟩⟩,⟨⟨Z510,(R (R Z4929 u39 39) u103 103),Z510,Z510⟩,⟨Z1406,(R (R Z5402 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u100 Z2270 100),Z6184,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3042,(R (R Z7451 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5046,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5535,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2499 49),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3337⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3632,(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1114,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1114,Z1114⟩,⟨(R u100 Z1868 100),Z5746,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 Z2749 62),Z6572,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3822,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1321,(R (R Z5318 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨(R u49 Z2895 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z542,(R (R Z4951 u20 20) u84 84),Z542,Z542⟩,⟨Z1442,(R (R Z5435 u39 39) u103 103),Z1442,Z1442⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6218,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R u124 Z3102 124),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5075 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1583 93),Z5576,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),(R (R Z5081 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1594 93),Z5597,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3641,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1128,Z5208,Z1128,Z1128⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z5795 u39 39) u103 103),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2757,Z6584,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),Z3845,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R (R Z5326 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2176,Z6062,Z2176,Z2176⟩,⟨(R u113 Z2927 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z547,(R (R Z4958 u39 39) u103 103),Z547,Z547⟩,⟨Z1451,Z5443,Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7629 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,Z5104,Z928,Z928⟩,⟨Z1712,Z5634,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z6456 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3696,Z267,Z267⟩,⟨Z1155,Z5229,Z1155,Z1155⟩,⟨Z1963,Z5849,Z1963,Z1963⟩,⟨Z2802,(R Z6626 u128 128),Z2802,Z2802⟩⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,⟨Z1355,(R (R Z5348 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2199,(R Z6098 u128 128),Z2199,Z2199⟩,⟨(R u124 Z2987 124),(R Z7319 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z567,Z4991,Z567,Z567⟩,⟨(R u93 Z1489 93),Z5477,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z87,Z3545,Z87,Z87⟩,⟨(R (R Z983 u81 81) u84 84),Z5137,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5680 u39 39) u103 103),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2628,Z6496,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z288 72),Z3737,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1199 u88 88),Z5254,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u100 (R u72 Z2069 72) 100),Z5988,(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨Z2841,(R Z6672 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z499,(R (R Z4913 u39 39) u103 103),Z499,Z499⟩,⟨Z1381,(R (R Z5384 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2239,Z6152,Z2239,Z2239⟩,⟨(R u124 Z3026 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z594,Z5023,Z594,Z594⟩,⟨(R u29 Z1505 29),Z5515,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u46 46),(R (R Z6330 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u81 81),Z5174,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u100 Z1857 100),(R (R Z5726 u39 39) u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2693 49),Z6546,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3786,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1287 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),Z6024,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2859,(R Z6823 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z518,(R (R Z4937 u20 20) u84 84),Z518,Z518⟩,⟨Z1411,(R (R Z5411 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u124 Z2278 124),Z6194,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3082 124),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5060,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5552,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6366,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,(R (R Z5087 u20 20) u84 84),Z768,Z768⟩,⟨(R Z1627 u16 16),Z5602,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1141,Z5213,Z1141,Z1141⟩,⟨Z1924,Z5803,Z1924,Z1924⟩,⟨Z2772,Z6592,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1341,Z1341⟩,⟨Z2182,Z6074,Z2182,Z2182⟩,⟨Z2942,(R (R Z7293 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z554,Z4965,Z554,Z554⟩,⟨(R Z1460 u84 84),Z5448,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2321 109),Z6254,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R Z7732 u128 128),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5111,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u100 Z1749 100),Z5649,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2591 49),(R Z6464 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z271 u8 8),Z3713,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1164,Z5236,Z1164,Z1164⟩,⟨Z1971,Z5956,Z1971,Z1971⟩,⟨Z2817,Z6638,Z2817,Z2817⟩⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,⟨Z1359,(R (R Z5357 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2211,(R (R Z6110 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2999,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z574,Z4996,Z574,Z574⟩,⟨(R u93 Z1493 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u62 Z3266 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z5142,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 Z1845 100),Z5687,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6506,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z292,Z3758,Z292,Z292⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨(R u100 (R u72 Z2074 72) 100),Z5996,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨Z2846,Z6692,Z2846,Z2846⟩⟩,⟨⟨Z503,Z4920,Z503,Z503⟩,⟨Z1389,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z1389,Z1389⟩,⟨Z2246,(R Z6168 u128 128),Z2246,Z2246⟩,⟨(R u124 Z3031 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5030 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5524 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z6338 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1099,Z5189,Z1099,Z1099⟩,⟨(R u100 Z1861 100),Z5733,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2731,Z6556,Z2731,Z2731⟩⟩,⟨⟨(R Z352 u103 103),Z3795,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,Z5299,Z1307,Z1307⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨Z2878,(R (R Z6941 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z525,(R (R Z4941 u20 20) u84 84),Z525,Z525⟩,⟨Z1416,(R (R Z5423 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6202,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3092 124),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5065 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6382,Z2522,Z2522⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z5091,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1631 u16 16),Z5618,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2558 113),Z6438,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z5218,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,(R (R Z5819 u39 39) u103 103),Z1936,Z1936⟩,⟨(R Z2781 u126 126),(R Z6600 u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R (R Z5339 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2186,Z6082,Z2186,Z2186⟩,⟨(R u62 Z2963 62),(R (R Z7299 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z558,Z4970,Z558,Z558⟩,⟨(R u29 Z1474 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6262,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,Z5121,Z954,Z954⟩,⟨(R u100 Z1753 100),Z5657,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2604 113),(R Z6472 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3722,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1172,Z5241,Z1172,Z1172⟩,⟨Z1975,Z5966,Z1975,Z1975⟩,⟨Z2828,Z6648,Z2828,Z2828⟩⟩,⟨⟨Z488,Z4904,Z488,Z488⟩,⟨Z1364,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1364,Z1364⟩,⟨Z2225,Z6120,Z2225,Z2225⟩,⟨Z3016,(R (R Z7403 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z581,(R (R Z5004 u39 39) u103 103),Z581,Z581⟩,⟨(R u93 Z1497 93),Z5493,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1051 29),Z5159,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1849 100),Z5697,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2660 100),Z6520,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z314,Z3763,Z314,Z314⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5277 u39 39) u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u45 Z2084 45),Z6004,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,(R Z6700 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z507,Z4925,Z507,Z507⟩,⟨Z1400,(R (R Z5397 u20 20) u84 84),Z1400,Z1400⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z6176 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 Z3035 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z616 u80 80),Z5038,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),Z5531,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3329⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3618,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1107,(R (R Z5196 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u100 Z1865 100),Z5739,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 Z2743 62),(R Z6566 u128 128),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u72 Z392 72),Z3813,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1315,(R (R Z5314 u20 20) u84 84),Z1315,Z1315⟩,⟨(R Z2157 u46 46),(R (R Z6042 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7068 u16 16) u80 80),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z536,(R (R Z4946 u20 20) u84 84),Z536,Z536⟩,⟨(R (R Z1438 u20 20) u60 60),Z5431,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2303 45),Z6210,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7484 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z714,Z5072,Z714,Z714⟩,⟨(R u93 Z1580 93),Z5566,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z6398 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5096,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5625 u39 39) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2577 49),(R Z6446 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z255,Z3677,Z255,Z255⟩,⟨Z1149,Z5224,Z1149,Z1149⟩,⟨(R Z1945 u46 46),(R (R Z5827 u39 39) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2785 u126 126),Z6612,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,⟨Z1350,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1350,Z1350⟩,⟨Z2191,Z6090,Z2191,Z2191⟩,⟨(R u124 Z2975 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z562,Z4978,Z562,Z562⟩,⟨(R u93 Z1485 93),Z5463,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),Z6278,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z5129,Z979,Z979⟩,⟨Z1765,Z5673,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z6484 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3730,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1195 u88 88),Z5249,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),Z5978,(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨(R Z2837 u103 103),Z6660,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z495,Z4908,Z495,Z495⟩,⟨Z1370,(R (R Z5369 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2235,Z6136,Z2235,Z2235⟩,⟨(R Z3020 u60 60),(R (R Z7408 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z5008,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),Z5509,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R (R Z6322 u16 16) u80 80),Z2435,Z2435⟩,(R u62 Z3280 62)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1853 100),Z5719,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6536,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3769,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1261 29),Z5284,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),Z6016,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2855,(R Z6710 u128 128),Z2855,Z2855⟩⟩,⟨⟨Z511,Z4930,Z511,Z511⟩,⟨Z1407,(R (R Z5403 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u124 Z2271 124),(R Z6186 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3043,(R (R Z7459 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5053,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1552 u126 126),Z5536,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6350,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3633,(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1116,(R (R Z5201 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u100 Z1869 100),Z5749,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2750,Z6574,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3823,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1322,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z1322,Z1322⟩,⟨Z2166,(R Z6054 u88 88),Z2166,Z2166⟩,⟨(R u49 Z2902 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z543,Z4953,Z543,Z543⟩,⟨(R u124 Z1443 124),Z5436,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2313 109),Z6220,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7488 u16 16) u80 80) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5076 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),Z5587,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z747 u16 16),(R (R Z5082 u20 20) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),Z5599,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3642,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1138,Z5209,Z1138,Z1138⟩,⟨(R u109 Z1905 109),Z5796,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z6586,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1333,(R (R Z5327 u20 20) u84 84),Z1333,Z1333⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z548,Z4959,Z548,Z548⟩,⟨(R u124 Z1452 124),Z5445,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 Z3169 62),(R Z7636 u88 88),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,Z5106,Z929,Z929⟩,⟨(R (R Z1733 u33 33) u36 36),Z5637,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R u49 Z2588 49),(R Z6458 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3704,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1158,Z5231,Z1158,Z1158⟩,⟨Z1966,Z5859,Z1966,Z1966⟩,⟨Z2805,(R Z6628 u128 128),Z2805,Z2805⟩⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨Z1356,(R (R Z5351 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2205,(R Z6100 u128 128),Z2205,Z2205⟩,⟨(R u124 Z2988 124),(R Z7336 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z568,Z4993,Z568,Z568⟩,⟨(R u93 Z1490 93),Z5480,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨(R (R Z984 u81 81) u84 84),Z5139,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u100 Z1799 100),(R (R Z5681 u39 39) u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6498,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z289 72),Z3739,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1200,Z5257,Z1200,Z1200⟩,⟨(R u72 Z2071 72),Z5990,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2843,Z6676,Z2843,Z2843⟩⟩,⟨⟨Z500,Z4914,Z500,Z500⟩,⟨Z1382,(R (R Z5386 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨(R u124 Z3028 124),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z595,Z5025,Z595,Z595⟩,⟨(R u29 Z1506 29),Z5520,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6332 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5177,Z1095,Z1095⟩,⟨(R u100 Z1858 100),(R (R Z5728 u39 39) u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2708 113),Z6548,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3787,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1292 93),Z5292,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R Z6026 u128 128),Z2136,Z2136⟩,⟨Z2867,(R (R Z6932 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z519,(R (R Z4938 u20 20) u84 84),Z519,Z519⟩,⟨Z1412,(R (R Z5414 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6196,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u124 Z3086 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5061,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5553,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6368,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z5088,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1628,Z5604,Z1628,Z1628⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z218,Z3649,Z218,Z218⟩,⟨(R Z1142 u88 88),(R (R Z5214 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1925,Z5806,Z1925,Z1925⟩,⟨Z2773,Z6594,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z3855,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R (R Z5333 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2183,Z6076,Z2183,Z2183⟩,⟨Z2946,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z555,Z4966,Z555,Z555⟩,⟨(R u29 Z1468 29),Z5450,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6256,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R Z7829 u128 128),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨Z61,Z3498,Z61,Z61⟩,⟨(R (R Z933 u81 81) u84 84),Z5114,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u100 Z1750 100),Z5654,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2600,(R Z6466 u88 88),Z2600,Z2600⟩⟩,⟨⟨(R Z273 u8 8),Z3715,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1165,Z5238,Z1165,Z1165⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨Z2818,Z6640,Z2818,Z2818⟩⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,⟨Z1360,(R (R Z5359 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2212,(R (R Z6112 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3011,(R (R Z7400 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z575,Z4998,Z575,Z575⟩,⟨(R u93 Z1494 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u62 Z3267 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z5144,Z1042,Z1042⟩,⟨(R u100 Z1846 100),Z5689,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z6508,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,⟨Z1216,Z5262,Z1216,Z1216⟩,⟨(R u100 (R u72 Z2075 72) 100),Z5998,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨Z2847,Z6694,Z2847,Z2847⟩⟩,⟨⟨Z504,(R (R Z4921 u20 20) u84 84),Z504,Z504⟩,⟨Z1394,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z1394,Z1394⟩,⟨Z2249,Z6170,Z2249,Z2249⟩,⟨(R u124 Z3032 124),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5032 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5525,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2482 u128 128),(R (R Z6340 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R (R Z5193 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u100 Z1862 100),Z5734,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2734,Z6558,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z380 72),Z3799,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1309,Z5302,Z1309,Z1309⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R Z2887 u128 128),(R (R Z6944 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z529,(R (R Z4943 u20 20) u84 84),Z529,Z529⟩,⟨Z1419,Z5424,Z1419,Z1419⟩,⟨(R u124 Z2287 124),Z6204,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3093 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5066,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1567 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3456,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z776,Z5093,Z776,Z776⟩,⟨(R Z1632 u16 16),Z5619,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2574,Z6440,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3668,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z5221,Z1146,Z1146⟩,⟨Z1937,(R (R Z5822 u39 39) u103 103),Z1937,Z1937⟩,⟨(R Z2782 u126 126),Z6602,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1347,(R (R Z5340 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2187,Z6084,Z2187,Z2187⟩,⟨(R u62 Z2964 62),(R (R Z7300 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z559,(R (R Z4971 u39 39) u103 103),Z559,Z559⟩,⟨(R u29 Z1477 29),Z5457,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6268,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3232 u61 61)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z5123,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1755,Z5659,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6476 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z3726,Z281,Z281⟩,⟨Z1190,Z5243,Z1190,Z1190⟩,⟨Z1976,(R (R Z5970 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2831,(R Z6652 u128 128),Z2831,Z2831⟩⟩,⟨⟨Z489,(R (R Z4905 u20 20) u84 84),Z489,Z489⟩,⟨Z1365,(R (R Z5366 u20 20) u84 84),Z1365,Z1365⟩,⟨Z2229,(R Z6122 u88 88),Z2229,Z2229⟩,⟨Z3017,(R (R Z7404 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z585,Z5005,Z585,Z585⟩,⟨(R u93 Z1498 93),Z5495,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1065 u17 17),Z5161,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u100 Z1850 100),Z5704,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6524,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z317,Z3764,Z317,Z317⟩,⟨Z1254,Z5278,Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z6008,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2851,Z6704,Z2851,Z2851⟩⟩,⟨⟨Z508,Z4926,Z508,Z508⟩,⟨Z1402,(R (R Z5398 u20 20) u84 84),Z1402,Z1402⟩,⟨(R (R Z2267 u36 36) u60 60),Z6178,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3037,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R Z617 u80 80),Z5041,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),Z5533,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3331⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3619,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1108,(R (R Z5197 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u100 Z1866 100),Z5742,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2745 62),(R Z6568 u128 128),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3820,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1316,(R (R Z5315 u20 20) u84 84),Z1316,Z1316⟩,⟨(R Z2158 u46 46),Z6046,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7080 u16 16) u80 80),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z539,(R (R Z4947 u20 20) u84 84),Z539,Z539⟩,⟨(R (R Z1439 u20 20) u60 60),Z5432,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),Z6212,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7485 u16 16) u80 80) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5073 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z5571,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R Z6402 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5098,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5626 u39 39) u103 103),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2578 49),(R Z6448 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z256,Z3689,Z256,Z256⟩,⟨Z1151,Z5226,Z1151,Z1151⟩,⟨(R Z1950 u46 46),(R (R Z5834 u39 39) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2786 u126 126),Z6614,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨Z1352,(R (R Z5345 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2193,Z6092,Z2193,Z2193⟩,⟨(R u124 Z2976 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z563,(R (R Z4983 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1486 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z6282,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R (R Z5130 u39 39) u103 103),Z980,Z980⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z5674,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2615 113),(R Z6488 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3732,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1196 u88 88),(R (R Z5250 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),Z5980,(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,⟨(R Z2838 u103 103),Z6664,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z496,Z4909,Z496,Z496⟩,⟨Z1374,(R (R Z5372 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2236,Z6138,Z2236,Z2236⟩,⟨(R Z3022 u60 60),(R (R Z7409 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z590 u16 16),Z5011,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1502 29),Z5510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2440,(R (R Z6324 u16 16) u80 80),Z2440,Z2440⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1854 100),Z5721,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6538,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨(R u72 Z328 72),Z3771,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1278 u17 17),(R (R Z5285 u39 39) u103 103),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2116 109),Z6018,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2856,(R Z6712 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z512,Z4931,Z512,Z512⟩,⟨Z1408,(R (R Z5404 u20 20) u84 84),Z1408,Z1408⟩,⟨Z2272,(R Z6188 u88 88),Z2272,Z2272⟩,⟨Z3044,(R (R Z7461 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5057 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6354 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3635,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1117,(R (R Z5202 u20 20) u84 84),Z1117,Z1117⟩,⟨(R u100 Z1870 100),(R (R Z5789 u39 39) u103 103),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u62 Z2751 62),Z6576,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3824,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1323,(R (R Z5320 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2170,(R Z6056 u88 88),Z2170,Z2170⟩,⟨(R u49 Z2907 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z544,Z4954,Z544,Z544⟩,⟨Z1445,Z5437,Z1445,Z1445⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7511 u88 88) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z722,(R (R Z5077 u20 20) u84 84),Z722,Z722⟩,⟨(R u93 Z1591 93),Z5589,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z6412,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40603 ok40603)
