import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s29931 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424565) (lf 5239505895649074839560) (lf 286725)) (node (lf 88859811120685952352403462) (lf 12885450816) (lf 9076770962947600744504) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 10603823134) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852597349) (lf 16912449608) (lf 7852597349) (lf 7852597349))) (node (node (lf 9195012228) (lf 3318163) (lf 7969930263337716285448) (lf 9195012228)) (node (lf 16174669997) (lf 16107724912) (lf 16174669997) (lf 16174669997)) (node (lf 6510223433) (lf 116556688949288) (lf 6510223433) (lf 6510223433)) (node (lf 59930564993069) (lf 1130484879457419272) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516071190675) (lf 89620666974236) (lf 129751902421006) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 963853888912982040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 864786791067549742) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 1130493676355878932) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 13086818344) (lf 127554489745446) (lf 101715094446217)) (node (lf 8389107757) (lf 10469605404) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 100060793241654) (lf 8389369941) (lf 8389369941)) (node (lf 8389402689) (lf 1130511269750145062) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7969660047360073564168) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 5235114051) (lf 8707836089169320017990) (lf 57727112224777)) (node (lf 57730333745221) (lf 10604232734) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 16107044940) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167620109) (lf 3195245) (lf 6051171644292049518604) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 8855139800492854706200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 95669054717996) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135039063399416036) (lf 1130531058946473992) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7822230220957885309060) (lf 89620667285532) (lf 7969669061156398088212) (lf 7822230220957885309060)) (node (lf 35737953443865) (lf 131951596797976) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106603593) (lf 1135002771931119662) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 1130512368188047382) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1286173) (lf 94568939372588) (lf 127556503011396) (lf 1286173)) (node (lf 8523358271) (lf 1080949680932519964) (lf 8523358271) (lf 8523358271)) (node (lf 6376054863) (lf 9298167919530025418806) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 1130533261190987832) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 130851011411976) (lf 11074117765)) (node (lf 59926403915789) (lf 123151745400899) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 100060390408232) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 1135039055815114830) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3449251) (lf 107761535320076) (lf 96217938911371)) (node (lf 103916265447589) (lf 1008889885857480728) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237829) (lf 94563235102764) (lf 121510599237829) (lf 121510599237829)) (node (lf 1080995317913796782) (lf 936833944040112140) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 7969822183543728963604) (lf 118208171532435)) (node (lf 499739) (lf 85770363011100) (lf 499739) (lf 499739)) (node (lf 1008925627905638552) (lf 8265006135112823734324) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 135805928128694) (lf 16845832248) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10551960982613777399822) (lf 1080959579020197934) (lf 135253889826896) (lf 10551960982613777399822)) (node (lf 12953575609) (lf 774706002426953758) (lf 12953575609) (lf 12953575609)) (node (lf 123709890961617) (lf 1080969471202017344) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 1130517868967493702) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 7305739390291907379208) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 1135023667417153620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 131948912115752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957033582820) (lf 138552827412566) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 149538950201352) (lf 810731500307120152) (lf 8560226075896518934540) (lf 149538950201352)) (node (lf 65424767508519) (lf 8264925054926368129048) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 123156845821996) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 891797947900542990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846103) (lf 1080953531370700830) (lf 9076843001849941131286) (lf 48932092846103)) (node (lf 1564827) (lf 819740899189112860) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 117659824472116) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703804) (lf 16846274670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 9002758795676143108132) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 98966650126366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 1135012667670364224) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 1130538760359821392) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7305541231908302716936) (lf 1204357)) (node (lf 1035927981531652258) (lf 105561572532288) (lf 8560181070686570725444) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 1080950779504345118) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 639052) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3514795) (lf 8560262102494514708488) (lf 1006739467)) (node (lf 16107552940) (lf 16912449603) (lf 16107552940) (lf 16107552940)) (node (lf 1966289) (lf 1135030259721961512) (lf 1966289) (lf 1966289)) (node (lf 59930162339885) (lf 738675560167014408) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339658901) (lf 783715955829489692) (lf 6125057700878335901710) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 1008889885857792024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 8265006131814288850990) (lf 118211661586583) (lf 118211661586583)) (node (lf 64329148440629) (lf 1130512368053829652) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 828746454143238280) (lf 131954482479144) (lf 107764488110136) (lf 828746454143238280)) (node (lf 12953559197) (lf 1008892084881047580) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 963870381587415094) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 1044926383417786406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 6789077433839769534472) (lf 4630585349)) (node (lf 1400875) (lf 131952334995532) (lf 9003056051943247773766) (lf 1400875)) (node (lf 48933703852041) (lf 954857684640038952) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 1008922871206674510) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 3285391) (lf 7305550241306580729868) (lf 95118293049477)) (node (lf 64325255864357) (lf 6346391613663047041048) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 810742499382820908) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135037413930598572) (lf 1130538755527983112) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 30238650343447) (lf 1008895937198424092) (lf 108861583835156) (lf 30238650343447)) (node (lf 101717107974297) (lf 1134990677437808664) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 8855401021365870575662) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 1130531059885998102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164998020038606860) (lf 11544059948) (lf 114362497499206) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 774706000279437342) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 12214845494) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 891820488761327684) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 6789140484234552836104) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 639043) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 1008906378532012072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 963886876946251860) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667109314694) (lf 3441021) (lf 129751768203276) (lf 95667109314694)) (node (lf 134702591025301) (lf 7084324427007554584600) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 1135001672419475500) (lf 134704738771093) (lf 134704738771093)) (node (lf 131407344877742) (lf 1130531059214909452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6715326495144419672198) (lf 810734798842003486) (lf 114359276273686) (lf 6715326495144419672198)) (node (lf 1007679) (lf 8264916049926136627228) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 1135006070465953844) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 16845930564) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459926) (lf 95668451393582) (lf 135254426697816) (lf 999903581552459926)) (node (lf 581699) (lf 774706005782396958) (lf 581699) (lf 581699)) (node (lf 123709958062288) (lf 116561118134336) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440927) (lf 1130531063107223622) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 7305793433487435923464) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 14362001475) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523156041) (lf 5235114024) (lf 44535523156041) (lf 44535523156041)) (node (lf 16108036326) (lf 1080987064327864416) (lf 16108036326) (lf 16108036326))) (node (node (lf 12013707411) (lf 83567716098072) (lf 6789077437138304417806) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 8264952076524132401176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 138550008840236) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194345) (lf 972862741193359374) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846089) (lf 10603749406) (lf 107763145932836) (lf 48932092846089)) (node (lf 2056371) (lf 864776895597117468) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 131953475846196) (lf 1826971) (lf 1826971)) (node (lf 8523800687) (lf 16509747227) (lf 8523800687) (lf 8523800687))) (node (node (lf 99517413499013) (lf 13087719478) (lf 9003056033251550101540) (lf 99517413499013)) (node (lf 125358554259650) (lf 9297978755151535980574) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925351) (lf 622664) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 1130534362850115672) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 78074452492296) (lf 1204359)) (node (lf 31338833174565) (lf 5235081283) (lf 8707800059272789360708) (lf 31338833174565)) (node (lf 57729796874311) (lf 116558836432926) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 14227767372) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3309923) (lf 8707908112678497615880) (lf 11476787339)) (node (lf 1466419) (lf 1597566) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 131949851967528) (lf 7718215763) (lf 7718215763)) (node (lf 110016382146554406048989228) (lf 828747552714588168) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 819740898585133084) (lf 8560036925811680657422) (lf 99516339626117)) (node (lf 31339772813353) (lf 83571340066840) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 95662746697774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781667380) (lf 1130537656821645332) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 972878684850667656) (lf 10939777064) (lf 127555697705016) (lf 972878684850667656)) (node (lf 16980091061) (lf 8265096193911231774748) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 100064014483510) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 1130537658029604902) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 91268592222216) (lf 2483200005)) (node (lf 15772000427) (lf 138546787221571) (lf 8560262142076933308496) (lf 15772000427)) (node (lf 5302231115) (lf 1008901980485435432) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 1080981565829988430) (lf 7449927751) (lf 7449927751))) (node (node (lf 94568470126730) (lf 3195253) (lf 8781289767206029213708) (lf 94568470126730)) (node (lf 93091568025198314593337380) (lf 7895918115857467949080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 7822284272944942678060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826572574767) (lf 666609718919331852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546404981246148614) (lf 10469531676) (lf 130851816718356) (lf 84023517546404981246148614)) (node (lf 105565532897460) (lf 8264852999531353325596) (lf 105565532897460) (lf 105565532897460)) (node (lf 12691792317210438565960) (lf 123156980039726) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975031351) (lf 1130537656955863062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990878240020267148) (lf 810743601377476654) (lf 130855172161606) (lf 990878240020267148)) (node (lf 12953575599) (lf 86866653413406) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 954868679756578880) (lf 14967038111) (lf 14967038111)) (node (lf 3375385) (lf 1130522266879852612) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 9002749773083725561864) (lf 2617319431)) (node (lf 15906218155) (lf 10939777102) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939107644646129676) (lf 105557948629032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243881) (lf 9298239993616737894484) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739465) (lf 3441023) (lf 6125057699778824273932) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 8264916047727113371672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1135001672419491884) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946257) (lf 698140415144149006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551489900678) (lf 107212987498526) (lf 135249997512726) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 783712102170083356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 1135006070465986612) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 16846028880) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 864790088998453300) (lf 130857722298476) (lf 319523)) (node (lf 1630403) (lf 783713201815928862) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 963875881829974080) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 1130537660177088582) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 8707745983091911983112) (lf 13356032135)) (node (lf 16040452267) (lf 15033172003) (lf 16040452267) (lf 16040452267)) (node (lf 5436465225) (lf 138546787221544) (lf 5436465225) (lf 5436465225)) (node (lf 15906726091) (lf 138554572243056) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 107212584894488) (lf 90169483231246) (lf 1220629)) (node (lf 101717107957911) (lf 9297978751853001097240) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 98967723868206) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175145169) (lf 1071934784895041550) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330573028832560988168) (lf 86869874860062) (lf 127554355527716) (lf 10330573028832560988168)) (node (lf 9224227824150015983770) (lf 105563585773596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 864791189114060854) (lf 2056395) (lf 2056395)) (node (lf 8523849841) (lf 747687708499165220) (lf 8523849841) (lf 8523849841))) (node (node (lf 1026919682631049378) (lf 105564055650368) (lf 9003056034351061729318) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 7896071241543333707806) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 1008922871206674504) (lf 1990891) (lf 1990891)) (node (lf 3522861) (lf 1130534363923857512) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3506491) (lf 8559928836122088685576) (lf 1335435)) (node (lf 57728185999399) (lf 589891) (lf 8560226107782356140102) (lf 57728185999399)) (node (lf 57729259986953) (lf 9298167906335885885470) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1080987063388209228) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3228009) (lf 9003074032256896827400) (lf 1155085)) (node (lf 12282405043) (lf 6346382606463792283672) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 783720898263105580) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639725) (lf 936833943771676680) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822122132367603810436) (lf 107212853280796) (lf 8781695092272004923406) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 8855446045267516456984) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061472918) (lf 963865983540903982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 1130494776001740822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 819749701120606252) (lf 135252279214136) (lf 1286299)) (node (lf 1564735) (lf 8855446047466539712540) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 117659958689846) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 1130517868027969592) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 114358336749576) (lf 10000343173)) (node (lf 1417261) (lf 13087260748) (lf 9076843033735778336848) (lf 1417261)) (node (lf 44535388921869) (lf 98960878764072) (lf 44535388921869) (lf 44535388921869)) (node (lf 6912794663) (lf 15033172046) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154370575) (lf 3162487) (lf 82472767504396) (lf 3154370575)) (node (lf 101716973740197) (lf 9297870665461944008728) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 9298023798844391161900) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826438291503) (lf 1130494775330652172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171548823) (lf 89620667678748) (lf 7969732111551181389844) (lf 118208171548823)) (node (lf 105565532881048) (lf 85767007567900) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509781) (lf 138550143057966) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 16845668388) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 95668451000366) (lf 127557308317776) (lf 1302559)) (node (lf 12819226783) (lf 86869874638878) (lf 12819226783) (lf 12819226783)) (node (lf 6510321745) (lf 105561572606016) (lf 6510321745) (lf 6510321745)) (node (lf 3375389) (lf 1130534361507938372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3375445) (lf 8560036922513145774088) (lf 2617434119)) (node (lf 15906218149) (lf 1080980466318344259) (lf 15906218149) (lf 15906218149)) (node (lf 61028331806735) (lf 12885426216) (lf 61028331806735) (lf 61028331806735)) (node (lf 108807456308923179341512744) (lf 8855446079352376918102) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 149534520999944) (lf 702645109250031640) (lf 9076536751577721241612) (lf 149534520999944)) (node (lf 9002857885867424645268) (lf 6641611576436974796824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 954857687458938924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194665) (lf 16845488142) (lf 7584194665) (lf 7584194665))) (node (node (lf 31337759301653) (lf 86866653634590) (lf 7969822184643240591382) (lf 31337759301653)) (node (lf 1548443) (lf 9297942725255005323292) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 7896161325630509187124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 16846225512) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 135256305746036) (lf 1368227)) (node (lf 46734412161093) (lf 95668115193886) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 131954281152576) (lf 876611) (lf 876611)) (node (lf 3326245) (lf 1130531063778312272) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899282953) (lf 3440987) (lf 7969885227341442498568) (lf 4899282953)) (node (lf 16040452239) (lf 1135030259721961539) (lf 16040452239) (lf 16040452239)) (node (lf 5436448841) (lf 8456355880) (lf 5436448841) (lf 5436448841)) (node (lf 9224444023324234301610) (lf 698134917183275016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 1134990677303123992) (lf 108861181181966) (lf 46732801155093)) (node (lf 101717107859607) (lf 864774699795087384) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 7822239238048180518958) (lf 135804250415315) (lf 135804250415315)) (node (lf 111830139851395719213236274) (lf 1130538755930636302) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119307280507029) (lf 95668450738216) (lf 107763280150566) (lf 119307280507029)) (node (lf 8389140541) (lf 85767142080540) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 105565330604086) (lf 6510321741) (lf 6510321741)) (node (lf 8523751489) (lf 1044925283906158628) (lf 8523751489) (lf 8523751489))) (node (node (lf 1368103) (lf 1008911876090257472) (lf 8560181064089500958776) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 864777998329970718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 14362001480) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 1130537662727225452) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 76974940848136) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 13087801408) (lf 9076897063737167347768) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 86869874933790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1032264) (lf 7047258181) (lf 7047258181))) (node (node (lf 83572078723204) (lf 3375457) (lf 8560226073697495678984) (lf 83572078723204)) (node (lf 16174817455) (lf 131952335110256) (lf 16174817455) (lf 16174817455)) (node (lf 7583965257) (lf 1008923970718318632) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930637) (lf 1130485978969063432) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 130851414065166) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1008889885857775640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 864786791201767470) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 1130494775867523092) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 5100601379) (lf 129753513033766) (lf 119307280490633)) (node (lf 8389107741) (lf 1134992876326453276) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1008906378532192310) (lf 6241820701) (lf 6241820701)) (node (lf 7584096321) (lf 1130512369261789222) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 872488965) (lf 3473729) (lf 8707529810309797806088) (lf 872488965)) (node (lf 57728185999369) (lf 116553870311491) (lf 8781623065464292442182) (lf 57728185999369)) (node (lf 48933166948361) (lf 94562832187432) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 16912449612) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167751181) (lf 3244397) (lf 6124958620587021942796) (lf 5167751181)) (node (lf 1482805) (lf 85772107743256) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 7896017206044386557996) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368016167084) (lf 1130533257969762312) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 85767142006812) (lf 91269397528596) (lf 1237015)) (node (lf 11511025036863824265240) (lf 1080947481909264408) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106603545) (lf 95665967972398) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513980596) (lf 1130517865746268182) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478020865789331144716) (lf 954870334929666092) (lf 129755526299716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 138548935098396) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1008906380545622070) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1130534360702631992) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 134149546344456) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 131952334995534) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 100060658843688) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 16912449614) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3187075) (lf 108861046964236) (lf 96217938911367)) (node (lf 103916265447573) (lf 10200875032) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 963864884029259820) (lf 134705007239381) (lf 134705007239381)) (node (lf 1080995317913796782) (lf 1130517865075179532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 8560117993903508357140) (lf 100615985488007)) (node (lf 1007677) (lf 6420241642551826022428) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638552) (lf 105565196386356) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 135805122822326) (lf 13153894427) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 86441664369572064459407374) (lf 1080971124630487086) (lf 127557845188696) (lf 86441664369572064459407374)) (node (lf 12953559225) (lf 774706002561171486) (lf 12953559225) (lf 12953559225)) (node (lf 1013431976714764496) (lf 12885540928) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 972886381565771846) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 7674674271766769500168) (lf 11208302727)) (node (lf 1433647) (lf 116556688949315) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 589864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957033582820) (lf 14362329174) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 149538950184968) (lf 819744752580083736) (lf 8707800028486463782924) (lf 149538950184968)) (node (lf 65424767508503) (lf 8855220865286147522584) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 9298167914032467279916) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107217) (lf 1130512367651176462) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 1080950779504255006) (lf 9076897045045469675542) (lf 31337759285257)) (node (lf 2056383) (lf 8264961085922410414108) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 963869284760207412) (lf 1827027) (lf 1827027)) (node (lf 1139548161054572732) (lf 16375513115) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274378863047984037892) (lf 100060390514742) (lf 8560118002699601379364) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 8264961087021922041886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 5235114056) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 1044953871208480856) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7969624018563054534664) (lf 1335429)) (node (lf 1035923583015338118) (lf 107215269642304) (lf 8707755023276515573828) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 10603839518) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 138546787237964) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3539297) (lf 8707836055084459556872) (lf 9597722763)) (node (lf 131954281660588) (lf 16913031292) (lf 131954281660588) (lf 131954281660588)) (node (lf 16107962577) (lf 123153758814248) (lf 16107962577) (lf 16107962577)) (node (lf 68726792233005) (lf 1130493675550572552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525703317) (lf 810733699330375708) (lf 8560027918612425900046) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 1080947480969461784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 105564793733166) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 1130517865612050452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972861642219094152) (lf 1335336) (lf 108863999754296) (lf 972861642219094152)) (node (lf 16980123837) (lf 10469621788) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1008906378532208694) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 1130531060959739942) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 7305586267904576503816) (lf 1409392645)) (node (lf 3154485291) (lf 131954482479180) (lf 9076843028238220197958) (lf 3154485291)) (node (lf 57729796874249) (lf 1008900880973791272) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 14227767374) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 3482023) (lf 7674485122781442850828) (lf 774704907278172292)) (node (lf 64325255864341) (lf 6420178589958019465240) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 819749695282135084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135039063399366828) (lf 698136016963354636) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 47830836387863) (lf 1080953531236483100) (lf 114359142055956) (lf 47830836387863)) (node (lf 106115288719513) (lf 6346391615862070296604) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 117659421818926) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135041811574325428) (lf 1130533258909286422) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 103914386137229) (lf 11543273516) (lf 118760544075846) (lf 103914386137229)) (node (lf 8523341871) (lf 783713199668396062) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 1008911876090298432) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 1130512371275055172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3457357) (lf 7231862342004387381256) (lf 1105927)) (node (lf 11068532865973856010252) (lf 1597518) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 12214255656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 8855446078252865290324) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988618) (lf 3473789) (lf 130851279847436) (lf 95668115988618)) (node (lf 134702859460773) (lf 774702703892070424) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 94566456328236) (lf 134705007206597) (lf 134705007206597)) (node (lf 1974385) (lf 1130533258238197772) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 819744752982736926) (lf 118757322850326) (lf 7895918115861830975622)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 761931) (lf 98961281613876) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 13288824902) (lf 1040507) (lf 1040507))) (node (node (lf 999903581552459918) (lf 107214061682734) (lf 129757942218856) (lf 999903581552459918)) (node (lf 614467) (lf 6715398556030482104350) (lf 614467) (lf 614467)) (node (lf 123709823844560) (lf 9298113881832055013440) (lf 123709823844560) (lf 123709823844560)) (node (lf 3473695) (lf 1130533262130511942) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 7674728314962298044424) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 14362894422) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412365) (lf 116553870311464) (lf 53331750412365) (lf 53331750412365)) (node (lf 16108036324) (lf 138553498501216) (lf 16108036324) (lf 16108036324))) (node (node (lf 14161191059) (lf 107212584845336) (lf 8559964868217642598414) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 98966247473176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 11543756844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194321) (lf 1130531059349127182) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330428896601853558792) (lf 13087522846) (lf 108862657576996) (lf 10330428896601853558792)) (node (lf 1400987) (lf 7822284264148849655836) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 138550545711156) (lf 1728715) (lf 1728715)) (node (lf 69826975227999) (lf 16510050422) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125906229502117) (lf 100064014393398) (lf 9076897052742051069988) (lf 125906229502117)) (node (lf 116561454579844) (lf 819742002056183838) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990887) (lf 138546787221576) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 1130537661385048152) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 6051171642093026263048) (lf 1335431)) (node (lf 22542605918217) (lf 116553870278723) (lf 8560262135479863541828) (lf 22542605918217)) (node (lf 44535120453641) (lf 117658348077086) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1135023662652096588) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3342691) (lf 8781695088973470040072) (lf 13624270987)) (node (lf 3691421747) (lf 138546921832515) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 16912449576) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623630434348) (lf 1130504670667014152) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117108525670533) (lf 864780749122306076) (lf 8781478919489890746382) (lf 117108525670533)) (node (lf 31339772813337) (lf 8265096191712208519192) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191327264458147414166) (lf 11677532206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724904574675183108148) (lf 10403102742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 972878684850651272) (lf 783720904101576748) (lf 129754720993336) (lf 972878684850651272)) (node (lf 12684992669) (lf 8855392004271011168284) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 116560447045686) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1130538757541249062) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 101164197019656) (lf 4630683653)) (node (lf 11745452171) (lf 138551552344140) (lf 8707836094666878156880) (lf 11745452171)) (node (lf 7181279307) (lf 11677319208) (lf 7181279307) (lf 7181279307)) (node (lf 7449927719) (lf 14362001486) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907278172292) (lf 3228021) (lf 81373255860236) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 8264852997332330070040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 7896071249239915102252) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856700463) (lf 10403020812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421443301523) (lf 13087506460) (lf 134150351650836) (lf 87421443301523)) (node (lf 864792845495992472) (lf 86871887822876) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691792317210438565912) (lf 9298167915131978907694) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 13798732086116386390102) (lf 1107970730551590934) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 990895282651873428) (lf 864786796906020910) (lf 134153707094086) (lf 990895282651873428)) (node (lf 12953575583) (lf 1008893184392364062) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 963875879145537600) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 1044942876092203076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 6789149491433807593480) (lf 4764803079)) (node (lf 130303739125901) (lf 8456355907) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 105558217064488) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 1080980467258097748) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5435940877) (lf 3473791) (lf 6789140486433576091660) (lf 5435940877)) (node (lf 9002857885867424759956) (lf 8855211858086892765208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 94566456344620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211049) (lf 1130485979371716622) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026205551422750854) (lf 89620801486878) (lf 9076536757075279380502) (lf 7896026205551422750854)) (node (lf 1564861) (lf 7822203199355556839452) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 963869282075787316) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 14496235547) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 98960878886964) (lf 135255768875116) (lf 352291)) (node (lf 1663171) (lf 7895990176750040891422) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 123158187999296) (lf 827459) (lf 827459)) (node (lf 3195173) (lf 1107994370387132486) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3277145) (lf 8781532959386884407304) (lf 1122313)) (node (lf 12819226791) (lf 15033720928) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 8456339496) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 16107159664) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 954846689523949592) (lf 91268994875406) (lf 46731190509587)) (node (lf 105015777091751) (lf 864774696573861912) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 7084369475098456277038) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587536) (lf 1130534357884059662) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560971784) (lf 107212987940894) (lf 134151425392676) (lf 10330573028832560971784)) (node (lf 4362575925) (lf 864776898818342940) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 864791189248278582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849825) (lf 747687706351681572) (lf 8523849825) (lf 8523849825))) (node (node (lf 1026915284114751620) (lf 105558351306816) (lf 9076897053841562697766) (lf 1026915284114751620)) (node (lf 1630279) (lf 8265006123018195828766) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 14227767368) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 1130537662458789992) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3522875) (lf 5534689829625983565832) (lf 1597579)) (node (lf 57727112241161) (lf 1597512) (lf 8707800060372300988486) (lf 57727112241161)) (node (lf 48933703852101) (lf 1008893186406088734) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 15033172044) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020005387) (lf 3260777) (lf 9076897037348888281096) (lf 3020005387)) (node (lf 12148170899) (lf 6420169582758764707864) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 783720898397323308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091621) (lf 1130517864806744072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957885309074) (lf 89620667269148) (lf 8781713106670514438158) (lf 7822230220957885309074)) (node (lf 35737953542185) (lf 123155503644696) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 1008901980485697582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 1130504671606538262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302683) (lf 864785697394393132) (lf 108864805060676) (lf 1302683)) (node (lf 4362592311) (lf 123155772080156) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 963870384271835190) (lf 6510338127) (lf 6510338127)) (node (lf 3293449) (lf 1130522266074546232) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 118756383326216) (lf 11074084997)) (node (lf 24741897609229) (lf 117653516173379) (lf 8781713142954398154832) (lf 24741897609229)) (node (lf 59928551710789) (lf 98961147199528) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 1135030259721961550) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 3211639) (lf 90169349013516) (lf 5301854223)) (node (lf 101716973740181) (lf 711652312464211992) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 864785694911365164) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826438094895) (lf 1130504670935449612) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615582834823) (lf 85770363232284) (lf 8560027921910960783380) (lf 100615582834823)) (node (lf 516157) (lf 85767141785628) (lf 516157) (lf 516157)) (node (lf 119311441764505) (lf 11677974574) (lf 119311441764505) (lf 119311441764505)) (node (lf 135805189939383) (lf 11141341222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551816850382935736334) (lf 107214061289518) (lf 129756331606096) (lf 10551816850382935736334)) (node (lf 864796144030826654) (lf 6420241643651337650206) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510288977) (lf 954868679756595264) (lf 6510288977) (lf 6510288977)) (node (lf 3391773) (lf 1130537660042870852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 8707610875103090622472) (lf 4764917767)) (node (lf 12684992653) (lf 14227767363) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 116553870278696) (lf 61028197523471) (lf 61028197523471)) (node (lf 13282128667113555558440) (lf 123159664394326) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225023080049508360) (lf 774708756306296856) (lf 7674593209172499939340) (lf 1225023080049508360)) (node (lf 1499191) (lf 6715398552731947221016) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 117659287601196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 1130494775464869902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48929945346069) (lf 107212987547678) (lf 9076626829067826954262) (lf 48929945346069)) (node (lf 2056381) (lf 7896017197248293535772) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 8265096207105371308084) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 15838961772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 1008905279020490804) (lf 6789149506826970382372) (lf 1400995)) (node (lf 55531042086981) (lf 9297942726354516951070) (lf 55531042086981) (lf 55531042086981)) (node (lf 942147) (lf 1080969472141819968) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 1130533262801600592) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869319544422404) (lf 3473755) (lf 8560181037701221892104) (lf 79791760605869319544422404)) (node (lf 131403384938639) (lf 123153758814275) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 1008922871206674472) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 1130480481410842632) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 83571339976728) (lf 114358739402766) (lf 46732801187861)) (node (lf 135802102669479) (lf 954846689523990552) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 7896026214343152943150) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 1130485979774369812) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 105564055535656) (lf 108862791794726) (lf 101715094462601)) (node (lf 4094074925) (lf 954848888547278876) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 864791192469504054) (lf 8389402717) (lf 8389402717)) (node (lf 8523620417) (lf 1130537657895387172) (lf 8523620417) (lf 8523620417))) (node (node (lf 30239724216359) (lf 1080969474624847936) (lf 9076689898154307928120) (lf 30239724216359)) (node (lf 127008023044231) (lf 10603790366) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 117656200593480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 1130537662861443182) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1106053) (lf 3506485) (lf 6051162634893771505672) (lf 1106053)) (node (lf 127005875364007) (lf 1135012667535679552) (lf 7674737355146901635140) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 963857187447881758) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 116553870327884) (lf 7047258149) (lf 7047258149))) (node (node (lf 10201669766) (lf 3408225) (lf 8707800026287440527368) (lf 10201669766)) (node (lf 16174817453) (lf 131954482593904) (lf 16174817453) (lf 16174817453)) (node (lf 7584096337) (lf 14362001448) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930605) (lf 10402988040) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 774704902311346204) (lf 134149948997646) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1080947480969445400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 7822284274044454305838) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 1130504671472320532) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119309428007061) (lf 13086851112) (lf 130853024677926) (lf 119309428007061)) (node (lf 12953559221) (lf 85770363306012) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 12214435894) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1130517866820010022) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 82472499068936) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 117653516156995) (lf 9076770970644182138950) (lf 10920724715757726105608)) (node (lf 57729259970569) (lf 94563100622888) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1032268) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3309933) (lf 6789041407241773760524) (lf 42334217805837)) (node (lf 64324987412517) (lf 9297861658262689251352) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 8264952087519248678956) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080994218402152620) (lf 1130534357481406472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 17044108140563) (lf 954848888547205148) (lf 101165002326036) (lf 17044108140563)) (node (lf 11511056563710483300376) (lf 138548666662936) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 53332287348761) (lf 8265096203806836424750) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041812513849524) (lf 972862741730230294) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164980977407000588) (lf 1008900885470511148) (lf 134153572876356) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 10470015004) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 131953610063926) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 1130537659237564472) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 135249057988616) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 131954482479182) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59929625468997) (lf 100060793061416) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911047) (lf 1032270) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3219847) (lf 114358605185036) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1134990677302902808) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 1008900880974053420) (lf 134704738771141) (lf 134704738771141)) (node (lf 131957436268718) (lf 972862741059141644) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118208171532423) (lf 878297595452440606) (lf 101165136543766) (lf 118208171532423)) (node (lf 516147) (lf 6715389547731715719196) (lf 516147) (lf 516147)) (node (lf 119311374647448) (lf 1008905279020531764) (lf 119311374647448) (lf 119311374647448)) (node (lf 1112522164304265398) (lf 13154607172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 855771350710796430) (lf 11678277678) (lf 130856380121176) (lf 855771350710796430)) (node (lf 106115624304824) (lf 8264916051025648255006) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 1135012667535769664) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359007) (lf 1130522267014070342) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 7969822176946659196936) (lf 13355786375)) (node (lf 61026049777679) (lf 1080981565829988419) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 138546787188776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957033582820) (lf 131956428636256) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1543675923) (lf 819738699561877528) (lf 8781316789903305113614) (lf 1543675923)) (node (lf 30239992635415) (lf 95667712540696) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1008900882987483180) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194349) (lf 936833944174329870) (lf 16175194349) (lf 16175194349))) (node (node (lf 48929945329673) (lf 1080971123556745246) (lf 91270471270436) (lf 48929945329673)) (node (lf 1466539) (lf 100066027552796) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 123157382692916) (lf 1827019) (lf 1827019)) (node (lf 1139548160517701820) (lf 16375832692) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274414891845003001860) (lf 1080971125167358006) (lf 9002902910864219226148) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8855256897381701435422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 116553870311496) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 1130531064315183192) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 8559919828922833928200) (lf 1597573)) (node (lf 1035927981061849222) (lf 5100863555) (lf 7969930296323065118788) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 1134993975838097438) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8456355916) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3162467) (lf 8781623031379431981064) (lf 11476770955)) (node (lf 16107700398) (lf 1335422) (lf 16107700398) (lf 16107700398)) (node (lf 16107962577) (lf 16107044904) (lf 16107962577) (lf 16107962577)) (node (lf 110016824881924623630630988) (lf 747682759421771784) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516071190661) (lf 878300893853155356) (lf 9002749776382260445198) (lf 99516071190661)) (node (lf 1515577) (lf 10201186328) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 9298023799943902789678) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781798484) (lf 1130522263658627092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 972878684850667668) (lf 548904) (lf 114361557975096) (lf 972878684850667668)) (node (lf 12685058221) (lf 1134992876326469660) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 12214452278) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 1130533259983028262) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 7969669054559328321544) (lf 2483134469)) (node (lf 11745468587) (lf 622659) (lf 8781713137456840015942) (lf 11745468587)) (node (lf 57730333745161) (lf 95662612267048) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 116556688949326) (lf 7047274567) (lf 7047274567))) (node (node (lf 85771370446980) (lf 3359091) (lf 7969633027961332547596) (lf 85771370446980)) (node (lf 64324987297813) (lf 711652309108768792) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 8264961094718503436332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1957999) (lf 1130481581190922252) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 1080949679992627228) (lf 118757188632596) (lf 47832447000599)) (node (lf 106115288703129) (lf 711654508132024348) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 963865986225324078) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023543) (lf 1071941933532561430) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 13087637548) (lf 127556637229126) (lf 121506572181645)) (node (lf 8523341855) (lf 819741997224230942) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 12885491776) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 1130517868833275972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 8560027915313891016712) (lf 1006706695)) (node (lf 11611234469) (lf 138546787237955) (lf 11611234469) (lf 11611234469)) (node (lf 100344827885064449117683724) (lf 1135007169977434152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 123159530176596) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988614) (lf 3359103) (lf 134149814779916) (lf 95668115988614)) (node (lf 134702322458773) (lf 774702704026288152) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 1008900880974069804) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 1130537656284774412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900690) (lf 819741998096760862) (lf 127553416003606) (lf 7896026205551489900690)) (node (lf 352283) (lf 774704906270769180) (lf 352283) (lf 352283)) (node (lf 1007709) (lf 1008905279020564532) (lf 1007709) (lf 1007709)) (node (lf 1007731) (lf 16845946950) (lf 1007731) (lf 1007731))) (node (node (lf 8191210140077751713934) (lf 819754099167117364) (lf 134155988795496) (lf 8191210140077751713934)) (node (lf 680003) (lf 7084333437505344225310) (lf 680003) (lf 680003)) (node (lf 843877) (lf 954868682575216704) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 1071965573368102982) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 7969876220142187741192) (lf 11208417415)) (node (lf 11745452199) (lf 1135024762163740739) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 123151745384488) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449976939) (lf 15033417824) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 89620398833688) (lf 8781325797102559870990) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8264961083723387158552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 7896017207143898185774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177961) (lf 1130533258372415502) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573011789929414664) (lf 1134993975838007326) (lf 114360215797796) (lf 10330573011789929414664)) (node (lf 2056363) (lf 7896071240443822080028) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 12080627764) (lf 2056403) (lf 2056403)) (node (lf 69826975227967) (lf 16509788278) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125905692565637) (lf 107215269199936) (lf 8560118003799113007142) (lf 125905692565637)) (node (lf 125357547602052) (lf 864777994974527518) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892547) (lf 639048) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 1130538760896692312) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 6124958618387998687240) (lf 1597575)) (node (lf 57727112241189) (lf 117660831105096) (lf 8781623064364780814404) (lf 57727112241189)) (node (lf 57730333745223) (lf 963857190132301854) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 14362001484) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3178857) (lf 9003056017858387312648) (lf 13624500363)) (node (lf 7717953587) (lf 5829873772398985314328) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 1032232) (lf 14295916691) (lf 14295916691)) (node (lf 110016824881924623227781164) (lf 1130511267736879112) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117110136348821) (lf 864776894858919964) (lf 8781541969884674048014) (lf 117110136348821)) (node (lf 35737953558569) (lf 116558433779736) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571222) (lf 11677564974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101521842143284) (lf 16845553686) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 237595) (lf 810742501865848876) (lf 130854232637496) (lf 237595)) (node (lf 16980091053) (lf 116558702215196) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9298113876334496874550) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 1130511270958104632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 107761266884616) (lf 4630814725)) (node (lf 15772016811) (lf 10939777100) (lf 8707908152260916215888) (lf 15772016811)) (node (lf 5167996939) (lf 95665967710248) (lf 5167996939) (lf 5167996939)) (node (lf 7986798663) (lf 117656200593486) (lf 7986798663) (lf 7986798663))) (node (node (lf 94568470126724) (lf 3277173) (lf 7305577262904345001996) (lf 94568470126724)) (node (lf 93091568025196665124454420) (lf 8855148807692109463576) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 8265006130714777223212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826438324303) (lf 9396248588) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87421443301511) (lf 1134992876326379548) (lf 135249863294996) (lf 87421443301511)) (node (lf 101717040857240) (lf 774704900767809564) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691760790363645214744) (lf 1008901982499110958) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13798732086116386390070) (lf 1130538756467507222) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 990895282651873420) (lf 95668450983982) (lf 135253218738246) (lf 990895282651873420)) (node (lf 12819292335) (lf 10603528222) (lf 12819292335) (lf 12819292335)) (node (lf 6510338137) (lf 12885524544) (lf 6510338137) (lf 6510338137)) (node (lf 3473689) (lf 1130531062973005892) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 7231871349203642138632) (lf 2617368583)) (node (lf 12684992677) (lf 13087260750) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806791) (lf 954868679756480552) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282160193960349040712) (lf 138552693194836) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435940873) (lf 3506559) (lf 8560027917512914272268) (lf 5435940873)) (node (lf 9002839869819446395028) (lf 94568200896536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 8265096202707324796972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913489) (lf 10403037198) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 86866519416862) (lf 7305658333195195957270) (lf 1253401)) (node (lf 1548467) (lf 8264925057125391384604) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 1008905279020580916) (lf 1007711) (lf 1007711)) (node (lf 2072701) (lf 14496784472) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 107214463926324) (lf 134156391448686) (lf 417827)) (node (lf 1728707) (lf 8264925058224903012382) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 9298167925027583557696) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 1130538759688732742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751668233) (lf 3359067) (lf 9002893888271801679880) (lf 2751668233)) (node (lf 11745419407) (lf 15033172035) (lf 11745419407) (lf 11745419407)) (node (lf 6510223439) (lf 123151745400872) (lf 6510223439) (lf 6510223439)) (node (lf 16040943819) (lf 16912466044) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 10201096216) (lf 101164599672846) (lf 29139004497941)) (node (lf 105015777091735) (lf 8265006119719660945432) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038389123694614) (lf 819750794793762862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1990771) (lf 1130537656418992142) (lf 1990771) (lf 1990771))) (node (node (lf 84122774184073) (lf 94560953106467) (lf 135250937036836) (lf 84122774184073)) (node (lf 4362575917) (lf 1008892084880998428) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 7896071254737473241142) (lf 1810525) (lf 1810525)) (node (lf 8523849793) (lf 828752501791981604) (lf 8523849793) (lf 8523849793))) (node (node (lf 1026919682161262724) (lf 107215269249088) (lf 7674737348549831868472) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 105563719991326) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 1135023662652096584) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 1130538761970434152) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 81372987424776) (lf 1335443)) (node (lf 31338833158153) (lf 8456306755) (lf 9076734941847163109446) (lf 31338833158153)) (node (lf 57729796874309) (lf 131951999451166) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1135030259721961548) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020005381) (lf 3309929) (lf 5534662810227242549260) (lf 3020005381)) (node (lf 12282388627) (lf 702645109988229144) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7895990184446622285868) (lf 1744981) (lf 1744981)) (node (lf 139104396091565) (lf 1130522262853320712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230218758660702340) (lf 85767007789084) (lf 82473304375316) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 9298167903037351002136) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 1080959575597367342) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1130511268676403222) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 107213927022636) (lf 114362363281476) (lf 1269907)) (node (lf 4362592303) (lf 1008892086894460956) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 8855446061760190873654) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 1044936279022436408) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 127552476479496) (lf 13221568645)) (node (lf 59926403964965) (lf 117660831105102) (lf 9076843038133824847960) (lf 59926403964965)) (node (lf 42336231399437) (lf 1008905279020367912) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 123153758814286) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3252619) (lf 91268860657676) (lf 5301985295)) (node (lf 134702322573477) (lf 783709901133512728) (lf 134702322573477) (lf 134702322573477)) (node (lf 117112149942421) (lf 1008900880974020652) (lf 117112149942421) (lf 117112149942421)) (node (lf 110621361578709332567834670) (lf 1130511268005314572) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118209782161559) (lf 107212853723164) (lf 7231952420594004721684) (lf 118209782161559)) (node (lf 499763) (lf 1008892084880736284) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 8264961099116549947444) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805928259798) (lf 16845684774) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10551960965571011592206) (lf 963865983540813870) (lf 130855843250256) (lf 10551960965571011592206)) (node (lf 1581121) (lf 6715389548831227346974) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 963875879145553984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 1107993268392067099) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 9002758780282980319240) (lf 4765048839)) (node (lf 15906218125) (lf 14228676692) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929465414) (lf 117653516124200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282160193960348811304) (lf 131955757547606) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1225023080049508360) (lf 878296495538143256) (lf 8781397853597086302220) (lf 1225023080049508360)) (node (lf 31339772796967) (lf 783709903146827800) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 963864886713696300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194641) (lf 1130504671069667342) (lf 7584194641) (lf 7584194641))) (node (node (lf 31337759301641) (lf 954849988058832926) (lf 8560181045397803286550) (lf 31337759301641)) (node (lf 1564851) (lf 8264952078723155656732) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 116560312827956) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 16846258284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 1080962874132160564) (lf 8560036937906308562980) (lf 1466531)) (node (lf 46734412128261) (lf 783713205037154334) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 138551351017536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1130534362313244752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 83572078723204) (lf 3490139) (lf 8707754990291166740488) (lf 83572078723204)) (node (lf 8781505959233624260750) (lf 16107462768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 14227767336) (lf 6510223437) (lf 6510223437)) (node (lf 68726792478797) (lf 698136016694919176) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 83418980840614172431630340) (lf 734173611149213724) (lf 118756785979406) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 10201137176) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 8264961095818015064110) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 10403086356) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280507017) (lf 4832165923) (lf 114360350015526) (lf 119307280507017)) (node (lf 4094074909) (lf 963856087936237596) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1008906378532159542) (lf 6510321693) (lf 6510321693)) (node (lf 8389533793) (lf 828753601303609382) (lf 8389533793) (lf 8389533793))) (node (node (lf 88859811084653856798556166) (lf 12885426211) (lf 8560226100085774745656) (lf 88859811084653856798556166)) (node (lf 126458200121538) (lf 86866653708318) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876069) (lf 15033172040) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 1130538762373087342) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 1138821) (lf 3522869) (lf 7231754255613330292744) (lf 1138821)) (node (lf 819750800901554310) (lf 105564056043584) (lf 7969885260326791331908) (lf 819750800901554310)) (node (lf 44535120453701) (lf 1008893184392675358) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 123151745400908) (lf 7852630117) (lf 7852630117))) (node (node (lf 10201669764) (lf 3473761) (lf 9076734907762302648328) (lf 10201669764)) (node (lf 12886327468) (lf 16912769148) (lf 12886327468) (lf 12886327468)) (node (lf 1835217) (lf 15033172008) (lf 1835217) (lf 1835217)) (node (lf 62129722466349) (lf 16845438984) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321931657349) (lf 878296495806578716) (lf 135249460641806) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 10201169944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 7896071250339426730030) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 1130511268542185492) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 119309428007049) (lf 123156241842216) (lf 135251071254566) (lf 119309428007049)) (node (lf 12953559213) (lf 963856087936253980) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1135007169977614390) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 1130522264866586662) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 6124994647185017716744) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 123151745384515) (lf 8707908146763358076998) (lf 10920940896786378424328)) (node (lf 57730333810761) (lf 94563234840616) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 138546921832524) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3162479) (lf 7231763265011608305676) (lf 95118293049483)) (node (lf 31339638464533) (lf 702645113209454616) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 98967589650476) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135039063399415980) (lf 1130537656016338952) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 17044108140551) (lf 963856087936163868) (lf 107762072190996) (lf 17044108140551)) (node (lf 106115288719541) (lf 10201579544) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 116559910174766) (lf 48934106505241) (lf 48934106505241)) (node (lf 1103514964915290292) (lf 1130522263792844822) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164998020038606868) (lf 1008900880973979692) (lf 135253084520516) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 1134992876461064220) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 138550679928886) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 1130538758749208632) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 6125057697579801018376) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 1335374) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 963870381587218472) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 117661971955796) (lf 16040911015) (lf 16040911015))) (node (node (lf 86871016292486) (lf 3416479) (lf 127552744914956) (lf 86871016292486)) (node (lf 134702591025317) (lf 6420241640352802766872) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 11543347244) (lf 119311307415701) (lf 119311307415701)) (node (lf 131957436235950) (lf 1130522263121756172) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 108861718052886) (lf 118209782210711)) (node (lf 516139) (lf 7895981168451274506268) (lf 516139) (lf 516139)) (node (lf 778333) (lf 12080185396) (lf 778333) (lf 778333)) (node (lf 2056315) (lf 13154345028) (lf 2056315) (lf 2056315))) (node (node (lf 999886538786652302) (lf 13087653934) (lf 134154915053656) (lf 999886538786652302)) (node (lf 565315) (lf 94568603549726) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 105561572622400) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408159) (lf 1044943975603830854) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 8560117987306438590472) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 1080981571400237142) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1712209) (lf 8456306728) (lf 1712209) (lf 1712209)) (node (lf 15638249700) (lf 9298240000213807661152) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 82472901722126) (lf 10134659219)) (node (lf 65424633159703) (lf 783709906502271000) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 131952938975276) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192074449) (lf 1130517865209397262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48932092846101) (lf 10940039198) (lf 101166076067876) (lf 48932092846101)) (node (lf 1466523) (lf 864776895462899740) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1008905281033994292) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 16846323828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044026257412) (lf 12214362166) (lf 8707908128071660404772) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 100066161770526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 131948912148552) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 1130533263338471512) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 5534662808028219293704) (lf 1138823)) (node (lf 8486322024707295297670) (lf 13086851144) (lf 8560226106682844512324) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 86869874950174) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1008922871206674508) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3195235) (lf 9076770936559321677832) (lf 13624254603)) (node (lf 16107700396) (lf 1032259) (lf 16107700396) (lf 16107700396)) (node (lf 5839167571) (lf 1135039055815114792) (lf 5839167571) (lf 5839167571)) (node (lf 110016824881924623630630956) (lf 1130494775062216712) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117110136316053) (lf 819744752848519196) (lf 6789149494732342476814) (lf 117110136316053)) (node (lf 35737953558581) (lf 1134990677303214104) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 864786794422992942) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798452) (lf 1130531059751780372) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7969822186296669536392) (lf 1597480) (lf 118759604551736) (lf 7969822186296669536392)) (node (lf 12685058205) (lf 7896161312436369653788) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1135007169977630774) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1130534359494672422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 90169080578056) (lf 4630618117)) (node (lf 11611234443) (lf 1597516) (lf 9076897071433748742214) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 95662746484776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 1008923970718318670) (lf 7047274535) (lf 7047274535))) (node (node (lf 94567463469188) (lf 3539315) (lf 8559928838321111941132) (lf 94567463469188)) (node (lf 93089501971846011145191444) (lf 711652309242986520) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 100067101294636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574799) (lf 666609712476880908) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 10940022812) (lf 127553281785876) (lf 47832447049751)) (node (lf 864792845495992472) (lf 7895918118056491204636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287234073) (lf 8855446057362144362542) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975260759) (lf 1130534358420930582) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 846763051944411276) (lf 1135001672419401772) (lf 129755660517446) (lf 846763051944411276)) (node (lf 12953575607) (lf 86866519195678) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 105558351380544) (lf 15101321375) (lf 15101321375)) (node (lf 3211543) (lf 972885282054144068) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543577607) (lf 3539277) (lf 8707601867903835865096) (lf 1543577607)) (node (lf 11611234445) (lf 138551552344142) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947084) (lf 100064014286888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 131955623329876) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 3383707) (lf 135249326424076) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 7895981166252251250712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 11543363628) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584211053) (lf 1130538755796418572) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026202252887867526) (lf 86866250981406) (lf 130851950936086) (lf 7896026202252887867526)) (node (lf 1007659) (lf 7084333436405832597532) (lf 1007659) (lf 1007659)) (node (lf 761883) (lf 12080218164) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 13959913552) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 864790095440904244) (lf 135255500439656) (lf 303139)) (node (lf 1614019) (lf 783713201413275678) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 117660629778496) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 1130534361642156102) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 8560172030501967134728) (lf 13355901063)) (node (lf 11745452175) (lf 117656200593475) (lf 11745452175) (lf 11745452175)) (node (lf 5436465229) (lf 622632) (lf 5436465229) (lf 5436465229)) (node (lf 16040960235) (lf 1135030259856408672) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 83567984533528) (lf 9076473702282449567758) (lf 14161207443)) (node (lf 101717107957927) (lf 100065759117336) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 8264952088618760306734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177937) (lf 1071941932995690510) (lf 16175177937) (lf 16175177937))) (node (node (lf 10330573028832560988180) (lf 89620801896478) (lf 118758262374436) (lf 10330573028832560988180)) (node (lf 2056347) (lf 8265006121918684200988) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 864791188845625398) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 16846340214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810742502000967812) (lf 105564055633984) (lf 8707908129171172032550) (lf 810742502000967812)) (node (lf 1026937276495052932) (lf 864777995108745246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 8456355912) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 1130533264412213352) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 7231763262812585050120) (lf 1204363)) (node (lf 31338833174537) (lf 131954482479176) (lf 7969930297422576746566) (lf 31338833174537)) (node (lf 48933166964745) (lf 123155906297886) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 117656200593484) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 9076842994153359736840) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 702645107438092312) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 6715398563727063498796) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091627) (lf 1130512367248523272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6641530511650192507012) (lf 85766739353628) (lf 8781587005880947834894) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 117657945423896) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 1135002771931103278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576213) (lf 747682760361295894) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 878300894926897196) (lf 134152767569976) (lf 253979)) (node (lf 16980091037) (lf 117658213859356) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 8265105215404137693238) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1130512370469748792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 108860778528776) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 8456339523) (lf 9003056057440805912656) (lf 8633859947400709554314)) (node (lf 128656485138570) (lf 819754091852234792) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986798631) (lf 1080987063388209230) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3309941) (lf 7969660049559096819724) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 86871619387416) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 105564659515436) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438324271) (lf 16845471756) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985504407) (lf 1135014318951071772) (lf 7231862348601457147924) (lf 100615985504407)) (node (lf 105565532897432) (lf 864776894657396764) (lf 105565532897432) (lf 105565532897432)) (node (lf 12691792317210438467608) (lf 131953073193006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13798700558169410289718) (lf 11007123492) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8117414155484147122316) (lf 95662612439086) (lf 118761215164496) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 1134993975837786142) (lf 12819292319) (lf 12819292319)) (node (lf 6510321753) (lf 1135012667535753280) (lf 6510321753) (lf 6510321753)) (node (lf 3522841) (lf 1130533261996294212) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 7305658325498614562824) (lf 4764852231)) (node (lf 11611185293) (lf 1008922871206674499) (lf 11611185293) (lf 11611185293)) (node (lf 44535523106831) (lf 1008911876090232872) (lf 44535523106831) (lf 44535523106831)) (node (lf 13282160193960349040680) (lf 14228111444) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435924489) (lf 3539327) (lf 8781388846397831544844) (lf 5435924489)) (node (lf 9002857884217955877012) (lf 774702707247513624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 116559775957036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211025) (lf 9530466318) (lf 7584211025) (lf 7584211025))) (node (node (lf 13745439023113) (lf 89620801503262) (lf 7305739397988488773654) (lf 13745439023113)) (node (lf 1548459) (lf 95667980976156) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 12080234548) (lf 680011) (lf 680011)) (node (lf 8389566573) (lf 15570526312) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351843) (lf 98961281540148) (lf 135255903092846) (lf 1351843)) (node (lf 1613893) (lf 8855220868584682405918) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1008911878103760960) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 1130522267685158992) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151881) (lf 3391835) (lf 7674737322161552801800) (lf 4899151881)) (node (lf 16040452263) (lf 15033983072) (lf 16040452263) (lf 16040452263)) (node (lf 7583965263) (lf 639016) (lf 7583965263) (lf 7583965263)) (node (lf 15772246187) (lf 138002668584987) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 13087473688) (lf 107761669537806) (lf 46731190542357)) (node (lf 135802505339063) (lf 105563317338136) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748167) (lf 819750794927980590) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 1107970730014720014) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462613) (lf 94568939094056) (lf 101166210285606) (lf 101715094462613)) (node (lf 4362575901) (lf 10469572636) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 8265006136212335362102) (lf 6510321749) (lf 6510321749)) (node (lf 8523751521) (lf 1130504672546062372) (lf 8523751521) (lf 8523751521))) (node (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 7969885253729721565240) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 9298023791147809767454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 116556688949320) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 1130534364192292972) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 6789068426640514777096) (lf 1597587)) (node (lf 57728185999397) (lf 13087260744) (lf 8560262136579375169606) (lf 57728185999397)) (node (lf 44535120437257) (lf 138549069316126) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 123153758814284) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020136461) (lf 3342697) (lf 78074720927756) (lf 3020136461)) (node (lf 16308953267) (lf 8264843990133075312664) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369477) (lf 8264925065921484406828) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104127590573) (lf 1044920334828765192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 107212853313564) (lf 6789077440436839301140) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 1008889887871205400) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348821) (lf 11677581358) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 891797948437413910) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269899) (lf 107213927055404) (lf 118760409858116) (lf 1269899)) (node (lf 4362592287) (lf 131951865233436) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 123157516910646) (lf 6510338079) (lf 6510338079)) (node (lf 3375377) (lf 1130531062167699512) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 129751499767816) (lf 10000375941)) (node (lf 59927477723173) (lf 123156241842254) (lf 9076897081329353392216) (lf 59927477723173)) (node (lf 59928820162629) (lf 12080021544) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 16107044942) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3277175) (lf 101164465455116) (lf 43433863667727)) (node (lf 134702322573461) (lf 83567715876888) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 11543314476) (lf 134704470319253) (lf 134704470319253)) (node (lf 131957436268774) (lf 1130512367516958732) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615985488019) (lf 89620801191966) (lf 7305739396888977145876) (lf 100615985488019)) (node (lf 499755) (lf 10469310492) (lf 499755) (lf 499755)) (node (lf 123709622493337) (lf 100067638165556) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805928259766) (lf 12349300792) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10551960982613777399830) (lf 1008901984982138926) (lf 134154378182736) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 7084324430306089467934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123710025179345) (lf 1008911876090347584) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473693) (lf 1130538759554515012) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 7231952413996934955016) (lf 9597689991)) (node (lf 130303739076749) (lf 1135023662652096579) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 123151745351720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13282160193960214593576) (lf 1080981566769725526) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 149538950201356) (lf 810737553325326360) (lf 8707754992490189996044) (lf 149538950201356)) (node (lf 31339772698647) (lf 783709903281045528) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8855446056262632734764) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 1130511268139532302) (lf 7584161873) (lf 7584161873))) (node (node (lf 48929945346057) (lf 963857187447791646) (lf 8560262110191096102934) (lf 48929945346057)) (node (lf 1564843) (lf 98966515908636) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 9298113875234985246772) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703836) (lf 15973179502) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351717) (lf 12080144436) (lf 8707610890496253411364) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 8264952079822667284510) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 12885934144) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1130537660848177232) (lf 3309863) (lf 3309863)))) (node (node (node (lf 83572078723204) (lf 3539291) (lf 9076689871766028861448) (lf 83572078723204)) (node (lf 12953444525) (lf 16107044931) (lf 12953444525) (lf 12953444525)) (node (lf 7583965261) (lf 1135023662652096552) (lf 7583965261) (lf 7583965261)) (node (lf 68726792478765) (lf 1130481580922486792) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321931657363) (lf 711654507528044572) (lf 127552879132686) (lf 86321931657363)) (node (lf 135801968320663) (lf 83568118824984) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 819750798149206062) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 16845537300) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007063) (lf 4832387112) (lf 118758396592166) (lf 119309428007063)) (node (lf 4094009373) (lf 1008892084881031196) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 12214403126) (lf 6241820749) (lf 6241820749)) (node (lf 8389533761) (lf 1130504672680280102) (lf 8389533761) (lf 8389533761))) (node (node (lf 88859811120682653817520134) (lf 12886237248) (lf 9076734934150581715000) (lf 88859811120682653817520134)) (node (lf 117661100425350) (lf 1008893184392658974) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315726437) (lf 16107044936) (lf 7315726437) (lf 7315726437)) (node (lf 3391797) (lf 1130538762775740532) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p29931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa41f2481182ee2042950c6e125414d6e32086130dda198a9acc6e90cd14d5e3d387c6a6ab08d41b852e380524b8a9a9c1d10c7207fa9a8c3c90c6a13841fc534f830e02129a6c89d0cb54c9e16f82ab0fb64c9a9a5c005002a188426283eea693096c1278370a68f20ac41b534589920b2408e534391021f7a99fc83b267e19529a0c25d015d13fe27f84fb0ae54cfe440889ca67b4b7444a41ab84b606ac98952e3878e183425183e48a330f4497145178a2e158c28c47c580e21f1299dc4a507c94ce631084c525c91b1e1e786c6a66f18d427483f8a66b4c54029889d00f61e6e440879aa66705f496c43098c9201942014307860e0d741845331806e1d02997c6150ccd4b460e792d0a64f0744993532d8a06100a995c009000a0522994c00502954c9e317805903fd0ff61e883fc85b301ac20042d585b20d5416a53258b1616b42e1528f80e24a3a991c50107f91cce2ee8733111e231445d5321806e01f400780ae82a305448928165231d05460b18169225905360a8801102994c7e18d9318a63b4c7498f9171043a464298fc2210446459a98ed03d2066087c81747358c56180437b8655112a230c45c8734a637075c02081eea6332bac1908d42972b2e54896918f02b2452a5cacb95224a058488e4b9582ce056c8a2472b81ce045a392c70b17291aae39585e30e491a9e35585e10d4d4c5e46587ed91561fb23f8c8270fe14c56316865a897b12f42b95313811602aa988c6fb0c421c8a987c0a321c54c361da8300a617039c0a5530988ee02f43599116a60f11dc242847f1c0d227e40e889ea60b11bc70d41e3839e00b412081e2a607039c08e48d7811603223a1c08b01891d0604580ae8b971d042f58742845f0324117808b04c117262e5855b0b91206e46b8351104e206a468c8d11017230440543f1879e18841f8859309a2490a980c73f0e7a0bfc28952ff85fa144a0dac199036922c646288b0a5fb0aec08b52fb83b608bc01052f985c207fa97bc0130bf54bd631c83f787920fda979c3c900ba0fe2978c7d7116b22a445a52ef85320dc2976c0ef09f6126a3e9c7d3118a1e62975c6c511294ba60088017018d4b9e7d282a71e212176460885ca5cb0f3c971c03d07dd1c062fd87510e0215ca970c63b0cc54b7e1e383e2a5bb230c41a52db839e078a96cc06100fd4b4e3a892d2a5af0f1c301841d07c54b561288370a5a71bf42b952d1854e181401881e4901b180c210865a8fb70c8c3ed88c310194b3e38f8762a59b039c08c52cb886215e422540b5827216c40e640b18162001c05a52c988fa037a446c3b711191c6e0cb83a5025206fa38bc197075202fc0e044538e361c5c2fd41c983360722226c44d0a96114a277c4ef258f1e443e447659cca1dc473641218e9e1d8c3b286fb0c3617ea08dc11b00120482043c1d70076188c16381f4810b021c0028084a58b01840424789808e0faa3c3c0030f121e1a33ac675086d4b0e04780ae8f6723043d952c18c2e0fa295fc60503c54af60ec820aa573076495c52bb8c8a4a7a95cc2f90419132e2648542897712ec2658572a56f0764320820a853f0a7c1b8480fa55e203a95ad2451702028c5a5481181ce053a1ffc8a91021081e0ec820685970f441ff42bd857a0b2c1b84ef38c3a0fa245bd2b50cb5229e46188a68f1b1e3445b4eef9de63bbc2b952b5a55e225a959c62500920fb2958c88110614abe46287d287ff140c1ff52ad8c7e4a7a955c4a515f51f6602282cd02391e3e3c787d8812f067c04b427384e609b41b84873915221ca954c093018d4a9e1e883fea53f0f4420047c587a24a7a089c1130f894a9622f92a38f261f2a950c66f0d7d4a7e3268400a53b192c106420f83b2083a94dc0ed02914a660738148a49b163c9265297872606ca089c8cf110504160898105004106ce2c981b2a52b1924202c3d108094a361e8864d080922f60ec864d041d228e0cc928c90a3233c42847ab91521eaa403c8bd11451e5e3cb8806a5270e44948c74f0ec920ae462882aa51f19341065281914622f44164865919e2192434d28110c921563d388848f271e4c42a47e9918e1fa23c8c79110d14a160cc9284a51b0e240da48718a6a20ac4628870a517200446087bca49f17749278828a50b165494252899056231444b52878336067c0635285872e06d2941c6430d7d4a0646787fc8cd7177c39f46698cd2177c335527f8bd617c435f527d8bbe178435f527b86160d9413e527983b607741b85277842a45d293ac05f0102001c063525f8736497a939c7930f4a037a3ddc8210f4f231c3dd47958f2a1e9a938c2b310421ffe46387fea4df0f4c1ea8572a4db0e042c4924aa4d7123c27752698532499e116838d06e14996078816ea4c70e3c0849242a4c306d40d8838f0239497e14982ec911b066c09b81c88d8f18841f746c591861f6a066c6c50bd21b1a065c0cb001e0332412c79710491fee3cb87fa8f0b1e1444685dca4bb234c3fbc8ab0fed1fce46787f2a4b7039c01041cb8336072a92cc49309ad495e40f9255919e1f12929c8d50f9b22243e648cd919e2332928c5dd112a493e461888ca49b0e4c0da47c18f2a1f02925c195013e06a4924c0df248f1eec46387a0a48b027c0508cc68367066408581b2a48706640d9447388e64906710846b1c7d11ce239847b1c11) (ReplayFast.packedGroup 6 0x506601d81eea82f4b4430288b6a82b018c03e5413a55e0792a08c06501011eae3d587d6a81f00f40404c47861a0c1c16f8c46a81b00d43028659112e4abc96d82392661502e302865aa813060403e52cb8c5e086c0fe43e180660f8213dc27b25954f2e9e5933aa5af18b444b889510564b7496b846f07ed501e30193f326754e4e02d939284a7094ca02c67327e9500e40b8884a803192c95e53ff8e6e21fc44d53fd846a17ea9fdd2890b994fe644b8654a7ef4d1c31853f5811a08da9f9d2890ca94a8631d92a0a7e310fc96b43e1894a0f829f7c26305114fb613186cb051114de9a884e10a6d4fae2ff86db0ca94fa6178814ea6f301649bc53e78b16135299dc02f26754f9630683e4a7c700f49f0c61707d94f7e31e8666a7bb0e2492153db8766071229bc83910e614da9ecc3b703894f5e68c812f19ed4f560318080918718f4461465fa68e0fe232ec063259d173632f85cd0cb94f4e2d781c6a7a3134436353cf80ca4a9a93dc3b524f54f3687880d321754f2e944938ca793018404053ad8c5a0fda9c6c6030cb14d163228404a6874d0c9a9533b88824b5a97cd2f925e94cde30e83eca66b49fc9d6531f8b5e072a980c2db0e894bf62c781b0a5f320f43f081fca59f09dc965c64725791d7630d875c81df49bc07752bf8c964c02930c4192669497e0cc9260a4970dfc92543e3878e0f8a467c62f25f1231e01b807c918b017c03e48c1830a4d1245fc415271922be31d88c4915b0f2499b48ab877a4c7a454c0e925f9224e0e792be91231d3c967488988d64b2a0d3c195034d06ee0cb81ba8383065c0e0475b8e921d6a0f3c1cf03cd07960e781e4835306540d441a3832a068a0d2c19503490f7e1e383de87c30f1c1f043e7878e0f9a440c30f24bd070e0cb81c2837f065c0df41bd832e06f2100c1d104010fe61e483f883fb07440fe476f8e961dba413c42126751f3e41387ce8f87209c3e147b7904e1eda3d4c8270f5121864448860909b222442640039102000a41dc8811075212e455884a908722ac42147e591561f923d2c8ab0f49200646088008fc723043f14817918e205a3c5c8c70f15211e463884690f7233c43d4819919e2062404c8cf101121fe45488be8df322bc37c487b915a1be22eec8930bb921e644885dc8ab321fc2ac487790f2156243ac87b0ab1206643a8558902f21dc2ac435190320d4240ac81706a11e2e40a835080071e2c00153c78c72017422b83f6a70306649c053c58c8a0ff2318c0570c614c9629c9324a6a701749a95367882e4d9a16cc3d105b1078e30581e2a5db0f5497652f580ba4bd205ac19b016919d61e986748e2f16a438b52d1843e4b423c4c3cf0f110b2e03782ca9de70f3c77952c1879e4b02926c199249908de0ed823684130764104443787a610da0d7c199035d06c60cc81b0836f06640db41f783ae07da0fac1d703e907c60eb81f083e7075c0f943eb879e0faa33cc7530cf11d8e3a787628ec31d3c3b0475f8e9e1d7a150c1dd0541126e1ea849a83df075c0f741c78336071a0e6c19b039907160cd81c48ecf1d3c3b343ed879e0fb21f4c3cf07d14a76036929c88071924201426f83b609ba9b7c06926dd22f603888bca5670f3c95953c386ca0d7c181420b804217b410553c1892614429dfc13300414e9621093a4a77b164c08e53bb80c6076413a820aa7671b3432a487d8ab20d449d9887ca773192494f533b80664cea9dbc06525750c261e8850106114ed630e9376a4d30ed493453b3911220629d8c8850b792076031935e8fc320743f0537984324de29d7c55d0a210bbe177837087c700bc05183e2a75b190c39e52eba5d619629d5c03d26654ea6030814f001201f29d3c09301914e96019880d25124cea993c219264d4be610c92f927474bac32d53a180fa001c064529d83b20bfc94e533da67a19623c3c787106d4e7e0ec82fb0c960822106c1d9041a082c1778272a6bf07649af53238c924c8a9cac88510b7231c42d533b878e180c99d479d80a2196c3ce9394a73b1eec1df539387924e4a077d2d30ae603bc24d539b84ea235a266c071251912f626684bc87cb0f1c1f253998c02196a0ffc1d103fd4de60e8862f26f109be339826ea72f0e441b8528f83b24a3a9cac02502ca01ea9c9c4e307f14a3e17c928ea723023c2b9538f80d610129c6c60126294d7e325935e913f1d5c738479d913e1e7241ac18110694dae285936aa7171f842ee881d11254cb6037932c88070f44037850f08054e2631f840187a2019420048c58dd21992450c8c511414e1e30684a90e25204e467881306a14e162f4866291871bec39e46318c62116c1fb486f830620d601c807e8a6b20d4461886f0a694e0e0ec928e89bb05d404144d989b2157426e43ef879e0fba9c0c59303614dfe2f086c2a6fb18f4331537b806e02023d6c8c30f594de616f81fea6ef0f3c02183eca6eb0b24264872685870b0c15d8370a5f3074497c53738cda1a42927c66d249d4dc60728130a65b18fc1e8932ca6df09d495b536d85e20dc29a1d34310754dae283857284df09bc1288091046d4da609e8190a6cf014c9a853658dfe0dc2447c8c5111e177296ac6b31ce51d7635086a50eba4b52418c1d904191e363c688309173230c45c536383a2014497cc63725f14d8633786a4a6bf0bec106535d878e)) (q (ReplayFast.packedGroup 6 0x1b5631986d5083a08549e5556b85f2081a7f1c2c509ad3f1e29e83fc9dcb16ac0e04ec18bfe086c32c4eab833e066c03480ce9cfb39f43778eab1d0a017c9434eab9e9e035c7594e998d76494a73ec6ef1e9e3b540698eb29cf339f473c80d101a63a6273cce7901aa3b0273ece7d1d56035c7724fb3887a20627d7c45b1a313ea67d48fc7081610847e14fa99f523ecc20a8fae9f8f3f8c7e355698c3a00f41f64fe388123f8aab3c19d033e0f3c01e8020aacb19043315563894a14d2ab0cf45081a3d2a9c2d3850d49549e0229526aabf18ec35f46e38c3a1b8aaaec4c507d1556e02983f8aab318ac32d5557842e05a403d55559ad6554e3ba8d6caaa31b3432b554f888e109496f537189be0b6c027815726e155362808304aa9704ac0de48918b220e44448453589c214d49a854258c9a01c4a125549858e07c2aa3c0a5035155162358579014a06a4a4f953caa8715f4a595541a50a00fca8e414582820514010553f8b3a1d2c0ca857d102d549e1669526aa7b15e4a72553b8d361a5c2fd52518e321c742fd468980ea038a340c6890d024942a9cc3b70b62051c0e455378bd6177c39355358afa54b2a99c3b7026e0712a98c5b10272071a435c45f0f2621aaa97c5b102720722445c3b702860712125c7a91115091e125833f048d54b61bf809f03514d869079083081a4862371c6e326c149469288658aa570e5c3b15529891e148c25748cb8b0a232c3ad54ed8b2a53b2a8ec5952a39479e1ba94eea3bf413c8f3821b23bd549e31181f6aa3f1654a8f552582164e02a82c38f2a09548e33d92909be7128c6f955218b1e498aa8fc1092a3b0e5c921551b8d7609a2a8cc84b0f95170e2d6853d0b85545e2c69290aa2b192c104551387620a22a88c38b2591543e1c59290a4a716ac1d6873124a554361c2832d0789542e0348206aa13100c9468302aa0f20041585505821206baa81c61f03e51fee13487fb08c1520e30d94830d4954061c283c4a4a704bc3b7925303851fe63fc8268a9ff01b410354e786f60a4c18881e1055e539c12554fd8c3e07c23fcc7cd0ff153ee0fd8266a9f31aec88d54f7870a4b22a51c58b294553d61a582b0a9e70e241e254f18c46187c3b354ef845609223adc68b0b0a1d6aa76c397252152e634d92c3297153ae1cb81b2a9d3092415994e790021faaa70c7e90ffe53821a2c34505655396218844ea9c716b42e354e184920d2c15954df8c364d82a6ec4c90a89536e101930ca99f0e54a6754d98c3a0fbaa6bc58d0ec553562c7924d248600fc05380ff0041534e40587c8a9a314f42e454cf8b1a52f2a66c62107d9532e3238208a9931f0c43154c7a50a165412e9290a98b042416954c38926144a175c1fb05d553062d6853d0b8952fe2188460a97b1a7494854bba5461182469c5af1119206e3a587310526206a42bc64907f9139e05f85a90e961aec230885310ae1e4c40b87cf11a6070c273876ea9734b4c39354b78b5204bc1fa92a5038552d63988e5ca96703d40d354b1822a490aa57c85d0955206e40d876e897312e42b954ad8b4e0fd43988521091e13aaa55c58f27b952a61498812a94716b4a5154a7a8ae1122a52d49f0895528e29c85c4a943190410447fb8ff6215aa4fc84b0f7d52763248400a937188c0f85499886e15ca465c8cb1096113aa4bc4d709a6011c99b5495808a07baa49c58f114552462c781b4a91f01bc95352c9875e0cac1e25155814602e40e092c920af1e943e5502b876a0bbc13e5027a2aa40ac02e805b204d40ae8aa905700b240aa8aac04f00a2014c8aa548d82ea4c2aa45c619007607caa44d44d05521eaa92dc06724b551ee31c81fca72f1c9c3908299272d21f6247887c8feb18bc02892cb03fe0a4c1d1878b0fea09a2373c47708fe51ea332c6e70cc94f9625493e4857b001c04882bd03e9521e3c9887484f701a413d54858c5e196aa41c5f10e4d52065908b250ee22c9aa3fc8130fce0922a3ec04103e551ee96f9347a68e4bd2a2ac04528a951e62d881ca8dff0dc4150c6ff054150963128049284951de95e9269106151d600281f2a57301b495c5473808a188c16681f4a8e3219c275546f80860faaa36c02502c64982286c50d080951863129460a8d700a403d40eb81d6126aa34c5f10bc21c9aa33c0e7058a0472a32c5032519518e16381f4a8c301241f744fd89fa13dc2b940fd81fa07929a6c79b2699517e13292caa8bb131c3c4533d8c521b5422a933ca8b7185c9bb53d1808e4f42a2cc44f28af212c43a54558c32514e16281f4a89b0aa4a26545180de4ab2a27c61125bd513630781e4a8971bc4334480f85320c123d5c80f064503f63d580fca89318cc0fe5447860e0b7c62054458c7e4cbaa21c6190ccd510631f866684ab095410685df03ea07cc15c824d04e60dc4179820684ab095416081eea87f09341b8533da67a0fdaa1ec2df189550ee01982a703c950e601d9332a86f016416f81fea86b217443b5413a826225aa19c299076a0c12a18c55b0a2950be2ef929ea85b18640f9542b806a1844a1382a7285320cc3c781e4a84f12941f24325854e4b444078324a84b20c495e81f524d207caa11c62503e950863788664a83f18940f9541d84ae07ca3c3c15b01134e4c271853480570394044802b0f0d506e030817b00f91e1e1e487872725) (ReplayFast.packedGroup 6 0x1fdc13555eb966202e45aa5273a4e61f2aaf4c7950fdd579e5e2957b1661327e64f957b16a95746ae88cacabcb11c497553c983264f240c655e39c7202f469855e187520702adec0c32b79577e18c95d8abbb02e41d4958aabb743d4a859176abb307ec8bb55d7813e55ec8f395d58fda1efaae9c0cb2b3e43d2ae8d57b16c5573e64383151b3d1d0e3a180050e8157360e5808b2b39572e03692bcab93150c87e8b1b2b8f396c2918e4ca5034a0434855c58206044401055c39b3e0c5c58d558f8b0a1a2cac755c18036031aadfc14503914dfe2ef937eab7b0304010478d8f1a4f92addc2d105a601140f955b98d0a331214dc29b00411fe638b83a90ff10b9613382e5037556de9228b9aab67490cad981b4a7fb49e49fe8370ab6b0e7c1cd8be2a85b0104a1655ab873a56aaad9c03f015d56c60da9243007e1d02ad7c1fb21e556b687890ff04420854808959721e556ae1cd8cfcab53567cad190faab4f02e40e055a5825e06ea707cb911f9a383aad1d3051c71567eacf8d1b01762f52ad0cc8700ea2c6aacfc0b9017a301aacec1c90396019c0645257a4ae0efaa1fc38d057250faacdc04307dd566600b814eab2f018c1035595817616a40e0559385720dc2ac8c115036d4d6e2c9935aab1f028cac6c46f29c955c63459570ab1716940e05589873e0702ac3c0b9025206eaac2c81f077d560e1db8370ab031f3c955557f873a0e6c69a92691b455076020941ca9630e3ca58557d825e16940df557b8b1254b2382c705111d55e60ef8246aae3028c1245567909a1fbaab1c38f2485557605e8e3caab311bcaabc0a30d110af60cf82bca96f0e94a5b515587524552373c4830dcd4b5e20392d69f5f102c7d74f7d885a3df278fc4111e3d3a7e2118e9e9d8318bc760554586fe5512aa5c0512aad54f631083e8a4d716649354f798c523de2a63c6012ab13cb63078f2c87ef014c1fb54c588d654f2a59c5a52a95517e1c794c4a84f0e54a6353e986fa52ca9a0c05128bd00ce019942681db03b49f4487b80864d023a6c74d10f51be63a686f8a64f056499353d786fe4f5a7e9c3831fa54e6e034939aa89f00d4a27547b80ba51eaaa4c6232a914b8e21192e2a7cb00cc9f2450d8c8a1432a46c06129191d6e1c0875aa963164ca58546580de5192991c3d1264506ae01f81aa915b016c456554787664c7aa8bc3890365097e30f825e9f3b0afc7ce541f8092507aa7ac38b2a2d53562ca952aa8770ecca975429a9ea090a9ebc5872a8d4ece2c3939d2a8d4e1e2d7853f0b894e160da9541015d4d6e92181b50116041299ec58101ee0e0c0d352f986ea0efa340c6870d014bde2c1952c9f9b161c7e645078c92141c2024ec787265352762cec71d8a15ca277c4ef037d4bae0e0905701c14b6e2d2812b037d4b2e2d785c6a4d7147c93552ab886215fc2ac528d826e0edc1804fd38b1206a27e6c0a103510d461cd822b077e0d447e1c2dd04cd097e020825f03ed3ebe014860324c218b430193150052225c44a882b25ba0f94291955a8d7b19b435e48758b524a940de434186860d0443a486b8b42123c43584ec9f53009c30292609f3b03a41504f8980a24b2a7bec60327e64b8a7bcc5ff27653dd601a861107c93dc603080e702ea053a7b2c12b025a2f9a7aac66f0c8a1afa799ceb301a23b52796c2ad03c93c9630e955c9e3f017499e4f1788aa4bd277bd2eb03f93ba630880351dd13aae02e8eaa9dd34f9415694289dc300d430892da9da3005497b4eab8c724be274fc16525553a46308943a82631f443d681309d1b180c96f4d8980823622744c7691cc539f6024950286cf0d9c7ad4e798da6393a1b3c3671cfa3a2430f82591e5a3a347558e789d1b3ba474f8e8d04323a4273ccef71d12540c02083671cf13a2673e83671d123b447488ee126b63a7a768c3671cfa3a24768935b1e2d3b461b38e7d1d124d6c7684e899e4a3a2474682111d2139f61b38e7d2ae23c7a73ec3590ac2187ca818259008255243b18e7d0d4d3c7e78f8e849e5b1bb49c2478d8f1a4e1a77bc3671d0a1bbc0ce85610ade066c796861f2a0609640228005009207c41478ef72a920c9c19684db1e8a3d9477e814909523c4c0ab8b149def19a479f82231ead3ba67748ef69e5b512c78f4f259e4a087410b8f709e4b3df41098f749e3f3cdc1108f569e2f3e741108f749da3088c7684ef79f3a086c7be4ee98446085c7c44ee1843e088c7444ed19d3e08747bc4d9b827a06326c4c61f04be07ca1b3cd9b06ce4d6c79d436786ce3cfc1088d889b370d9c79f8f57043e36221b3c5690ade02140aa8181030e05ec1b38d9b03b24d7cab3851526b64a347d48f131e963d5477e8f451ed6016cab14d9baae2366a1b3c08502f6061c02f806300ca0d9c6cdd5731b1355dc79b43678ad215bc289836b06c20d9c30992a127be09f41858ed11e7636247708fd31f9a3f0c13282e709ca33ea6c4cf5f03362f447748ef709c60b9c67d8d890d76366a5e8c26508b64f5c5e84ed18ad20dac1b0827d0ade144c7928ed11e2e3c7c7968f3309c209947d755778076540aabac6ed0c261a92ab9cf3b042a3d5aab8c6ed0cd1540e12c9502a8c7188ca3140fd8c1e0ab407e49939212027c4c947d38fa64b42ab7c6212ab90fde20683f6aadb131439353cb84f2032a755c2751d55))) (q (q (ReplayFast.packedGroup 6 0x3672126c595250a09743b34205874a4baa0f3c1e92c1a1d3c3aa838d04720a8c14686cb0d3a08143498af503361f5414c837126923ccc12682d103d6464c0f390be8fab1a4c0f4828d0b9e1f545768c569133201c44c47d583d20a3434985cf0faa2bb6ad5960d0d3a53b4b0b47d59a122bb46bb95972bb1173eae18b0318ad079e8b3802d0c16079c3ea88070b9e111c9e89188840b5834a1381e90d262bd479d82051639448e2c18377201f03dc0d34f3b876e315c684900f2bbd2e6610a9176963b0e64b0b4b19aafe2e7257ac1e90d262c746e94aed98ae2bd4b198d768d3f07a46e9469383d209460808dd2827704eca6d41eb840a374a0f4c27f190e07a4193960d07820a1434f81eb2a16081cab2806d038a094412c869284a307a41e0832703d6542c103806d038a0a14b06869f2aca0e343b082c70d2507ae0f4828507820c9c1968d311b3e07ec0668f3b2c1a0e3444881eb0e9e461458c825104ba0dc485e8aed0576448c5cc86b11c3e02845ce4b1991221d848c182c90d9e448c5cc8b1883d309fc0f4525d8bda17cc35f41eb871a1d3c0f541e983d2321a86ec3b3078907a6ae781e89c97393407b8b9a97332e6407b8e4a9e670e341b8824d059d2c0e92e8d9e95db2c7c5768b1916062a7c35881fb014243723aecf331d0907a61c681e9078907ae0cc859529aa53b434c825d0eba0afc0db41e9ac1a07a4448828506ba0ebc94d88bd2a2a542c103959703d601b498e82592a1e15742ad851b2b3e57220f4d5ed07660a1464394cb1b3e0a640f4928ca99754bc69881fb1cca0b6c2e58e6d1cb61ac439891872996475a34fc38d0e3a1a7c3b055edabda0e349648d9e83d719040f555edabda305ab28c35d078957b66438e6d050a57b2b27c00f040d57b61d28e651a6207ecaf6564d81420692b25c565014e025ab24c3831f9958f6b1e87c8ac8f1aec881500f98ae07e468483b71aee0824a8a950b040e565c320806d201e591605e8dbeab5f02e4ad744ef891e13bab21c55f2ac559062059076ac7f0a64180426b8756367c71c826b1cb558f63d98170ac77072403381caac7301f44638039035d58de1098c8683d7198c1c681ea857b0af4062560d9cd65834b1b8dd2a74343aca0d8061000e00249d0814eac6f0a143b241eb83d6185416856358f4a1ed20f4c29903d20c140e292bd8c9601a495e41e983360a641c68137028607a495b931d049a0dc47438f4104463d62b19c075063240ca807d00f2bb658c61719106a5374a6c6cf562d80be58b403e529ba4ba305c8bb81fb15c201d40949033228a018494d81e8ac5f017c040962d800e0312b15cfd3248e0362b14d629043a085c8b25629a06208448175627ac4e086410b903cac4f460411190309c6f1aec71b56258d6638f29d0c5b12b39497618c8b1aa1d70714874c05f2741403e80790e9044643aa0f4c38d00c207a403e426b8e621aec2d3826b24ba1dba5a4c21f22c907a60f48b48abbf2bd4aef8d76ac4701a403690e6ac3f58346e9560b875e0f12af6c0b92b4e1ac4af687caac0b00240a7560180c65002ae9c0631061573e1d9838d0789564600780acaaf31f2c05c87f704cd09ae35d826aa8ef164cac853fd800a081a9cbd515117a081c0368516a5f301d4643426b817a09aa978d5a718314916133834b05d1335605d85a925d52d2601c82ce963b0814ae94719a5e21c4a2aacb1d1a663064ac38da0846358146d0420596360c8464341018aaa08c45a48e6d0742040418692f910421e9cafd410184622d24b06947719aa57ec5cd87bf0fda0ed414c80b107221d3c53b8a7319c24914080867b049208a4759837082030ed414c889107221d3c3b092910e321c742b0939727fa587c119820502020434010813b261933565cd960d1cda08c41d08cd51042573c97c547784620a1a66ac7a716923354abc4b4986ee0dd45a4423184620c3473692518742585a349d59f2b5908c67369601050239b4b06960b2c460a6434e83910e9e1a4c0cd8137251a0edc18281d906e2192c1189477002a01a492881cd0ab61d9ab11c0f10742573cb118b9b06ee586e9ce81a2ac1758343a796252c3658341c8962505320b4c38e87190e9e39b4b05869387422e6c6988e1b0d26305a34ad3572b4d1a4e1bb96092b4d173e34a85cf0d2536766ce8b98ac4b39b41d095cf2c2f2e6c70d83772c2d588e5cd80a11c35588623b961cac3f0b3c1b881df0452090ab0ed5952bff02ec9394555821257fca8e8e6a85cb495405c82e50aaa0702b0dc39124d21584948867b04ba58561b38eb3167a02846365609a6ae3f32abcc7a72c2a0ddc7e687e907225824662871f013e55e266ac0f1021e069c0d18583013e3352abfc3771c3e55fcb0b561989164c1c8c64d9d86ee367470c839b2c2f4e747e656158b225822abcc76705aa19ecabc561381424922b08d5ad294243cab07c35f04c15836aff8e6aac17066c09b928d076e0dc4182864b04623b4495e52f9877e4be41bb8b48ac130ddc7078fcd25ee3312b03c3771f99581664481fb1a65580e73696018ef23992affc7751cd957f605e8e38abf72e6c7e68e1aabf330c405c8bb2abef05fc0e455f5873e5652af2c07901765792af9c1df05a90b960cb92550fe60b9440955a78b56569aaf8cce52af62e729dfc135277d57be02f8080abdb) (ReplayFast.packedGroup 6 0x2ace5688075185509ae04c8ab3076634c4ae685b11cda367c64381fb04d52ace17281e7050d0b960f38101065a34c46708b1b04562acc1c082e5182d202e73687751ba51fee080832d04a11c7624c8572857f03c40b641df859e188c169410d8f52038a080c1e703be0a2c0ef87fb0e3a040408694d529da1d3c0f3838f0332202ca8e92852a8234c415f94050e820dc41db95c32bfa43d2405c10d0ff653b40f392850e861bbcad447fb9cda1c743ba8e6a8e3b077c6e9460b875602f435d85a708de10c43fd45558532560a0efc10d071e437460b810d071e4374acf81e703be34c4670822b1cca2c6471c44ef84562c620efc10d071e437469881df03ce0f1460b83af29da535405c86ed2a3a4a14a9387432b5a321a166c5a50a4613ba0efc1df021a0e3c86e8c1683bf04341c783c51a6202e4086838f21ba0b3464f822b0c161f0438e835d075e0b4458e855503be1f1c3e587c90fd21fdc4058b1f1833028c345824682d71f243d9816a8e3b1c7457047c1a8be0d74a86460b821a0e3c86e8c17193e34c4086860b071e4374b0580b904560b3458e8c870f961f243fb880b0f82368c34a8d8a963f31b43e08d82963b569cac38da28f8304a40fd83192489182e0f3860b071e43743e04b0983f62f8a172c0b9059a0b94643879f00ea0362559c2cd183239bc64495a701722aca2aacc190aaa08c4abc4ab380ea0d423e0c1e715a21c7658f8ab3045602e458486bb0ff11ade1158b1c8c170e3c08495052a1a0d74167862328f90d4682b80d8835700e408c410d973634c40d58391021a22443b0867b193e0a461bf809f04563494134d5d5049106ae5cd8e6b0e9209a4699839d06ee06540868c9f013e08acabd95d706a2204c3df87750eae0a443f690cd0c16090c0ef82d50356557488242bd862e0efa134c19503ce0a8c15e8dd51a1232d41c1809f2af6591413442bd857a39aa1a8c37f0f721f9c0d183510485182e1bf82d105a6077c078860a857b34c41c28195021a1d241c18c9f013e08acabd87b90f7e1fb412181df05a20a4414c82bd1025182e7e181a286a303c4af9410d821a2e6a14bd6031ba5043614b871f021a0a8c6988c9f2bc6027c1bf81951c9a4bdc134c2691cd90a5e08681e70e3a414c6df8e6d013e0dfc0ca82a304d255ec735426987561d2c11587b90f7e1e9c3e087f310261e943f6882104d2099c0ea80d90492090c35c86b700a2084c305802703ca1f4436281ff052e0d444fc87849b7f043482980bd1b7e38f43ba8e3aa0a73424699cd330eea34d238eccb519c61dd46724695875602f4a8d410d97361a5438f810d03ce34c4afe871d19c1411e21f944e8e3b027c1bf822b0e3a34943f987bf0f4a1fb406c824325f22c7c56083ab0426099a707c3b303952c761c0875b262e55c234acb1d0d2936862d8814703993676324873e963b0ecca804695870a0f141d78b9b163a04341668c9f013e0dfc0ca81e71b4208ac8c2869503f6567c06c95db00ea2acc58f874b1b392c761c281e7163a0f12086c38521ba043215ec3a30756368a086c2bd02192c6635987f88e3b1ee469242dd88de492a15ecc9f16321c7438f81e7059a08ac3a780b105ba383c5ce8b312bd62dfc59e95a701461f2c3d287f701b2099c10b8213214a434ca3a82bc9c1f0b34115837f013e34943dc87bf24aa1fcc3d287ed0486383c5d9959f04ce084c06c4e0f8172569c13380d90426322a16ecb9b075e02c4166822b032a0dfc04f90bf2b3e34943dc87f304ce0b9460d8be30e960b7440942e5a4aa0b94ad38da29a4b0dfc97b8e0e9633327c38f8d2516aa4bdc3dc925517aa34d41d68b18a01f0b943dc4d9d9b3a569a7e1d5d5048536763e387cb0f161fdc7e14c9f83ce338258ec3af163904361c290dd02191a561668c8918562cf46458bb30d2a55ea166c3a90756306a086c3852c1604320cfd053208e087c82c410d819604340f3959f193e36840cf82072a2a43d4b189622833f427c87981fb201d04361c290dd03ce0b341c28d9d221e0a64167810d262602ac0cf808d06e2567c76c510f859a567c0f38099193e36841d1918501b2464c0038005018a443a8c9c09903ce327c6d083a3230a036498980ab001e443e1038c8703f6443c10e9108a30b1e7c92a918525e239ba8c2c7a10f4e1e7c92a95e72b4e57c264fccfd1a6a0e9c64f4d9d83ce0b341c2835d07320ebc167810d2626567c64f8da1190e07ecb084c9f9a6634d45ea8c9f26ae3b92166c1e7070a188c0f982cd0012001401d8d9d0789460e2b6855f09a9403e615809f16793cfe3f682469b433684ae88da317c63cee3dc83ab24aa569a799c7bf013e08ac3f68242963b33f469a83a7163936761d783b3040e064c0c481530a761c842f5932f190e589c81991770436464258ecd331a6a2f5464f87b924aa2c66acf8ee495eb11bc349c0bd01bd07a6164951c83cf07a4b06874f03ce2bd4349867b0d3a0974146961524d2094419b4af5871a5474164824c95db491c07147d58b06403a349c1e903ce58346e9830d071a4a442b092510d251a7e46380372b211a4eb06874f1631079e0f386932c1a07a40f5869f0e9e3cfc93487d504ba4a146cf839b2c2d1f560f386932c1a07a40f5869f0e9e3cfc934828115da499c3ea838d2a3a0afc1264aedac1a53b458e47d5ac32)) (q (ReplayFast.packedGroup 6 0x35c8084b2d8146027c59650498582564a0cfd04d23b6412410a8221033d476e82682230432067a824d0490436476a826d04d23ba084410e819ea3bb47b41099066a09b478c8ee821720995596a808b170a3e2c52a83d5071b9d0a6e93c829b06e1557655b852b1821546e57b852b1b9154562bd85790aee384aa83c51f1b915406292852b1c8d53f62cc84eaa9bf14946e754db801e5662465c68b0702232aa69c011000a047aa3ec5f70bca1c9a60dc3a1073e306a9aad4d529be53b279fc30d07890d9e2b0919306cd1e2e149878a9da34c6ca4a81ae9ccf04acb1e4e19821606da692c6230e45327e2c981b48fcb4c5c3f285fa80cf019c0a54b918152041c0d74231800e08c2538c17b039123460038005018d1fee01d807c8fd7005c00880c48fcb3b4400d80c485db0e9417647df8b4e02f473342eb874e1cc43fd88d105d51e56a8e80ff28fa54ca3b2c1e118ad1a26103959700da0622328c5b12b7d026e736810101363592158c31b1ba509160508aed1f99026e14b82450eca509c04d425181724baa122c09b04fe2e6c70d8d3106fa02847e687bf0f4a4d52113c3ab2b4d089607a8b9082d74a8c230412786225762092d51307890276a4d94fd0ec1026e0808f3f1aca1d94a76867b02025354a4d87030b2a1d3c14b8389190e06647328ce106f6078414483b10136367c14983110562200c3f68247048a02641148251036d026e1c482db2592098c0f0837b14ea29c41c481011636327cad086890f2a026404e809b182e06dc1d685ab01e20adc0b58803024e04943f28003044a089c3ef865104011f8e04c92848f2b0e2470c902e82d705ac0df46899a4a091c3f587ef0fc61e5411386df0d11349636c86dd044e34943444f3f820235946438e65173656dc670837d03c257ec70d87bf0d0e3cfaa65c2752a6552a61b982b2a8fb5504ade547584ba0a2a380c6490e01517e3c587c6a89f0e941d68da28f1708ac1bd878a9ccf1aec2304e1d86260aca671c007002e047266fd51d2a820472152c7e90f160a941224b1f963e387467186871ccd2c7e58f86832b712c7e58f8cdea8475824aca5405861e495a9d0d24715e94d5657a8e38a693187c35053178032004c0625313802e004406452f9874652a2945cdd32516367a978d52f0b9542968528d9ea53717bc2fa86be8ecb1d947354e3786260aba3fdc5a30ff537563589252972303e45c84d2f8f762e62230c43108de118268dcd1b1baa34d268dce371a5e1abc68d4e378d6238da945c30f1ac9499e1cd83a11b452056a8388148a97588492580df068e152c3cf87a110a21fa423086cf0491494605d94b2a48b161cac651938cf6543a8c6d28b034546160588e698196427a71dc63f0bf53756b128e689b430edc6d042dd817a0b726dfc38b078934ce30c81f49a4b1f8c3d14c9f9aca0c7c58d4b9986fa160c07d81a6960700e408b480b874a55f238ac04928450bb609785a505da534c0df42e58c2a1c8a128cf9d06e107ae004801100f9079e00c800b015904060f3810110161d3c1c8825105320ed40f581990b2a0dc4119938485772e648c841eb84a2079c0f582bb064e0a3a15dc1e703d6349414741eb9c7604044058251076a0a641c8874f03ce02c4adb8eb305ca07ac13990bd11220e446ea8c8721660b241628761217655d4138c215218d07ae0f381011c760a0c0f58dbe84a30aec14b880b04e2040412883b90e230e440f483c485770404405828304e2547c2e7928503ce07a415d427184e21c440f391850b9e56dc64f427190162c0c8c2871111221c541384b03a30a2c0c38881e71a6546160808251077254bc2e5871103ce56dc867910f9b3e43ae73690a58e62396a64fc337217d2c669ab93d685775504a7686ef26421d048c6903301aa43d2138c1e70202202c141928507620e443a788910ec61d8473285612b6e09c415d8b1884e30b941b8957504e2431c36990ca9633375485947158592202c94281e71baa56dc859471183ce02c2128cb19193e09422e8c7150ba21c4282cd0312c0a02ba829c6470d7d40c60078005015d3b961c8871f0b221d9a01bc03727a9392e1d68ee49bab392c58d480b9cd61d946ea880a9c7737541284e19877258e4061806103892ace559803b059d2c66ad08b189bab0a0c0804b039606321a6dfc0b11a6756dc85f4d2582020e141d883c4993f04041d8950c99131b647514c7b9d4e1d5c7514b1f8d16386258ec39b077d08162d480bb08ee081258ccd9f182e38e42d480bb2b460812584c7b30f912b46a6982e895670b3c0ef81f28ff71cc43b742e58ea64d52148c143027e00820a7c3a52b2904060f38101029e0c9c143426ba07a40c410a902e84630014064414f8ff60404196814f0722079c44881e91a6202c41358ab30462027c148867b0ec20b248598b1b01ee01d463d426b81620f04adb8d3120064e84acb90bd2c5a427c05c8b092bf107a60f494d4829f053c1c2961e829f587c13582e50766079c080832d029d08c654f80751679053e6988ce10456053c2ad963b039602dc56882071a62568480190bd01b258e4118879f2c561fcc5ce86951c71053e67081b5029e027c5cd414fab42400cacb90eb217a506c03082310012053c2d881cb016e58ac5cd42e583ce0b946708ad18146386a135c26b2c3d1fee08087fb066d) (ReplayFast.packedGroup 6 0x3c8c5e88fdc99f70db41b1827d0ace07347c08edf1e3a2f447dc43fbacb60fea622c7db0096311430c86252cb63f22622c04b23c6017c77187db1f8200ec0f9825701a63afa3edc08500961f6c622944b1f9131168f1806100963c840318f8300be3b8c2b3836306d22eb47cb818719f52eb60e6830d04320b7c1808bad017631123edd1e302aa0a8c0308063189e10542058e83061a3f8c3ed835b06d23c9c67f8f1c9fc70d6c1b48f871f0233fe0c18cfe8fb70b7c10c87da9d070d6c1b48cfb030e060c7ca8cffa6720b4a67dc04b0abe15b47e2966128c2021c7f14c4fa8963d621fdcfb5080e3f62025c04b23da0fea025c04b0e66313c9598fb4989f012c215842d0d6a086c95987c51f0122ee03892ba8d6b4acc35a472f8cda1b3434846b59f5a3ec435a8fbb11763e049c18071099a0b6c95d84df0a023ee47df86290e5e1bdc9ff48bb8c5e0144b438fb90e5e225436281ff05b60b2cb318f1d05ce3efa397d5510c6d1ad61e883f30ea615c41b7856706c6157c1b481d70c463494ae787012a9e0c0c7ca957d1f0118deb348fb687f7012c9598e9480970f443a9836d0ae21d441b7856706c6157c1b481d7078e18dc30184252a9a573c38085fb0c4e191445d804b00de01ac03283fb1d060c2c13e8e7f1d1e3aa475282e704ca074467d8cf719fe080435a872f271522ee31b842503ae5534ae78421083a47b474781d10ea21d4c1e885fb0c8a3a942b3855f0ae20dbc3808ea91d363a743138603078e0d8c1b482cb254e3a0c18584df05ce313c10c8e931a4a3a9c37b87371176223c336965facd23a8a627c769189d553631b841d084210941eb836306d2188c2ee8e9b2cbe3f7c01d806501064ccc43781871e463c2caa68f99264e3e122eec6230c3e177c30183c705b250bc025806f00e201947418e8f1d3a3a8c7538e7f0c5e5a1c752866d04ca1774b3a8ea88bbb074437b82e70bba5a0e3f082008c6f1ccc31b9681a3da3a82399c1d70c3238ea31bc423083e0f1c7ec8fe52d023494b3a8ff31fea183437b82cb1e52013cb4193831f16074417386372d0e3fc4b42806b254e137c6928ff30c1a0f1c24486f70dde3fbc3b4866d0e655a1e3a986450dd61afab42ceeb1f1607441b683631fe209f41328cf7040233fc3ee86b5111d5a0eb3a836306d21f14185568185963e7c1b183691e5255347c5830105be085c62556638ea21924b31554da7065534266567f80524fc2ae7c7530ea20f44ae7567d91421c14346567b9d4e134c6f956798cfa00044475467808a519ab3ac7512ce936763a88d9cacef102c9f256758c9259ce280873cace3180c212935cacdf1f0c0d24d258ea21d3c692566da5125212692c2c71a494d0e3a8873d0e7e137c16d934325e538ee3a9875107a238eab35c04104ae1d02b34c6ef2691553e3a9857106de159c2af8fbf1f560f443804023804617fcaa75667888e4b7ab32c4c50e414d263a9874f269151ae212946aacc714043a255518bfe5542b2fd65f1f6210747eb56619f3610547cb565f8842109c7d6565d9b4a0c5c6ec565bacb6104420e8faaacb73f042058fac9f8b3f1420584151f613f167e284211f5559660ba9302acaf177c39e46078c0e128c21f83deacab180c3008fbaaca70e2c3b1564d80c6478ab22c5c109f949663109258ac870464a86811eac7b180c2059314ac670e240d7563189c218d439b562d858a4c6a77bc62f1ded58ae135822104364592277c0bf09dd589e2d783b303915896014860907c9572e020825703e6177cae548a580c200e426e450b8a16215a389c5d50e251f6e3ed935287cf0f9c452542d84ae50b2979c63925e545de16d95d2a2cf459c8bb821320655866120903e9a5f34bc1df4c9f8712327ab0bd0dd070e0a22b0ac5ad29855846ae8937a87cf4ac41f3560d834a582e42a85bcac13158c2e2560587161d82b01c5770b3254a4afed3950b7919461d98650abf7163c0db52598b1614e492c55f9a7d24d5c96d55f38c7e0ff2af8c3ad038509361ca824cab4b161cb2647c1865a1f027d4c2211f510e961d295a4abdb0e2486e53878b164e1a796c0311e59550e1be95428a1b01bc28647f584361fd2a14c37b285153861bd94e090370e9c40d44e7875a139a015c0570055311e0918c46aa1301bca84504983320b14b21904899e70e9c67955eb87420e741cd8cfea11341b420e9088abcf2b542928cdaabc70b449e882ceabc3005c08c55df86fe06a2105c1d90415576e2ce859f0b323052aecc39f25b5575e05c95e0aba3003c00280aaab9f19342fd55c98a5e380aae1d29d0a215686acf906d2b424222abdd57b09b556fe2ef8404ab770d741a982d0ab73155419b55b7802e002405755ad888e43123b3c5950ecd51de1c79476ab531094906455583361552ad3c69d1dc9568e1bb81a8ab3f567c909840d243d56862059078ab3f10642129206ab37187c35455998b2a4a140459384ab2756ec2f58720ab23185c1f755878e62373a5bdc57d0af215dc5bd55839822147c60953b386fe4ecaabfce630a3e395aabec2e1189555ee95982d49657028459555798af615f42bc8b8285770aec8b344c3800e001406244b9898612e2abac7a727ad187630e959aa09b4134aba90c501a240e2abac0d301aa400a8f6c06523c700ec04051dd822606fa826d0fb213e)))) (q (q (q (ReplayFast.packedGroup 6 0x147494e8513103a18b40258839107621cc44e86551912392431b84a30a61392631686cd1c92128c32e8fb89c9330e47a04c89a53a3174366865d1e5d14c62718e490eee14c262ed6691e5530e60b0808887f30fe41ad8363078a012c3a7870d9c0638043ba8dac8d7b1bac791465f80a600940b1807a8bfb4b7436287530ea2260463385fb0c96190c7c08fb925ea1aeca3d451b8ae2159c2af856d2cd21af21fcc51b2896012c3868d250bfa3fcc7ff862d2caa39e47c883f9112a197c9a186590c861b4c7fd43f99cf23e4402e862d0d8a4b741fc84df0b960b6c9a9865f84364d3c75345fd8a363dbc3868d252896012c32f8c5d187217f47874c399f6a39e47c5805d0c72157c2b680f109524f9426d88290d8a4b7461c92f325ea190c26f8ff10b960b6c10086bb1cad317673c86cb1a4a012c316965519123e042fe8c5d1e0539e63a8864b05f61cfa644c6cb1a4a5954316804b0ea217f446792f309be1cf42e5864305b63c349a9821b191239e49f996769cf34d3c74a4c89a69e3a02467d6550c5a4cfa32fc70d1a4a512c02587530ea2157c2b685fd09b6233c3168e790e7a1cfc26f850505b60bec32f805d19124bcc360883d04c65a0a32fcf811e063c649f2805b0cbd39e6025944b0e1a17f42af856d1a4a136c467864b0c863bfc7c08f031f1e12a473c4eff8c861c34692804b289617f42af856d09b6233cb2a862d19120b6c2e584df1dfe4bca644cd251e1a0174b2a862d009632249d68eff9076227477f4f0dacaa18b402586c5112a3bfe32a86d90da63d22644c05d0c5a0c3402593530402086c6ff86b31d4a1b6479048cf9f6a3c3c9f284a910521b1496e8c390c4e192c3218f8b1fe2017497992f509be233c2e54c398ea21cf439f84df05f64bcc7c545fda896012c3a88ee7058a0614a4a85fd0bbe187c19a873d05fa0bec26f808518723ed47508fef1f1600a497988371056095c96f84471d9130e631687510e7a137c1f9902707f220ec44e8655191230e436c8f8c9873086c9a1470d8a36512c1f9804b0ea2159c2af856d1fca3ec47f6862d1a4a134c7f5870d18723c3477385df0e7a4bfc39f4c3987e61d442b68567257e3e1c02e93e5095220a436292dd25ea4bcc26f93350b963fa4467c2db04021aec3598e528e1b34947f58fb11fca012c467870d1e1a3a74025855f0e9e15b4a3982c5292a134c7f58afb04363e1c140939e95f7319462d870b18711c367d8804b0abe15b401d808709a63fac467870d1e19233e365860318b9229e01d870d858a060431ac1eb0239146e28d84890d9618d4a25804b0abe15b44538d250e1a3ed4b2a8655112a4b744568f1d28723a54aad88cf09b63b9c2ef92b91f02086c63148cf89be05fc2a2470d9a4a1b2ca2588cf02fe1c3424e946715f63d9a622c04b0ca92bee2548efe8e1b3114301944b0d96233c0bf94391a4a18d41e4804b0abe15b43868ee709b62bec7538e8118bb4fcc9f2470d8c06012c2ef861f25721c347538ff91f224d749448ec08e1b180c37b8655112e20ac458967107ca0f7c38696791d453116a2586cb119e05fca1c8d250096157c2b68ff31d42183437b8c45105e22d462e8afb09b63b9c30f8fef0eae1c3257dcc5b00ea2bea62ec49d0952519c7874c458c1a012c9f2935d1e1e1274a3348cf9eb2012c31a86030caa225496e88ad1e29229e24486cb0c6a512c0258fe51f62180c4538f27267e22b2453cfb109121b2ca258fe50a363f1474e80290c06012c46788a725be59a4375882b1fce3fa444b8f78919f159c1f9872d0ada144431a938d18ce317444a87310d8a4d4c62082f91f0d229e2b885670abe15b410d8f87257259a42ef86bd9fce5074622451ba896012c829851b1fca3e6c30188cf1f0e318c111964d1d390fee31183fa8a37313c82984890d9618d4025860323c6146c9b18655112e225441592dd114e22b478d94391d2600a410d96690dd63a347bf8fa11f46111c35e8ebb04c6572a9b1c6cb0c6a012c1118655112a4b7445693631d0d146e30186cb0c6a012c9c582230caa225496e88ad26c61bac28d538b8ed21bac7d151e3a3c632529b1d4391e29478e025835b06c61d3c6328775078a3142829c4892896414c3b486eb1f71414e7da8f95192a088c10c8e952c9a3e027f1cf811f2a233e02e88ce9f8b00ec7d886030c6a012c2af856d010e134c7f58655112e225441592dd2cee22b47868f27058a59627a4d6691fed3c8e3a990529e4359a47f3934f1f413b9e02294529d8b3e841118ea29d07060c0424d3384363e4267fc56d0abe134c2b383f30a223fe47db8fe7175a474a67dc21726c50fee3a8874f28e60fea622c4471d892eb6251872189c2391a28dc7691d490fee8c1872080970fec959804b0a36512c5d68413081a3eb25d6ce9b080e3a52025c3fb2566012c28d8e971f56107ca258fc08fb73d34743840d1e91199631d86648a373d6402583fb1e9a106474343fb809600ec8f183fb1a661c5428d8fc91f8a021403180611e423e0c02f8ee30ace0d8c1b48187175a3e5a28dc04b07f61c5401d8d3323c6017c03080630a36102c7ac451b8ace0d8c1b48fb51f023b7c78e8fc5269e2eb47ca43fb86c6478c02f856700c20734031804b06da0da42b687db188a4acc1fd861927be22bc185851b04fa33ec2038ee71f0a) (ReplayFast.packedGroup 6 0x20ac2ea93f8831f01040f9931b06b60da47cc81df04463a6c1fb818e84f74a04173405784ae3b0a011c05700463d4213cc62303e6552401d8f9904463a6a02bc7530a6a015c31d86e90d7d015e29a827b04f210fc22083f90d96012c1fd8fef1d965074b3586231dda233c02b43f9a6923b2c93e941c84f314d413d83f90bfa4d247f7863104f20332318cf231f1618240258eeb24fa4f1ca0e88371d9220ac17345fd87f2012c36f8de687f30fec31886cb0a6a09ec1fc804b0ea618dc32186470c9659ac75c821b0bfa39ea325c36d06c63b6c756821904ae3b7498d90490161191e301862d267e015a321c74f1fde3b240208257283a1d043118eeb1fe6115c3ab8e0a8c631b2c29a827b07f2012c3a9874f01a60fec31b86311fde3bac7c5860905ce09e402e882925ba4bcc26f86c90c863fd445693511e523f943238d251fe61d5c6f546479f160d8c1b48f9f0606085c750817d275118c613d804b0c6118de13b86470d9118c631694068a6b3d8422a804b1bd909ee011804b0ea61d443a781d71f5a09ec7da86190a6a3edc35086e11f72115452585fb0c7a18c47df453584f63ed40118fad0ea614d436586d12abe3ee229ac0231f5a18dc7dc84550a6918de13d8fb50c32008c7d687530ea2075c31d85fb0c6e3af422186e9145518de13d942d1f6914d613d8fb50c32008c7d6804b1bc6110ca0e8ebc84f7008c7d6804b0c5a09ec76f8057107622741fd93eb1f6d0fee3a9874f07f509ee1fc856704f63e5411182191d2a3e0402f82750ff6565c44680ca84f714d41fc804b0bfa3a5410d8f8100d24d7c13d8fbf1f7218c63b48dee8bfb00ecaf7453580463eb41fc856706c6115422b8fb91dbe09ec7c0821904363e5474a803b118a29c49e545318d923ee202bc05708ae4eb21fdc61f04b21aa21fcc04b18c50fde08480b085cf00bcb33418f84ae4c82019c48f286a54a2011c3f90a3a0fec627862d00460fe428e804b0ea2157c3a7856d03ae134cb2a80331f76196c44a889b25ba0ffc9c98f1d031e129c78382e71d2a2bec9b3955b05460b147df84df0a463e542fe83230bbe4c020c7c51d0ada157c269804b18b500ce627802307f23ebc316804b0066128c2528ea71e220b9c4068f31112a4b749c9403387f214742b6855f09a631f4011c3f90a3a512c02587510e9e00cc0118fb51d42014c1fb862328e6460c78787291d3e059425282c7031e14d47cf8ff5042e4a747c543f7a896008c7da83f90a3a012c2af856d09a637cc7f940238c5a00cc1fc804b00463a5410d8f810d7a59a47dc8fb71ef2225496e936727263efc94e8f1c804714c431683f90a3a00cc3a8874f0c6e008c3119473058e460c3944023acd20fe428e856d0abe134c31680330096008c7fc8ea30946086c7be92e31bee3e3441486bd25ba3fdc35783f680470fe428e856d0abe134c01980230c6234cc753463180961d3c25187571be9008e1fc851d0ada157c269804b0e9e1af40118ea7094631ec6fa40238a3a15b42af84d30096192c7fd8f79112e225441592dd004618c4766939b1de9192e0258df28c6f3a4cb34821b1d8a3dfc31b8fa51efa1b2c3668f231f4518de28e804b0c4651cca0e91831e0a18dc75d453187f21474019804b04463a54b2f85310c4651cca0e91831d0239ec31bc4a5088e3792298ce950a3a157c2b6967a80670fe428e83fb289600cc7ac42e780c205d43fd403387f214742b6855f09a600ec025862d2caa0b9c7dd803327263cc4a0d82e707f2012c316851d0ada157c26996551f7600cc9c98f3100763e9410c8f91253a59a432e8ff9282a18dc7fd4033809620dc41d882b113a00cc78888a71f4a08647c896690cba3fe47bc8ffa85cf0fe428e856d0abe134c1f985670a620b9c325812309c6144c34883f9009618b49c9883b113a15b41f985670a3a048c289875106c60da418087450c861c8410c8fa31ef259a47d047219efe3e042518c388c970b9c29883f92caa14742b6855f09a6192c79e82191e81192e316803b07f2012c3a9864b0e4231744538efb104e20ac44b86551ef21b2c9418f2e8e4300eca0d464ba8363c72173c5312caa0fe428e856d0abe134c02582e70c96128c2538fbf1e3a3c1c7f1817b28cd192e29882e70ace0fcc1fc851d0ada14442af84d30076192c390941b1e69192e2b383f30a3a15b4288855f09a62074723821909c23e4a173c3f90a3a15b4316855f09a6012c9c9883910fe0b9c2518bac85cf3efc7c086f705ce58c2298c3f92caa18b428e856d0abe134c02585310c964e4c41c887f175a128c2538fbf1e0e1bdcb1882db05c6574c7ca85df1dcd2eb6271856707e614742b685111c8d192e2b383f307f214742b6855f09a6595429885110076192ca0d8f3509c21a463a78e611c8e1c2c25184a71ac20b14783464b8ace0fcc1fc851d0ada157c26996550a62144402596690cba1a4467f883b113a3de4325481d8ace0fcc28e856d0a223e9c5d68f948d230fe428e856707e615b4288855f09a600ecb34865d19fe505431b864b9ffa2eb47dc4637acaa00ec025835b06d23de436686310cda225c450863702ea0b4c0fa81ef0bbe08e412b93bb0d223ab42238ede8c6f0d8c1b483051da609d4acb45318c5a0fe4025864b253a14c49c9865d27763cbc3188ed28a6315b41f9856707f2)) (q (ReplayFast.packedGroup 6 0x59ac2ef8edf268214c2011c04d031e1b6c13c8001009610fcb3f882b112e3b0401182231efe34949f5862b1f2659d402b4023809600040c7804d0db64fecb3f40018002008c3998e97291608e47d58619009a012c3a981d707f650747e58ebf0c1210fc173882d100e077c36586d103a5077e3a9875126e63f3c31d86e9145617ea000c0231e9a00040c7c3fb1eb900068f6800080af3e442af874f0ada134c7c384a30eae384a000c05707a2013402587530ea2075c7508ea51d2a17fc36d8645078e10fc2fd86231d4e077c73d818f27d6225c44a882b116222e49f8860727ca0f7c0008e9d1d0259f42eb81ed1d1e095c98d82a3058a1c3c749821907f107b6322938300e20b6c20284df0a021cdc754418f831e3a820efc6db0bfe4cec41588970caa063e31788bb1d1d015e026804b00ae3a8474a8629031e39ec0ef933a831f013474a843f2cd639fc22c8e0880af015c0c741df9056077a0c7c18f007607cc12b803b03e608e42ff804d009607b475e84431ef2226439741ed807607cc11c86290bfe0134025843f0e5e22840efc89727d5063e01d804d0da219b40258fb50c1210fc02b81f3283a08e413d8ec880af0194a17404d8046015c026818f03be5a047e441df8c321ccc74b866503be3f3a0c7c04d00ae063c011804b0ea61d442af874f0ada075c0f68fab1f920f1c3048619042e51546928f0909b63f449f284a910520dbc2fd875714c10dbe313863b0c7a19047e78fd51f0619b437b81d10f09085e011836306d23e5c1b7863d0c823f547c18303042e55f21b7c0231f2e18640c787530ea2075c2fd836f0c32008c7d5941d130a111c75f436f8c32008c10b8f8326de507477180d11d7d07b602687331eb10136026805703da008c7a691ed2d0e3a920f6c04d00ae063c011874f03da3f3c1b783f71a4a3f443758757191e086c35e8f8287ef008c7cb82231f9e1bac0258c6086df1b640c741ed809a015cb438f6083ab086c0288ef6809b015c1b7827903da18a40c786cd00961d3c1fb843b10561114026851d1e82088c6328c6718c21ad40148e8d0d16308c142877518a101360c785ff0046012c0eb85350446196444a889d0d8a1e6c0268fbb0c46573caa78cfb1f0101362ff804b00520b9c746804d1fd6188c28d404d809600a41118169104e552ca35804d03aa3b34b358ef483ab075c311947303a914d67ca8f9b1f4a209ca398f04888b015c0c7827906de1b3431481ed07ee10ec41584450a6a3e549718f9a8a6b1d3c11187571925111602b818f04f20dbc366862903da0fdc21d882b0cda17fc025874f0a3a3d0411186b518ca25f44bf87052c4910ee31486cd0bfe012c9fc43f7831e17fc02593f91d2a063c2ff867b009620ac45882e71cf6095ca0e931b0c4617741518ea7094631ec2e8436f84f207b4314818f0d9a17fc025836f112e225441586c51a4a1f141fb8e951d4e0b9c9f28e7b08763a021fbcd251056063c2ff804b07ee4d047c08f9105ce4f9475c8f030877095cb1643f7831e1ab441584451a4a18a42ff804b087614d40e8821b00a23e240ff82db07ed14d67c08edb05ce01ac46b8eb8888b17fc025836d06c6098c13e8f891f020b9cb358eb8887717fc7c8843b04c63e2221dcfbb1dea0b9c03588d71d990fde13186290cda367441585ff07ee1bdc4c6888e87ef3efc77c82e700d6235c767436f831e17fc622427980463d320f6c02323da077e01d86ad00960db42b383632c9a57bc0408f831dc609f403082651a22073405d8bce83ab573c78141d3aabe3f3a0c7d6691eb9015e02b83fb1fb5015e0c78fad00463f043998fd90c06012c2b881d31f32008c7e087331fb2063c7d6860300961d4c322853500ae1b2c360825704ee3b0c7c2966d05cd015e0c780231f821ccc7ec81d31f3214d47d686030096015c2e641d380463f043998fd903be3f7c0c782391f5a39dc025874703da3e149c1807105b60bec7f081d3259e3f720e9c62b0dee180c1e3866d0d9a3de439a8897112a1db43b588a11056223c45c872f0d1e074c00081d50e6e10ec222875910fa0f920f6c0231f82077c7ef818f1f5a09e40f683f706dd15c67ee80571ef10fde3998fd90c06012c1fb8057912e20ac173805687ef521410d8e9b00ca50221b7c2790e663f64317860300963c2c9f2882b112e19547bc86cb24fa3f7213cc7331fb218bc0e88603078e0f4402587530ae21d441b785670abe075c3808ee70bf63f8478586450dee4f949278fdc83bf008c7e087331fb20f4402587530ae20dbc2b3855f03ae188cae787011a4a3f847c2836306d23e64181821905c231020c7cfad00463f043998fd90c06012c1ad874f06d2075c0c78ec307ee3f6c22382e71056225c0ef8fdf0c4651cc13c95492936573c6388c2515663e143428ec11d3514d611182191d3619747c243f78ea61d3cacd41df9f5a1d3c22387571c45063e0118fc10e663f647d6804b1b12010498d8fdb03e60a8c3118fdf031e0b1478584a927ca077c41788b50ba21a0c3428cc6831f008c7e087331fb201040f986231fbe177c6c48fdb1f5a180c1e3804b0e9e063c1fb8c930ea214d4b398fe08a6b531c37b862b112a0fe61fc8c2512ea19f43c243f98cfe1a2c4c1878487ef3f7c7d6855f0e9e15b47eb84d3094631ac614868b18fd077e30193e50f1a) (ReplayFast.packedGroup 6 0xf4c0e9838b0c0e1d3c2f685e5003e0054006820f019e5444193814b03ea083499780830ada26044758951142a58ac095914c819f17b42fb873d0d6a0f444c691c1236a475c06786d708aa0a0c522420f888a16b41e9838b0c0e17b42fb83c507620ebc3a2898d019f007c00a81530bda083c00d80cf0d6a0f448a891b523ae441c5e89186888b171c1eac3d329ea1d3c21d86b50b7e49bc1b386ef28963d7c7ab86d313110f4e1e9843b001a006c320845908ce16fc056828507aa0054006808087ab11141ea870488b3292c22d845788ae1ad41e891a921f211648d8445ba596173222bc6b508b6115c22a910288b743ec35a845b23790f561e883cf0fb6226493743d38be617941c49243130a0f4c35083d5087617942fb86070e52074c2d6937529e60ebc3218a85148a270c323896514ce3a644f2464388761ca42df80150036181c06286b50c8626ec4e5930914a9190e39485ad0bca10ec2fb81d326ea53cc1d785ed0bee1d1435a898d23ad0f5621d85f30bca17dc1d8827f29e61a8c9ba81d287a7524c006801b13d21964a7a89850d6a10ec00a83d307aa006c06495470c862a1452289c30c8e1aec77785bf222e11bc5154643803600540649547128a272c52a86430d661b724a2c01500360324aa389bb133e1b7405e80bb12891b7621d86b507a60f5477785bf0dba445a4cfc771149d1966a7a89850332005400d899f14160324aa38a330cb226ee35886af1375196621d86b51fee1dc49378a4f0b7e1962519c01b002a032435a8a451386191ca7c4a0ba926003400d89e8933f2614a49800d00362a144cf89e984fe02ba4cfc9cb0d6a005400d8a5501921acc05e911a8cb31ad41e886590d5e1aec4e1498d93d22a443988a6a930b524c006801b050a02ba35ac5f30bda49744c286b50eaa263235aca8b0d6a497437294ec931b263435e8a0a931b1dd4501493d8d7a280a35ad25d0d6a17cc2f689848d6b1ad4501491fa1b6085487046b5931a29dc006801b015a1ad448f84451472028449e46b58d6a247e517847914351ad600d800d015a263453b8775088a263453b925d0d6a247c519809f299e267a35ac98d14ee497405080a30d69111621d90c50b8216fc7598444931b26344ea4a71945e24cc4d695451495298623e8481141d28f605089f58a561afa4eaca03132f1dec548498d8be617b4364828324b9261614186c893070cb486e497d95221dcc5454975888210fc86449738b3616f249bd4d50992547248cc53d2592172a486d19d2b5a46ea44cc3d1079e2262483c3a911e349cc0e048cf82c6448245cc57d106915b62b683d1079e46748d4840b237122c6b058b988ae30f441e7857126c2102c20c906a8ae30f441e792050ae24862456d4030b79229e42394c4913f28f409588f091370e549484899aac23a1243fc9d5132e4f5c486487d8afa492a41cc21322d920d62de88552a85044e08985bc905f0c9c1e2481d8afa15e448f425187520942406d2552bad1db6a76869d0b2a0e5c3b647fb8de212323fcc595072e1e34a764761872a1a743b0479b872a52f23c6c69d27091db600d93848ed72e64a6484ae8ebb08ac05f87f88eb311b4a72475384f644b23a3c5910e6f1a74a8747358b52065c24795812bb11cce34e94ec836f0e5c0db42d3870a0b4a397c40d20791ca63a781990b2a49ba169c299064e0b4a390c3af06011c1648c8a0f014a2672380c2d7030a0b42370c46110a21ee236fd62922cd1afe07b960c8d7b2a443ba8a8a8d6b24dca6789068d2315a42e246078b1a1d3c1e983d50c0d1a3e82090cb01a2440a33fc0bb2205139e218846f09cd19f6943875c8cb348ec91684572235181e0cd86068c9702f484f46418c822a2a323c9650172270a321c9730172272a320ca810ee22a4231bc36f229518c62d68512887710ec50d462b876651e2313c5af0c47163c2e246078b5e15ca2fec55b248510ee0068015010210ea2ebd59f082e10b421192088ba3102420a906e887717442eb8409082e0f3c20a906f0bca17b421d86608bf7241c050899e88770f3c2e885d7082e102421d84150de241ba2eec42120f5175e2eb85d1087617741e883cf085a108c37892088bbb0f441e785d10876175c83484210de241ea2ebc5d1079e0f442f685e50bae41a4210866120f5175e2e883cf07a217b42f2842d0846198490445d5948a29543bc89f48ba30f441e7919f2356103481d45cd802a57022b6c3d1079e15b48cd8411234115b6203841d235910ee21d83d1079e15b22b8c4252c8115b62b69069081e41aa2b6c41b081241da21dc423087514d628096488a6302ec725451b87720722280c0a12949110e22191a289a7166c52544459d6e49ba21dc3d1079e10a420b920485e711540f642ef85e60bba1fdc5df0bd21a921fcc06310690fde302865887cb0e249ad43df91a64bc2173c60905cd085e10b8bb486df0dbc8a384e523690dbe27184e122a109ee13d9127094644ca13dc4a7094a469213cc4d5299a135a10bc653183907b62039347208d077e01a83e483a71634b29418f992a1dcc64940578db2227a026c7311929012e9208e64804711d47044001a56609e43e2802304f21ccc000804d01aa035c775966b1d91008e0c78001009a012c3a986db0bfe008c7c0821b1d82075444a82630d8a31bc2218ebd283a))) (q (q (ReplayFast.packedGroup 6 0x1d3c1cb92788d931b244a180bb13711c8e98b85e7001617e40ee81d700320b3c391951d015642ec85f909f21660a9c46d47ab854e4b440b387aa92072a1c3ba8a8c91b7251c05c89b085e7265446d80f5120504de4c582f3026e002c00c80af124307640eb90bb217a084485f42f3826e17bc2f381d90016004c0eb89211d6e42ec85e8eb3131608541098981051e431c8019411281e508437686e92186430486290c905e6432a490c00b003202ba09bc13713151b2605c80bd12ad0f0e2fa85ef0d924c5c49083c31272591c4844945948e1abc53e491ba04a058481d4913a50a246a476c6ef22d90f0e47e80bb12410c061a98300826f25ac09b896503b2075c1e1832b051e23b44a280d712261bc4377962b239609048b8491383b2075c41cc83922f923b6005801301010f0e051800b002601f44898339075e0f0c47680751d0e3a1493c494583b2075c135902f0dda5862489c09f01320c9c4ad8945122504de0058013026e25044b2897700fa236c03a8e871d0a26044cd895b067126061d7897d878649e24bbc329065626544cd839f06e60efc40f92552b2a268209bc1d90016004c0ee81d7026e459c946807c826f0edca9c85ef03b217e40ee8977026e1cf41854977833617bc0ec800b0026075c03e88db00ea3a1c135927907860a3c37886e9080a268481c904108aa40da4b5c00b0026075c0ec80812c5125960ec800b0026075c040916692b70ef404c892f128b0e3c9429491128a0402480c977013e2402497c92f12a3027c4d4494593fe1e04543446d88da52fa49ec37306360efa499c0a301422d3248fc5d120d123de007800501590f561d985af2c76589caa3819b0e9e0e2ca7a83c504de0f52475c7490b02205a46ec58701ee06941ec87bf0f7a212c42e844b0aae12b244fc3b9263d1b863708fcc88c7168423883f508c52266aca84752bfd139e0cb84e6906b0e242c79491106a490a43fc1cb2c761afa41ad627101e551a418c09f04d254d240ec51f091e16f49ca84ae801b16bc98f800d03911dae2c180fb0ed50b3609582cc901f022c01f800c8fb7072c1a981b48f2b16342d7839724865244aa0931f0392022c00641df8c2212940ef464182ae19023b6c06b254d03568e0910701aa41123a2c0d9248e06a2394c48f0b3213b2389c5ad27811c262cf91dd0b79183630683c71dc2079438486808ce319c4382c08f086d0036006925a87cb00341f24651801a194214dc00d05351bce00695c48523003414846e7801a4efa36ec00d0f291b5e00695bc8d7f00349ad46bd801a3b1a0a2c00d02891ad6006953a820b00340824453801a4bea10ec00d08a5048600681208043003401041ff883e411a03dc62f00a2181410e80270d6a07fc35e807b0626504ca4246bd8c0a4d3235ac62f0c0a08749d146a9a53e17a421b46a380d64132350c6010e264e6232cc03b03e9191e31c805d0dce4b5c1fb4643807a0faa320c027009e01ea303c6ab262213522fdc0011e710aae00085fb1eee3dec1558f008bf74b9c15482ad1e0914de031886e80a7014c20b85368bef10b463145f384ea55aa2f6c26500aa3bda2eac7510e9e1884b3244d3993602ec5dd445b88b6134c69486af1a59134e35d86b31cbd116e71a8d190d6238c222bc1810109069607b81a48877078412343cfa28a40cc0ab912481672b0c61f831d18b1007e0049328803738943bd8db4801b003422b8a76802b13a48d5400d802a10ec29f845b001a0f3c00d8a5d1436007c4998a910d7a1de454094cf016626b451783d9014a430222bc99708b50f4e1db81370652203a067c85d1091007e00a95210b1e14fc269947d2a550056067801513aa29da00ac43b019e007c00a800d0036134c30383d30b7e16b4063814b08ae256c2ea889f299e452487380af01a642e21e9c4d30b1a1d3c93785c706b20f4c94888990dde033c50f89ed0ef2285a2f2d2552bb1173626494d48ae35474a6e94d48adb157c2b385c689a7033c49e445b819e280a1e8d5f721b9033e06783d0849701d4070420f875e15b2105d18723ae099488340cf850a116c067893283e7092c2de40cf88b6033c10781f3071615c40678a770416119c22d820f03e6207426985bd110a1e9ca9688dd0bf620d435f887f1122268a269c4d314ed15c653b88f70a56297453885912a4515b6193880e88b7083c2ca876d071217cc2f286a5252111661d692da888b01d497543d581da0dc21e9c015001a01fa0f9c3d3287600342f281f30bda00542fb83d5016e4f6ca9988310e8a26344c79175230e08441099199283641121eac3d3287600342f281f3041617b42fb83d50e7a111422c898d22ea461c4c782152842473a22cc32b026e0c1a222c5ed002a532c41843d5a87617b400a85f700360324a998745131a441a1e9c0cf14ee0f441418a2f135a2a444e3896b0b3a45521e8c0cf14ee2a043bb8a908417033c53b8a610bda179433385f30bca007c00a800d00360f4435486a505061db4a8180af0102082c8b6857113021c1448f43d187a60f441e7921b242248d42058a0f133a003400d80af261d0f4e35a867b07aa1bcc2b683d287ab17b42f2866687a726745078687142d083e067897d14ed033e067858d041e0a14320420f8d6a10ec06785c10b1a17cc2f685e50d52190433386f2819f11142d6856907aa) (ReplayFast.packedGroup 6 0x78c8ec8f2523a513060128f6b1ede4cdc8e986450472090486793770bbe51bc81892c3098213f4202464583aa473c10a9135006207e444987d10d8a07f4131864504160b642ef83ec8c8b1bac32286c30bc20fb232dc0d1220d00ae9a79044804b07548e791351ed647240159045085a00948da865b23321e1c4a891750092518c3ca91d9230e180410d879c92a307548e78025236a1e1c8e4802b208a10b489a8605044225443ce918692a307548e7802b208a088401291b50cb6466489a91c902ca10b4947818b157d1e1e3178629230e22ec8eb465b804a46d40ea91cf239200ac822842d226a088c959917500f6505c3d591870c520b6c8eb82771179009689a91c9005641140b281d5239e10b4012862d0cb64664111941724c245d42ff8e7d23a5196e0ea91cf0c5a44d48e4802b208a059421680251ed6196c8ba804928c6476430084a724c21e1c10d9151230e01b412a465b82ca3ea2015d1c9005645d44b091b503aa473c31689510c0a44d44b2919912ce20ec44e865b042a461c32e91d71ef255a48e9496783aa473c316803d2726506c8a84965843e505a4b0d1c9005645d40ea91cf12a2318c10a89578f8a461a4a8c03d03aa473c20a9411236900ae8e481d5239e00ac20a8950805747240158951a3da46d2015c1d5239e18b4312941d219e00f489a95ef2c9a0204883918700c207440159150927f13f43b6487b898a5182162c7c5236907560ea93e3208907560ea910701a2516c86741d583aa45d416290450feb50b4867944b01ae47020eac1d526de461a0eac1d50db7512c8e041d583aa473c16290450c2e035c9bb90ce847f3cb48ec423da88246d20eac93f219e0754822805f008602020eac93f219e022c43d91d30db6085430280b71ed23db4013842b1d82075444b889504c64abc362889303ca08fc11e87f51e3e46d446bc06b11ad24fe16280d720890b1601e95ee811318b410a821922ea466401d9577010e506c8e991d922a2128c9c98089106e056c415913505ce0b148678257283124a6316963d274a225489a92dd114a4e4c8a84913800a4a9a3b3c3970ecd242619585ca91bf3254649877518b1236e8a0815720c9206e111946c878711d41e147298a3e1ca23cac001284906962c181a48ba3105c2e8478d8c525542391c59f22a91c4e29c87128d83236c3ca46918b5657c232cc6190cb119fe0008e8a854b0dec15243bba9b641621cac5a310350e060fc8c4685370e04ab84271800250fa12ac00104a9098618691da83cf32343bb8c94815b1dc4546401d873e50144054013803200740568013250a237c33f83970b2a1e320eec30f052652a20edd277230d004e0ed80ad00260eea0edc01d14e5004e056801d0016006400982810156076c49781dd08fa27bc3bd8a3483bb075c85d81d9217a431414d86f104e1076e00580190156075c494810113b2269404f90bb03c2261a009c1e7015a007400981db03ba02f44d9877b139107764f8877b14a1076e4df80bd147d004e0ed8013003224bc064909e83b7076c0eb83950d3a0982056c01d0e9e002c0ed81dd00320e2c4b286c105064c5c4808285015a24bc759909f06e21a441e08921130e25e4391893e92030e2c2ca87372b651b0636088db0762271400e89650d82026c9428099121225ac05c87cb0f4a263406f46c18d821d3c13f800b003202ac1c583b124f217bc2f381d903ae3cdc75989010cc655ca360c01d01362594360890992de1ddc4b046c192ca244c2fa85ef0d824c5c05c91031212079c84f80a114521ddc51a491393921ddc4e0490f814224e246fd4ed03cd1c8e23e89388cff0eec04d43c3817a21f21ddc3bb130227ea1ddc7830eee281a1b0c90f013e2662179c37d1f990a6e4c3897b0ef6264200ec0190b1a00741cb829b299e4e1214dc98f13fe007446d94930762509c4ab828881df028c8f340c789365262062c47f2c26581a03ec4b725d90076062867f299e079c005801d026e03bc03e829b022e237c19990bf224a0bcc04f80a3122501f62c6800b002600641a992910dde171c2d780c700fa4132077c67f03ce1634009801901de1d7c37785c70b9216bc063836081df19fc0f380c501de0a6ca6785e70bf21c9c29f93870b92004c00c80c703b2076c375827d050d0a6e2c6874f0016076c009801907220a6c94885690dde171a077d4cf026e16343a785f5002600641a992910ec610dc07783b9018e1bbc2e385c906c3002c00985bf01024132077c3610026006406483bb27a654c42d7938701dd031633f94cf03ce16343a7800b002600641c594f50506074c4b286ef018a171c2e4856924f20f041e1904d12a201f40c187228cff265494d867f151925161e090f48cff004c00c80c7148e259c4a2867e932b26544b2c19b0e9e25924cac9ff131f2a343bc8a7c931b121423a8a42927325ac495c0b924e52426484892b0d6224e24a9c6ef04c11a464da80b912a515862b086908ed7123c3b54989842a3a3a4c2c12309d926063bd8a8291c7027c0d141b78b2a06da46fc8df139a278418e88e292ef1aec05f925292d7167caeb496587660e2c93c495b8dde1722135d62b04d64604109917085db1cc417648e7832e16a4473495780160064a6780ae928f15fc27348e78862516246fc8df06260c3c47348df91be0c5c4e748db8332)) (q (ReplayFast.packedGroup 6 0x224c4158f751d1a18bc0e88073078e020a02cc027239e085401291a7006a4abc449860303ca20ac7ba8e8d0c5e074403983c700b2474c041d3f10d02111c3068491052a043437c40598d96009c8e782150c5e00948d386030dca1bbc8eb91c10daa17b4867940d220d013e01391cf005700948d38603290900a602e8025234e009c8e782150c5e01cc7b48f6d0052470401593ad25e6013c44b938d0d961222027c5a1006a180c41592af1d1a3dd444984310afe123c1f1810d0ab100ae01a82150c5e20dc41e883b255e1f8444e889328f64e3411c93ec805300948d38035004e473c10a86030c8d009e0149045005644d422b808322ea009c8c39199042200ac89a805900524114452944722a100ae0139187010645d402c8025234e00ac8cc82111d2250ac77487d12392476496e8615009e22bca2591b523ae3c5c8e0402b80b2020c8ba8025234e00ac8e481df105a201c95884a501e200ac8e48027230e020c8ba8025234e184402c81d1078e19a4a2586cb0dd21bb48e091d723a617242dd8633087e19b46f888790d1a136408086f50eaa0b92041c0590052411401291a70c3200ec9c491b501a6472406a913501ca061c04380830cce476402f863b27ca441c9fb91d681cb00a482280d3239250e48a88059004e461c8cc830705be35fa06ac029208a034c74191c881a700a482293890a3a035489a945501a6229428b40d58db6510c31d91d7005241149c491b500b2009c8c38025234e115497a883710560f8421f844123a6362486740d3a332009c8c38029208a4e248da8639291619641c68059004a469c7b7947323b2128c61c91511ee252349e1855480b300a48228025234e01648e48409271246d202cc0d322ea186411e8027230e00ac8cc8029208a034c8ba943922a20b7c02c948b047200ec30c8025234e101c31c91c10cca57bc8eb820b04021f74450942d2aee433c8e984470c121b3c9b940d38056466401291a7009e46d420386da809f00948d38035004e461c1088029208a019431f932d10de4cbc8a8913523b2056407284a901f900ae0158029804a469c014841f0db500a60139187004a469c3fa91750426512c8e080d7219e4d648eb8029288246d422a8eab03da098c8e986ed04ba0a22014c027230e18cc1098025234e184401481d1078e184c30a91d323b207fc21f86d10cda20a441688330f0a201c3c7868d0e0e079201bd18723ae082ca244027a896009c01b90cf26de441ca2580d32381009e9b780d4804b009401391cf0093185c016c04707d9009e012804727a247643008049009e073c0169045256645d4013944d255e225c0ea94d923a61e348eb81fd262a07d20fec41903eb22ec8da41d5a56645d4027802527a24764024802d208a009ca2692af112e1f5c45a82a9093a131c350842d239100b60e78025008e018c01691750c4a51840fa810f010500b60ea91c9039e013c024802527a247640fe802527a24764a26802d006e433a0fed2af112e22fc16241d5839e14dc01241cf804a51748c38025009e012402391c9039e10b420a9045236a0194ab493b723a6475c3c688950d8a4de426e9150809f013c8cc41cf8092318a027c04f208a01240e785f72391073ea2e8024809f115c0124049804a013c8cc804922ea088410a904507f2461a024c6251dcd00960ea91cf00924664012804f8446086411f4025809e46d40e7915103fa01248cc81d5239e44d401291d910364c9c11fd045230e00f49ea4025809e46d40249199004a07548e791352672131482294610832197c3e99174839f073c0fec02503aa473c302860122ea21ec8ec41cf809246640ea91cf226a013c8da802510364eac822404f8092466401281d5239e44d47b5804f22ea1e54a309187098a4764993813185964542027c025009246640ea91cf226a00c410f804f208a00f499c91d9266645449938159230e52243269176809f013c024919903aa473c3e29187098201ea027c049233200940ea91cf226a3dac316862f0c5246d48c391d70f2a5194266865d04ee45d48a884df208a22f4968804f02ae039416d8130809307548e7804900a318b43c391b4809300947b58051230e17cc82281cf22ea01243128255283a01a432d90ce839f01448c381cf03aa473c01285f3208a088489a86c30f5e4abc796956f23b1073e0289187004a17cc822823f259e475c0ea91cf044207f486793b523a619b43668605226a00c40e7897f07ee225c957888f1e5a079437a91d905461884ab6423f83aa473c1109135004a01c403691b522a210643208799255e4d2c11f45f3807a061ca0a41fd80a2461c012913503fa476499c90450c8a22dc32080d122a2441cb1185f28c8b07548e791350d8619143d741fd80a2461c01281d5239e44d479687d10f5a07f401586c3883246d49479383099a4dc48a841fda26a3cb4957889703aa502c8e7405183aa473c89a92b322ea08543ce904500a21b0c00380050086433c4a891d91e5a1f4436281fd01a2098c064910692a355bc01248b78f32191695786448d874acc8ba86c3004a22dc8ec8621098a0fba45bc1d5239e08543029135116e3cb23ced34f00491b0e9599175004a00ac260c1d5239e08540fc8051083210ac8da91c10982001c00280432576433c32287d10d8a07f413180c90415191601291351e5a) (q (ReplayFast.packedGroup 6 0x14d649d85351525115e22b8923149a14d61e383cb0a69195603b891701ee284a248c49112d1194634194a68c8f065449146458aea171222bc457126a161c51845018a0228022fac3cd079217d2320c79109d914062808a2c8c730ff495385df000a0fb22fcc78928de57ea280c5f90b9219042fc86390c4e1402320c6410bf21722320c6450bf219042d7862c8c83119c4b483a10c8119163228a8e8c73119c31c46458eea2a22280c501143917be2d585ee8c830704524463b92da0704526463992e2294c1cf81c08c6729a4317c52711e918b62c685c48a03140449d462587d60fa4002942e8c0740ec8cf86032355070605d81c08bf317e4547461f852251c2280c4790a0118661e383c900ee10ba308ca5b14d2168c3a583c7079a0f241e585cb13ce1cc4275886710b6205c25681951f7a03c4498946f25f917de2d38a3a85b70b6c2fb460d8b960092302c3e91de618843af45f98c0a1dd42fc896914fe286454484790a0224c4a7686ef0a9118163a5851d0b561dd430886050c1a296a308c1970a3a17e41e383cd079615fc40c87b910b212ac3818a7f1512533ca6a89ab27ae24c2306c53911ea180453446058a7e296a301c03d00ff019403f46018b4a0fdc96395d88bfb244c1f545fb86ee0c749ce93e88bf31de454745f78b961cc401245f58522219c27645f38b120f1c1e684ad01ee23d22f7c5a712b117b64b881db1275179e0ed89308a9316bc2c785c68a6f02644514501878e0f2cb0385870a0107061e483cb0b524a940e044b58b560eb496d852309691376a2b844a894716940cb83cd0796148c47584a289b30f341e4873109e913062d5876e896b1f243c883f68963296408a89dc8947219c1fb44918b5216ac52944578b12161448e445587920f2c05d845e88871694220c3f710da1f3c22c443f878e074c381836101e252ac48e43f9a95e21da1fbc3cd079204ac27643e58e06074a1f1c4670b9105ce03a831f02e50f861c292ee86c312c42a484b485cf0b9c05e80b918110b9e68e80bb17ad0ae6b0f82b9058b1e043bd8e748573587c15c8ddc858301d40b8963501c50ae63b98dde855b22ac05942a9814224acaeb4295874653ea148c3cb079a205a13bc43103821f1c3e588470f4a1e4c22580db081a117a12cc25906260c5c6a1425995d60c3c57b40559bf214a472340138026015212acd651c9a1c2c735423f8c02206a11ec5af039e072211bc6ab232d08761cb9598841708ac30542018b0e492a0ffc22b2b1e559c14d41fd89ca13848ab41f98202351204bc233012d07d61c981b483db455c8ad84e122b10796156871903c9002e005880e801b002c00641df801621fa0edc00b1069076600583e483af002c32841d5801638ea0e8c00b0de5073e0058290828b002c373413780161b72098c00b0dad048600586be821b002c0a2410580161ad207ec00b0209039600586bc81ab002c10e40d380160482010c00b004102b69b28762811306bc0d88353010f156c0e440838d761d7202ed1df00ba47bc109909080bb088410a905a80b31bb4a76401d86e6007202ac975218100de18d93b280334ef40d74013921a25d4221400b80aa004c14282830bea17bc2f381d9001617e400c80830fca262c09b80370156017402c83612b5e264a02cceb300b20f04490405d826e07644a0894311fa01744a5403780aa004c04185f90bce17d414185ef0fca262c1c486c903b2075c87990f1006e08444a240839316015400982850766066c0058019010602ac497805881070ecc0cd81d900160e24af692790ace17ec79e81c90426506c743405d813e07ec85e401393fe004c481405580aa29f202cceb712fa248202ac0ad00262a1a028c3b90b5e57dc313404f8172427a01bced51db249e201ad41f008a1362014ce271f9a2e9a013d3832b85009601291a7004e473c014840b084a46d482280350f8a47b40ed4035804e473c01291a700521094822840b236a00d48f69174806b00dc8cc8029004a469c01391cf081646d401a8425208a019421091c90f8a461c437913525a21f443629437026100de01391cf004a469c0148425208a1084027402b8bfa0722014c025234e009c8e786031ed63dbc014904518c6088c10d82212332461c8ba802b006e474c0288655112e20ac17390cf0082095c818825480a33dbc7b58027239e088c8cc821b230e08848ba80370db2474a01bc61f04b2540c0f88007000a0b0415c820d04e617a411b82ef040d00d60138787239d00ae0138051239d00a601a802b236a00a48e48027239e009449491a68053009c8e78029230e00ac8da964d22ea18b4031886f226a4d3c4b29198806b009c8e7803522ea087c8cc8037009f4d3c8e440378052461c01391cf006a45d410f919907f244d401591b50c5a00948d3882710524b749c9915102f64b1201ac0292c9a461a015c957005300a48ba8027239e00ac10c9199004a469c8f6934f236a02248e4402b805245d4015957723a500ae01491750076009c8e78025234e47b4af791b50102441c015882b05ce433c12b9030805701743ee883728f602f49d64029804e473c10a8029112e00aa014c029236a00948d38035004e473c10a92af112608e402788950d8a016404191d307f607e49db82d9220e015401b4083804e473c10a8025234e180c01a92af03ca) (ReplayFast.packedGroup 6 0xd243c08a8886932814182c773141106fe1e483cd0b3213b443687b70f9e065c30081bf069217d42ba8931037e0e640de80bb13e64f741c480f11e7e05ba07ec0fd27010a461c483b303bd02261078a8f01120a442bb85a30e96127426f85db078e0f342e985d90922110c2fa8859095a12ac07c81570ee61ddc3b4870f1166201c346830501b60f242a08361244241e401e94d886c30d84846908b268a0014a6c436180ca56fc28c430581b60f1c1e48541242a481c83682d380ca4d12148c49d09be036c2a08f5281132a3c23e8088810f0ecc04393dc811315dc2d183c7079602240e0c0990896211c9d840898ef6022448a85770b460f1c1e685bd110a216c25680f1036e1dcc3bd8a04811315dc2d181c10b7a15dc2d183c7079a0f24441888510ca216ca7e84ed095a12ac398812301e203e4381808912220b4c48541c1838223fc942877312d9083e06d8a748383036c1e683cb032e169409583f710da1e443e784b5037e0d2443b857714f5036e06d81c114de0a4410781c108d2140422083c90796287449d85ed0712294c05d94b710d627ac09592c911f5033e1e383cd0796033a148c1c1088217bc2908a1c841f17bc0e0820f0b4a0a441b08305025623ea182c5010382083c14885a506c204bc4f583af024611042c1819506564b24a8883551526184418243618882160c0ca8501078e0f341e484ed0bea219c3a4885b15260f9425542918882148450c420f943211040e0852112e20704234850108820f241e595472c4e02dc091886b14a507062808441078e0f343a5844d0b460d840ca85830922216410782910a42070422184ad0956048c39880f101f61c0cb13894d05a62522148c5a30e960a4443385010882253cb1381230382136429189e311a623a2107c44d0b461d2c22083610b06065414887c709221ee428083ad25b6083c474880b1732278ca7b89d2841f0d841d6844d0b461d2c2208583032a0a443e392db0922216441f81a108d214041e383cd0792148421781c1088612b40398123025e1cb407880fb041e062419689de86c30d8422685a308d21404220843f08aa1174506891d0a42163c0ed84eb12aa128c477445d86c211342d1850108820f1c1e68465032e1174422884910ca217429a858f03b64f744a780f10a4212b229ac50108820f341e4891711fe14844c2962688bb11a428083c707961124225868308b911961b0844d0b461d2c2348501078e0f2c2488535108a1124225845d8d160264a49892d050a241222ac501078e0f2c51889352926076c04c896d0896065c2488844887f11342d1874b08d21404220849d078e0f341e594f50cf63bcc21f8521141a3d0ca53443f8a02074c38194f50cf6168c22083c7079a0f241e584ab10b2217c4328491109613b40cb84490246589c4aa4361889a162422085810afe168c28083c907960d84510891d1462076c141843f12aa26dc42c80bf0d7621442324361949211342d184690a020f241e5836110b2214422f845d016e1abcaa3845512c50d8622683610b1311042bf852114190d8622085810aea14041e38a8903a61c0c1b080f127ba24c2226c74b0a02110406d8589124e11342f3857f1449179e06d850103b6257c0cb84690522214c22a8a3a8b131d2c23485010882036c1e483cb032a160c2c4829110a628ec22e86af0d76299414189bc8b13036c2fb446988d211042bf8a2c88d32864547846708d2171c2d785970b9214742808441093a036c1e383cd07961d2c2f7854509d624c40ca8877088617d442e872d0e62048c25689e701f617ca275c50108820f1c1e683c927ba0e2407892c9095a2164432849109d6065c398894c88d3119c2e4851d0b1211a2107c5010882236447280fb041e2382234c5e708d228da308c7490e5a110a2f3c479144116262c7858901b6179c2d185f68bcf179c091893108820f341e383cb0e9621dc42e84ad01f617bc221872d0a02110424e80db0c2217ce10789de8bdf036c53445e781b607045344589832a2474234864689230f341e5874b0b462062220c441151d110e1e683c90c3d110606d8a690a0216242488443089a296ca8b8a190c5e25a422088f48b13110c49844918886179c280444d81b6168c2d5892703b6257a221c44d08861d2c52d84910a7e172423385ef14591136221938714b5110e28081950e96036c50c8a6911ea18cc2d1844312d2589c1ea8123151216242fa41c18e96168c2fa40cf8afe112c06784ac81b728b450c81c10a02036c29e85390a3a0f1c1e585f311e6186442088470c8a2494a498099089611342c2867b29ea297a322c3c7079602842c3844a8be7140406d853d0a3a0f1c1e6857f0ca2217c25680f1295624c42f986448ca328640e0850101b614f428e83c70796210c425861908960264050949311b1070632881c11419194623c8471144119162c1850101b614f428e83c7079a12b425580f70e06074c47c44558b521152301cef32ade1d7a2f7c58709b914d61e383cd0796161432840db81b6140222bc5ad0c4507062378a1081b716b431183e3145a16b41e383cb0382551ca1d80b70c5a528c32284570142112c42787a90f86036c7e995a50caa23e222bc3c70792245c49288d900ee14b430141c18c5a191429a874b0bde137447f83ad0382115a26ec3c7079a0f2c0ca80a109b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243a1eac8552c0d0f2e73083f707aa0f2a228c03d03250f2e1e583f708a20a1466d84b11c29146635590cc87970fdc1e583d5850611421e5c3cb07ee14bc5cb83d52a2e548404486ab0a3114be0ed8b9687ef0fdc6e7452186a6573228cc0cb08924412280cd750b96561c01244f589121522044c0891ac113ae1c98b9089b30e2444684d92a6502263858e468007000c044444988922f4c05e8c0489bb4d5ca9a44db9a56336c60987231c290f2e1e58e5a89b3156cad844b5896a028c0508b46896b330c04f8b7c896702dc44f44a388de02ec22143d587aa3982248c085033d0f561fb83d4890b4954609839f18265654719445b863a358214fc751053d09de05d846f04ed10be1cf8c128113022443c40038112000a1eacb17085e0f546e7444d8196116c066844d18250f5622883d5172e0a0c70a96490f72495442884a3096212441428484896359243df87ed08ba34aa251d6490f722144050819b0b5e0eccaa39627050a02c475b959d000e0244a6d83e10e5642cc07a8d531ac61f7c676449197a630543ef8c04890b32741138cdc88d35634719401380262432232c0f501ee356222ec22b0535115605084790a5a2372217c3d5085e373ca49809908a20a0c609844908aa392c3e58e151a5638cc3c987de88ab11246968e171c6a0ea42c285a908de09dc6fd44519cba1dc4731444da206112605c80bb1a31110e9398e4a88830214835443fa8de1e2497e423d871e08f2217c3d503b6373a1fbc7751cc50f966cb85cb21d600921eac3cd1cb50f4635591c6879b0f2c730434988ea0d221e5c7731cc50f2623e85bc878f04a4384436181720ea42224349890a38c2036d50b040e01b49ed43058b5e15c4316423d8b1e5244921803f076e08f4045931e84df54740059284841f165439b40bf8b521acc05f8717254611b20e6c59d037f11ac0d6c4310e2e02fc35d94ba81b716bc1d9838b07aa0f44316403583de526c01a40898112083c2be83cb079a2a3c2ce81950e96206442c80db0f8606fc0d681cd145a0f1c9eb89ab0e6e1d842c8870314b612ac2dd84dc839b2a3c137820e835b0d24107416fa93e112206dc089041e15f40ca83cd07961d2c2ce85588113036c0448a74821b16c408681cc822b4b1c27a4089926202241fb83e501120fdc182808906c20fdc547811501d20f1c1e4951d250a550407f816f2a62022c010806b233505be2ce8969032e06b208aca5f0a56147c47c8a6d02de0e841d6811482df1dec502943b02dd06b694294ed0c3a19eca6a87030132547407883c7079a0f2c7a385b70b762064a2c885914460f1c1e68577096503a60d6953d01d206da1fcc6150c261d9a1fbc36115120224a7588f50a5e28621f2c8f50a56296a1b0c773151d0c16534851f14b507062d884930b2606640e381cb0fb604341b1939081132a3c1078773011229a4547820f126206fc54480cf038225a2137c77714fd070651681970b2a16743a583c7079a0f2c2bc8819108a53b433d853708a106fe547820f0ef628020d6c04727a253643b3411592da50ec502410b854e463a083c4930b261c7c772811528ee4ed426d40e98c3a1d9a067c5b10c560ecc942951d00160722044c931041e022407480cf2a3a16641e383cd01e2042c1378a23095a216c44283610b79033e04480e908fa5474078810b250a02640678a5a81d30704182820f01d258cca8b81c107ca1d2408383e50e9206b40df836188ea28820dfc599079a0f2c0df83f912a906fe9ee855b07920f2c04383b30396048c05b886b144106b62cc963301321d241e383cd07920f2c23e844b108a2124432881910ba1ca40cb84ab02461c0c38580870f822522083c59901320f1c1e683c90796288c23e844b108a219440c84ed032e048c1b040e9838203c4083810b02120c141fb8099035a10bc0df842f0b320ef4074442f81b6295c51380cf08de2902182c0db060a27e43ba8a7a860b1e0418243f78382036c1fb8a270ee628da1fbc109021603c41f280db078e0f341fb8a5713b612b4385885d1192026c3ad8285134d0fde451855b07ca1d241e683cb0b3211f41fb896907f3065c45643f7876607240bb95ec8383036c1e383cd146229e423e85990af20704078810b14be57f425641c181b629e42bc859908fa0f1c1e581c10b7a2214423844b014626bc1c981ae8383036c53c85790b3211f41e383cb03810f9606d857b0b0a289a137c0db04de295c2bf8a2684df15dc2bc8a2282df293423a863a81d315ec1e3816f01d21c2c7a186c71ec505be1e383cd13a24f7407889d7095a11d4afe4121877204c40e240e98e920f1c1e683cb0b021c2c1fc408991ea24c40b7812b041e02240748a010f02296c4b4812d02462a244f393d9072e5474090806b04dd0d86043895c81d3048c09580e884df0f1c1e4826e81d30f1c1e48969076607140e4855b0ace4f74451803f011603a40df81d900d609be8cd84c7235506fe52f877314c503a61d98389033253b4a13890104de0a241b880e9026105be1078599079a0f24276886d0f6e06fc498816f12d257b4186834924ca54721a4ca8f0ee62a220b7c089041e24c41e383492a3a05bca6a89f7126e13448cf416f87920f342cc84ed10da1edca8e80f102de5504a7694d5072e0f1c3c1831d09620fc47a38f430bea1bbc2dc919c8693) (ReplayFast.packedGroup 6 0x391467586b50146229c3d045fb8ef61afc2bc839d164e2e9467580a50bf617dc4488d6c8d7f1e0c3bd86bf0b36391235fc579164e2e94739879b0b2210bc72b86bf0b791b0656393d715351afe42a91228d7b07fc65b46b581462bd2350c01b1b86342c2508ddf041632da34cc0a513e91a4e2bc87a10f4a211c443844f0aa616f20fbc6b11b8101060fb8045008206da086d50b02191a3695e85168cc30ebc41743c78a560f1a086cda12c9e04321fcc3f90cc11a06250827f04b919b65938777164119ae5928773164d199671f8d370d7639ca317c62f1a75194605c80bb1a3d18be3b98d388bef39145d285f71cad0b9e317851684bb12842d9828504ba122c239943b019619ac87d425d89420a1423985b30916097487490fb0c5609c630c8d1f01762f6212ec4a1050a11cc2d9848b0ca20e1c7a791bd04ba032c1d99539078a542c19a82710cca079a12ec28521f618ac82682e704ba1b3c8dd466b85ce1ddc2944665907240e232fcac3187e550c59f465b9c4a19663b98e228cab10bc3b98b250a563952328c4a1050a0332322cb7b1ce638845cf86451c9d191e05e8bb08c8b167451e463b8afa27d231ac55d0ab6144a319c5e30cd504366d093fd021918be24b873e89ab00f401c84d48c3f018403294c28c3b11d423e8d4a8c0f1f14a4e830689af181c26b452f817214ba294c61d017214a230ecc0f017a2f7215dc01700124c4c08642118576084410c8b48842345c410891808b77057480e41d784620ecc2d8819b0392075c04984fe82a3054480e903302ce40ea254c753238e12a48cf452f81763482261c59f022625aa08ec7eb09860472294c0bb1a4512862fa85290a5e184c34e879b112253b42ba801b050211f45b88dc91bbe342c6e1859d0fbe10c442987932a7e1e9c44395a5094216f2297c5f50ef614bc12f801b174a3914b0380a10f7e1e9434982811a7514be39986128a5314bc30983810bea1a74a76879b0b22350c5b88dc91bbe16742948dac8a5f17d4140825f0ef617d4309879b0b221a74a76801b1c8a2e942dd852f1a75186605e86158172302a309c5b3057114a62be85291161184614980f51c391806216842120d517d62fa85f28bef166c4fa45f58f061dec73945f39bbe1ddc6ec45ef846236822f6c47d16f102d605b80b484a7094c60f45bb9ada16ec72b45e78afa15e45c045db9b6a02845b845bb97322e922b8c37906ee2e9a2acc5590ae2102c3974571a35a109481b4559a336468420c90348a63067438e45018726490a26dc69928d21d9a26cc4d904b309646bc44d984b22bbc18e8d3e896b350c6ee870b1b9112ce2ae9430890b0a64185445387420eac679435f88ea0d7a224c01709325262054c0a7015110be593852b1cad0f962bb85791c210d7e23e8e0c82830d7cb1d8452826316c41dc81cb03920504098438188ea11f46d7425f88ea11f4704425398221c2c5f041e998421dcc60f412586920a1416e405587960b741c5874f0332165402a81252a2e498c451951d2a1e5354964825f1f3a54dc0f482830e6e094c104837107020f0437786ed0b92060c0cf8c848703136c1f241e98796535416e85952a1e0494a8b9263085e520a092c055079616540cc82dd0716228ca8e812505061cdc3fc950f29aa023434d81e9075e0a7c1e293750dde172424241e98796165416e81250e6e5474a6a952700aa228c818930b0ff20234a87821d050606641c5874f1f3a0dc42e59321040e0b741418449073200942f790f321e2439c80887690dca0f041098381232904961e5859505ba228c1c5842f2a1e535430d812503d20cd4144859503321d3c10e95b30d4a0234337902a890b136c72d44698022001408e435192d602e41a8445b807218d21a4ce5d0eee398a0d9c0a329c1015602a83cb0b2a0b7445193dd076606641c5874f0e6e1fe410e9031078a02349ed837105e2204202ac2dd0796116c1c581b303b616549ee8349085e087424584d927b60f940bc8055236d0d261a485591cb1116e21783cb0e9e165416e83b3114606641c5821d2b664f6c04683bb06e20bc41e2442fa84e0f2a16ec2dd079615c42dd94cf0a0212d422d842f0bde3854a6784b508d2581c24287b888d32cbc2518b8688b736cc5f885db1b790b762b885af079616eca678501096a02c42c682dd08b6234c2e385cb0dd6009474490ca88b70f2ca6784b50b1a3854234867b25220e4422d84b31cc60e849d98b9688d32e5cb0385870f7e212c23444b399ba2d1c5678ca3074214c216ecdb319662db46de82dd0b0e11bc259924a85bb36cc6598b6d1a0e36f42c382dc8a030f2c2b885bb299e14042f6842f0bde304c66d8e330bce38522f7ce171c6a305466e80a308de58722f6d4cf0c4e0c14a8e821d02f24f4a2f3c0a3094514061e585710b76533c6d98cb3014636f42808bf10bb7128c6e845d9863a03d4b0d45d3813e5882280cdd10d820edc28045bb9cba373c3bc8e6288b7116c58b45b9a4aa0dcc18e95848b6f0ee436045318b0e17ea0b5c0bb0b5214c4357816a8ae315c472d4589a742581a2b8cdcf0ef6398a054c0a90041156623b8e2e8a831cac892446d8d6611b229bc0cb220914d6423958e80570ee4116839309d600ac0908131028a592c0e5402b826603fc015452f81421efc3d2869289630df40d443f788fa)) (q (ReplayFast.packedGroup 6 0x1664292857919d61b6c5d241f3858200cc1e6859d0d92149437285250b3a0b041e685790cbe22442a986dd03e62cfa36ec5250af21b6e36d93d68cbf14942ce86dd0a4a16742bc8b4b08fa16f444288870f4e1e94aab865e8dbb15e437386db8f4e22141e446c999b62e5c9eb87bf08fa1e94aab8c848873078485d43cd8af21d741e685250b32063c0f9c47d03e6555a1eecba30ee62e92019c1250db61e6c2c887610e061a74a76828500662dcc6e680f707ba1b22019c5990af21d2c5b88dc9032a03dc01986c92a5210e4b3788628db716cc14282b88daf0cec7e6446588ca2d6c07c8b8e8687065424787d5034a03dc1a146458b7a221c3d28c9500ea2e9405080e2868712b41a18fb2887b216c3d385250af2123c07b81a52a7e10f4256463bab0e35e21c0d541260654721afcbd90d76302a160c2c1012a006a160c72f012a077e71281078eee3882067cb8127d2353a04ac0cf012a0d7c1c040cf812a1cbc2394095812a19b404a85f5012a16cc083848b0d02077c37c80cf01621d9c5d2893327ae1efc42582c10cf611aea628e448583543c87185910d0e1b5c16041df8d021dcc3bb863b0ece38fc06786450caa16448c99544812b025459386dd012b025408386db0dfe077c05185b1077215e423594ed0cf63914a628847110a57244b9446b974a072c05b820083bf1bfc04a81070e5e1b6c051859d0ef616c41dc85791b8611aca7683970cf6531442388850b7a077ca8d446b8b3a1a0408380b108d654e444884d9066642fa37fc72f0d020f1a36dc72f0c250b062bc93d705821e9c716888512e5154e2bc8cd70db6154a37ad4c51b85041e0838ab7020e19b408386f50d022b5c051872f15f20e7c44c8b108deb041c33681070dbb02543bd86c385062bda349cad327ae2a82083c1070dfe041c39784458dba3082217c0a308fa555c361869317c22244aae4107820e1a041e380a30b660ae423e859f0af2111464a95570dea1e944488887085e16f237ac33900ea1c1c8199321217d111623e859f0ef60eb462c84450176370a1e3cceb0ef632da083c72f012a1a0411a86810ece1be423e859f020e36a438d87cb0f4a555c64a410788fa1a042bc83ad0eee1bd41e394ed020e19ec3be42358ece1be43a783b108fa1c640cc94ed29aa19ec30d86a5046a0f843be8d6d0d8632523bec47d0eee35a43618c8c8ecf33ac3bb8ce68e331be41c580b10dea0f146758933064e35b404e90bb03c2325237cc6f90e311d76675877319d11d6e08d90b28ea70ed4977473381462d12397c28301291bfe610877b17e91b962bc86e5112211ac5d2872f27ae32ec8918cd888d71dec65b8b711b8611ac6e446e58af21bfc5d286e50e5f1e9c44286590b791bfe3bd8b711a861bfc6e140b381661c1e18f93188bf72ed40f08bc688d711ac2fd46e7a7d24f5c65346e5a7d24f5c65446dd8eee307232ac777173d18ee3bb8e708a571da48e24095812a345404a862f0d022b94650847d014619545ab94ed0cf61b7467888911a4e14ac349863a8dbb11f461986c38146555caf4843a8cab11f49eb87bf0f4a18eeaab8c32894334dc3bb8d3a812b02542bc8681198e12842f386e70bef15e43838e248aa72d2c23e80a1058303dc31d81a50aa615443df87bd1096217422786e5095d025604a8e250942025416086dd0e4617dc0678c208bef128404a82c1174a1b7411583c30d8619eca878591162211f405181a10bed0b0604a8e250942025439786810cd633ac0f4847d0456028c1d985b10e662e94af6829103920c3432a81230582063a399c37f0e3a1a2c73a472f812a1ca6340872319d51c7e23d8e728dcb19ec372471da7ae029413447199ce61df473a470f88d6582a37fc46b117119662358e44812b196434080950942331c37f8c01019e2e041e18e088e0f300437fc0831c11196632c80958942025434086f907161bfc06787770cda11cc6738b9f0c8a08ac2c895230d851bd63bb866d191a11cc6738b9f0dea555a37fc0950d021ddc673872318391be63bb87731ce11bd6aba87a0837f082c54e41ad959a06b455440958ee6128404a81bf076616c406782912bda19ac32a81c9050a0c340918ce9192611f405182c0837f02543b981bf094109761d5874b0f1506fe0df820f039a2f1c1058c0a839b1c8c0e68cce837f167472181bf183d025612e809515aa0aee1058b0c812b097437980b108fa16743b984a10dea0ecc15d86f9012a1bfc31d8b8b04162d2a37fce2b0416335a04ac38b0e9e16c41d9819b092622442c892910ec615cc34b8437012602546d086fe8df3390c1058ce88deb186473446f3814602845a546e78b621b9a374c57d17011b9e06782912a291b9638196048dbb1a0467546db95aa14ac66b46d981462caa36bcb230a56394a36ac0a101462d0a368cb1115ce1c5c55d46cd8b321b32308c37d0c210ab61de82ac87c30ebc1f042db89be0b6a092c68102491b3e02f88c68d9b15dc40e46c98a4a580a362c21f0f551b0e1bf88308d7f087ca4446a18afa16f2192c21f06491a661ce83a1073e2f72250c69909410de61bc837717050d7e3bd835e8943382423a84a08d3311f425043dd88d6370a1edc31d06e60efa1e3cda5078e393a001c3dd07b6000a2fdc5790d31128630986a10ef634ec00d86a10ef617ec25094ed0cf6) (ReplayFast.packedGroup 6 0x1c5a123c59524c653aca76948329a908a629d93c0834b551c2d6874f050616340d241d78e622bba0dfc58d0b8d053e21885850e921a2c051958f28b2213c1a687f1053502fe05f8305050a053a0d6d3572bad053e1828b1b017e0a0c58385250576053c56a41a583ae18b20a7c14f034a06b40df8aa327ae1ee43df87f30fda2b94115845d15722bc4aa380b7052a2b120dfc58d29ea06fc55586ef259506fea7a867b072206fa0d6c1ad15462b949eb87b90fe60dfc2c383ab04561c7416b868b1572551c05b874504ce084c56241ada9ea19ec1148391035a2aaa114ca95035b54e406d414f837216ac0d685ab06ce08a4a7a867b048e1b043dc9255029d091e1d685ab034a091a114c5ab037206b41d685ab04520d9e57295d70f8e1e9c3f493d708ba2a92114c1a50e9e53d433d82470d822a6c55e87bf06fe0d9c3f6871d087608a41f08ad8848f08ac05c95d70f8e1f2c3d387e90f4a1fdc9eb824701b2099c1098a96857714940ed82bb15522aac1058aae8577076c29285ab035a0aec57241ad958e2b3423781ac8aa753b449b895a829f2b7c0a78ada8a4b14942bd855315ae2b9c55386db165115ee0ed8aba8a4b15ec05881a50372032c84f80bb0a4915ee0dc9493162214a404c8ae708de16a44834553a9ea2b5c5738aa70cf60e461bf865e860b2bdc58d80bf060a2c9c3ba839089df0c5457744cb862a0efa1c8d4cf16490c1658d8305160e0e4457b43fb86ae08ccad9439187222c9c3ba8b2487232b542c68375164e0fec26583a106ea1d3c55b8aa31586066c9d988ab062a0e4457792910ea619ec114871c89970e84551942316190fee2db8ab7164e028c2518b0c85db0a4c1764305963602fc5838ae5060a2b2457c820b15e50c1618283fb0eea2b5a1fdc77503fe2c42182c30507f60aec593430589de2b542d7858f033208ac31384cb0e9e0c143fc9285043a023c27f81c689df13bc56b8aa9044e1f2c3c987df159913be11584ef1576182c55744ef814608ac26594ed0cf6479c3f39255044e1b42265cb290c162c3a1fdc1a5159a162454c42d7814a3f0c9eb42998b0e1a1c05293d7293e1d6205fc0bf1635083614c82d6817f52040f28b21041a09fc2c6874f017e16bcaa380db03ae171205fc0bf160d0836a7a867b09de2c145698b23041a2b8c11583fb15420dfc38e43fb95c62b4c0ed8ab501062c2a106c4ef15a62c14a7a81d30c361a94339866f07f619ec1c5858d0e9e028c1068aa10d26161c265420d841a524a277cb070e9e16341c594f507f6074c30d86a50cde19cc27780b1034a432c3698663218d13bea4981db041a02fc56e8aad15fe13bc56540bf956e2b9405f8b0c841b06641d883c5206256c4106827c8a4b02e456f41e583ca2c82265c7bf10965634585447ba41e48c42119082887b56842eb891e855b0ab457b41e595ee1de459341a58146028454c41078c1e0792011c1a5004600cc08342f19c22331c97b8b80819f00cc6004023819e10f4011803305e1008e21e80230aea00cc00d879b198e17dc0b9443d804615ec0198e228047069423d80cf0066008c178c46b0035008e178852500663004011843c88f700cc32d446b841e154a0d2c0331c4905ce1418d14819f00cc37482f1034a00cc067801b076600cc712803302e60b6c6c24173870a20ba067c2f100662e0429280cf1a9e1ef407a87b302e631ba1a1c09f1955069617880330bce196c5c08c0106862244712812b0a4a10f422c87c70f9238443d387b301ee069406b816c868738941d695f91a9d0bc616080331c2908d61cf85b92bb100ce11a82f129da19ec019877b0582398c29287e30cb216643bd85790b7a2214423846a85e308d4019877b0af20b045d28e630b32149432c82f086771dac72b42f18b7a22e44428d6d0f4e22448918e56846b0b14019c235006617d211ac235033600cc1d9833b0e9e0e2c1a195ed284e53b4a6a951d250a550430d87410d4a0714339837105e23e721a1c2c100661b741a1857906921d9c295859909950d0e160803306761b742bc81250b320d0c23d87770c890d0e36e81250b3215e423e85bd110622143d3885b0a564fa41a186e48cab2244727452b8caa2e92265d3d70f4e221423985bc867700cc37c423580661b9c19d85f50e3e0b041a486dd2bb615e42de888324aa0b04aed844525b61c6c1d48da9046a128219dc03306761b9c2fa82c10df253b4a6a861b0d4a19bc2f883fb0b2a1b7416085b30e7a4f7401284cb0a551b9e019833b05821b74aed857900aa11f42fa85bd1106495422292db075209fc250443d82560eb4384433b8066111416080330dba0cec16086f908f60d2473984590f8e0eb42bc8b9f087a57e4372ce4f112235a236ec52506910ceeaed8349088a15e409585bd0e12221419d83ad0f4e3f345d246db87061a2c32fc22b0e3913666b983f51add10be26c833322890f360f081f383f64592019c03305820f340f9842f0aa6197c6ef46c9a9de343a32fc3c729be53b433d85790b3a11f405185bd110a211c37a4553872e16540cc874f076657b4388821d2b664a1419a93db011a4db2217c1f3085e377c16080550a4a15e4610847d09860a0c69d442f806607cc16083cd29da19ec02a85250582576c1e6857908fa16f4441925508b22f1c2178bb483e70b0401981f31cc6))) (q (q (ReplayFast.packedGroup 6 0x99601182650cb61982132c18f07160a8c04e83f7016210cc23a943b0b9601b401282650b3b16745cb42658afa17b423e80a10962431485e82650dd6432a2f6c57d198e0df40ca822b2a5a027c3dc8eb521764be40f08c4288eb02c42bb85fb21750fde19590dd07ee10ce23a896b0f8e1e9c2be86d087ef17ec5998c010d722f1a1e6c47509ba0fdc663418f8c5e008c33582a30dba0e2421982851da24b240c7875d0bda01b41e646dd850a55e40c783dd0eba07841be8f332a591b6e1158fc28867008c0c781e90cd625ac05c87c70f961e9c3fb82850eba54d421983dd0bda0e2496446d98b2638620dec51f05e1037e05d80df20ae06f2258d249096111d623a92b512711b4695a84b08bbb0a145e3434386861772366d5f524aa207c49e8c9285d3139417446c386e62c72300d31b292a06c22dccda90eee3692085d16f021644b215bc37b03c20c7c15b449f86fa029434385b883530dfc2bc80a503521efc42587c3032a127a1a3d4970ebd00de01b81e1068e0b5a24fc601093e4aaa188c293045607840fd83111ee62052300c57d0c011b0628f876a8cb72a8c56a8ae50cb62b0a35cc22b05ad196632c8dde8d674a9ca47806b038905160a281c68d431dac6e446738e9651fa337c77b192919860118b068cb708ac0f082d680b7016c337449f893e2222229c4531a1e0e8c6bd42a185260a8216bc37f05ad196626f863a855311fc1544433874610ca2fad5012b8d15ee28e857a852f17d414b444982ee33ba067c2a3019d00ce151803280470554011419d833a1122056c7510159041e01881068c8b0a0c68f45f383c230ba2eec73316c1175e28f8e4e842f085c5fd45d18506000a2ddc649271d0bae21888ca85430c4417541378772066c3a7951d0b2a04dc1cb80ff2b6608cc1b882a129a916763398ba489bb1374aee459baa3e0f922bbc6d9165a2f02242d1f509d247fa21ed5052b6e40c40a9434381420d0a21ac025229213a48d443e58cda008c15180cf0cb21b0a101c3b5040612121e9c7771c7d09a61bf82692bbd019e974806685e30f4c35042e7ab4210f42eb85d10bb9099e0ac85ba83af075c593411385ce144a067c03302ee000c0678ab70cd6224432284df2aca16644b583e502250736467902c819f166c1c28661019d06b61c28660819f00cc0bb8003019e137c0a6812b019602e48734033835a099c142809502ee000c01983cb2a3e576c60995d70f8e1e9c0e6953519b507365a3872316f900ce0bb8003012a10d401180330e462b3a0d6c349012b06b40bb80030d0202540e68728812b07a404a86812a3e15da0d6c2c10b3a05dc32d86810b3e547c44881ad05e117b66d487731b4d16760018c008aef2f1c59983c3181500ce0198ab084cf099c16e443580462c02133c177086a15dc00d859d0ef62e94092877b078e099c722459d80361e0416081252a3e1c8c6744577886a05dc00d86810e4632da21ac003086a12ae3bd8c20886b000c5fa4433845653ea162c57d0aee2e4a0bbccf102ee1d54317417782ee000c1a08bd91a72547c162889116ae349c68a851f024a328469d837f075a508c68f42c5aa3e167c2508891058a345423e85bd110a1e9c1428432868317b468542c58afa15dc5a94003858a000c1a08cf10d82342a219cb572a6a32821e9c8552a690d06001817780462b92001c17700060b1419e82851a8507de6b687311a7d05de00183d303ee000c1a095ed01e6547410e817727b5021e0bd8181010d0f4e6ab8b5f0786329a1a0c003058a350a19ecd6d0eee35a20fbc00300462baa079cd6d0ee635aa02dc6bb03ed000e1a082c50d8217cc6ef86b30afa06542d9874b0b3a0eac3688681024a0f4c15c87612b4e27f4381801b1b92541c23e848f0d421b34441888501e6233443288190f4e216c3b7926b29fa10d42198fcd09561ae402d833d0e9a000a1e9c72d07a618ea368c6b3078e0f0c6e146b38d661b061d9950c8d6716cc15c951f16e11a4e3ef8b688ce71cc45b243418682166c011866b15460ecc388459b858a166a337c6b31b8d166e0118af686830b1433786731122008c160859b0afa19b434986bb017a2c1c58b8b1508621f7c370848f0f260d02349c3c300461a4a352c2850eb91a4e56b828515f119b6011866c8ce7008c335466f80462c32331c51f1ab9197e96a8e44858b0b142f6c77b1a750b1616283d58ef635b2162c2c5077a17b434081250b321dec448865f2a3e2e9400d957f04be0f54350465f80462c9a2f6c2c5077a197ca8f877b1c8a0f1c1e18ba488eb11d42f6465f804619663bd8b268c8b11f4583460f8ef62e92300c70f27ad17de23a89728bcf14ec6cd421b843644222dcc43b2baa06a22c4c58920a247a410d91e087c315ec1f045898b120854110905c8b1347c410990948af715ec300847a8af7106c213842920dd1496896911d02be40721f0d08921010e56037814a84772f1411d8bde8723001408b430585260c1215dc37b04560aea180c35506010d9e61e829318910abe69a8da303f6322a152ce6d0b96429401241a787360dd41df8821032a03d414981a6847707845d941a78ffe1e9c0d381a3055e0acc2a6824104760a9214ac3bd052a3592182c31d24e20f6a020c3970b2a53c402042bb8d760e52158c1e118910a6e34d8726852b0ac464342679632) (ReplayFast.packedGroup 6 0x2d602d818f072e52441de947529d9016e02d81a9048e02d469c805b0352091c05a8389259206f45f48c0d0d760a845db41bd87124b241d5874b032e14bc1428da712ee0a4c1d2945f19a102d6a8b83890546137c2ca92852a3a5504107809901e203fca7692c903de56c4818867b02a602d40de8bcb1756539c5dd41bd89be172c12481bd025e1cc41329153017617ca0deccf919ea33dc05d81bc8493134c1328c96816b54741c492c9250a53b4107903101fe137c0a9867b01320a5c05a837b045609243f387f30d2a302a05acbc3177a02d45d4429787124b2426f85cb250a53b433d8595041e56c404c80b904ca32bc1bd822b04921f9c3f986951b190996097873121dd097e1588cac848f091c69c8247183e016c0d482472a2e0e2405c92c904be09949298d87128e363a132c6b10d76390212fce511baa3652123d427048d07a60018e4c8353016c0d4825f17ee34346db81e9252e32e41058dc484bf53ac94280990446533ca76825f17da2f345df820b17dd097e33d874b04be34046828d03091e15fc23788e684bf36d412f8cb1041636ea12fc57f0487139c6e142238006374a0d4c05b03522fdc68681e904034a5c14541e99b6e372c2bf84e71b8906a65fa94eb250a0264a76867b1bb21d2c6da8dc908fe123c2bf817791ce370a02dce7500b60e24964951729da4a14a8e867b013203c40bb820f043a395c0d4852903be2f245f594e71771077e71281bd891e11bc2bf8ed711cd06a663c8cd329ce36420bbd4ed29aa545c15181768213000c71e405b9bba53b433d805b0212371ca759285013237346dc8cbb08de10c42bf837b089e559c364405b9b8e53ac02d418f8006026a0bbd427290504960018dd680b7032c2d08bf91a1e37346dc8ddb0a5203340cb805b091e15fc218846d1de2521a084c003299e375a079c0031cd5033e0018e6c816b1aec15040958cb2183203dc543225900ce3bc8d68804709fc675401b85b62f9a001c5b300660a5c06780f300f60f943bd80950006008c14083b9112200cc00d8e5704460f1c23e81bd040202d416e40f38212025203dc003050200cc03d83c6804703cc2558124800703cc01180030956008c001812581e600cc5fa40f3806616cc14b825f01e5006e019801a81e7025406788910066008c00d857901e60f1c340818f09860a040bb40f3812a03cc084c59b019d03ce01982232a6a1ee492a807b2bea099203dc03304460254067801b014608e40588eb5112201ea067c03300460f546a140958c2600ce0678095070a00cc222898307c9033e2cf8095019e2244019802307ca547c29581090ece09fc092847303be05dc15480f2821300cc2398033012a033c1f2951f0a5621f405d803307a63912079c2c50bae130a067c0330df102560198023067900ce07981090352224401182830006033ca8f80330b320254ac18c0108fa2ccc17885dc8353042401185d117c1042607981090506033ca8f802302ee00cc14283cc821303cc011810904720a0c3cd8125048605dc2ba861d0985042601181a9050605dc3918d4e81e7008c0798283000607a2079c6a5004603cc1f2828302ee025401981b9047213741ee832d070a0424a8692c9087a06241ae8ab281e7008c07942438cc61d1c65341a9994e008e2d9802303520a5a0f3c31d104a1e5c1a283da835306a4011866c835306a4121802303ce509c3b341e7804606a41c58243259216e494280992a3a03c4a76867b29ce079a121c0230a560b042be81a90046079c0ef824304fe1d9a121c2f30f7a20043df87ed01420df40f0849f0876090c33d834b2a1e58142c88703056a03ec72742c1804614ac2be81a90716008c25081df08e60bcc3dc87a724aa2024442896b088a50ec86e834925920c3448485990b72079c01285bd05260e8c0fd82e88353008c37c403590d252b2011c023058200d41e38681024a1d8434e879b0e0653b42c8822308661b043bd8e56831f541c3bd957e806b008c00d80a30af20b040c7803529da19ec1a8843a806b008c0c781e10036028c2bc847d04720b0405882232a6a00dc16b87bf0f7a0d3c3d287ed1002038c19d851d006a01ee2bc833b0b6a37240d48264806b10ec33d81e104720a8c2c880350ebe01ec381830d28510ceea9a87a7110a17dc13242c18b660ae4011c28300460d0416081250d02008c1e4877b07861d8434e879b0e0653b42c8957f0676088a1e4c2c1024a166401183c30ec21a743cd870329da15d42c883f70872147c3608b670792220c428869288732dac6d882f30f7221443ef8dba8867541c3508b7087ef2dcc3608dcc8787008c30941bd8b3206f2160c0230682008c1e3837b0b660ae411582c129da006c33d8579014609241a8c7ef109a563413242c180460f1c11183c304cb39143bd8dc28447183c5b8418f8cde3162011c18f0046088c3a3820f0ec204943818b570d82349a111c0231a2a11f465082a3031e088c02094ed1866078447642238046328468a86d50162063c1c582a3013a10e4619407ba2da434c378822321a9008e142818f0046099403d82c108d6198455b847d0af21c8caf384c280f7063c13294ed0d3653542ca819907160a8c04e95170ff24a1410e92c90e4e54dc0468209015a0ecc942809900b20f041088bb5017224e41a890f121ea43cc87f848100f5)) (q (ReplayFast.packedGroup 6 0x54dc02c83f8826b04d415c414f800609ac62f4135a9d6547400e805529aa53b430d814f030605d409a414f81de5354a75953701d24a14818929f0ab2040209bc3e10af604dc23d841f242504de21595a8826b54dc39386fb0802145a097c003196a1d946a04115800608ea080c0031bf903be00e805501de03fe29e845681df014c056c285031d014e029809b8b1e007404ad4c100a9014e15c859500a3000c04d402b8006367a00ec01d2a4201a200ec053020200ac1008283003a00d66b58d6d0ee235a2015c01d005655540298101003a137c12381348057350c00ec10100a600741418389292652ac10092c904fe0264078802b05b6369c3b88da4805739d47398da919d6090c64a401d8202014c26f81850b9600d400e802b0b5e0ee40e493870c4e152402886b302f2119c97e8099012a02b43ba8da71c863804187873107ea47ea056ce751c8a33ac7128e570b42123c0a740959bba370c65b8db5096a0baa00ec095003a1dd460f81371b4d02566bc865917ea377c6e18dad025e169405d83f508e252dc3488557022900d60808185012a014c26f85b729d6547494280ad29aa53b43fc94cf01e203fc04c80ef07321c0c33d90310116165c0a9824d03be097c5f38c1118162fec01a81dc84bf04dc6c68d931b0a35fc2bf827683bf308472281df1cad093626f85cb1af22fd46ef8dc30176099204ac4f5012a00743bc8da5026e307200ecc21003a36a204ac4df01290616080805311a6091c12681850eea30847228e03192a16941cf95e4830b040402982470492234c1268c591b86097c94b8cb71b6a07840c2425f9b8636b41fa8c5900f2163c26f86ab096a0a0465b860103c247949e79050849b307c73a8ddd1c860eb43664249849209343bf87751ce509366ec87711bbd09267388e750ef237720efc0bb03bd091e1da858f03320e5ca7594d529da186c393829f045a0fea121c68529cd0806a8b828329ea074c13f9482815b163c0cc839729d6533c1fd80ad29aa0a6ca7641018202014c0fbc283031d06f60018c86830b563cab38c188203034c08041458006338209bc30f05d9026e3cd809a8203000c0298101005604dc7354101819e03cc00183970b461d2c1118c1b182e040436c80991c7202ec98288f08203000c0cb8e4d091e38e4afa87cf2556386a077c59503325354a7695370ce20802072c003182d014e02980e52a4233c4019c0e52a42014c01981db07122f846b68d57259225dc69f403381ca548402980332aa603ba019c0e50202014ca9080ef1ada35ac1218032826b172c0fb802482030394a908053026a554c080413581ca54840298101026a35ac94294ed013219ec5f095dd0f8e1fa48f38ca6826b0394a90805317c2039494b83932a42014c05c80cb0bf2509c87b8d511abe0f646a44101aa42350a077c0e52a42014c6a140e580a6021e02d80698006040202dc0031ac9014e02d808700a601a42c785af0c4e05e406ed3d3039202d61a995b080d3163c2d792fd0a42490a029c05b016a021c2c781db11a616bc3aa82a302aa0e4c072929709d6490c0078135028a02dc034806b01ba014c3ba8e5680a71604385858f0eea15247228da91c4a119c218805281bb137c2e586ab096a19648f99163245e138c91f818509b20b7c9014053891e16841c9924300a603c40ee87fd100a2144404886108be220427184ae80a7000c1c981f52486026407881dd0ffa200c40288510f4a218422f80dd00a612ba069c7550571021e001818f016a1d5402d82a309be0ae414295ed0712545c484832b010e1aac12a80ef00da3b4484d91f32c6e47aa05ac0d31a72016c05a81db01a60a8c1218d0b1a761de469b40d3816a06f4069824719d2388c1058e42848f02d40de8e7481a74a5c73a874b0b46388c72a80d31c8506f602d82a3037a090e2c785af033253ac9429541299e5354a5c94ec84034b4c08241bd80b6076c145951d01fe4a14a75858f0e9e137c2d782a30332136c05384370ae6126c37e824c81a7123c2bf87df0c1610c4429834d102d02d60018e6b00b6063c15184df0b2a0e5ca75879b29aa56c4a3495372a66034c077802480b702d402d81bd0eea30820dec201016a1a6402d85a5037a14fca928099048602e41f188f0837b06f4121c7751a7506f615187550d5602e43ba81bd1cad080602d8755016a0ef415c41bd8e1614da05ac1bd2a2e0804608805b037a545c1008389016a0a8c3aa86ab01961c2c1428ed104e217ec8864201837a0e2496495170402349c7158e5712ee364a100c05b037a545c15187550d561c2c0658651220906f65fa805b037a342c6da86bd1b8506f694b8dc900b6342c2c08ddf048636d20d4c00304bd05de0018d3081df000c88740b5816a016c69b87711a7502d605a8c1d00b61dc461040b5831e02d402d951701de393c2c08e211ce6139c71f40efa926026407787712a2e395a077c7710b02123c3a48e2508fe1a0c4738e44816b08040c7805b051637246ec8581091e493404c87491b6a11fc341817680b7016c69c805b250a02645ec8d3b1a3e128c68a405b816a307c02d80b506e603bc18d8c9281df0e7492b95dc816b03bc05a805b299e0ef414340ef800639ac05a805b0006305c2ca95dd0f8e53b43cd87e90cf6000c70d80ef19c102d602d80b503521de473841a99cea) (q (ReplayFast.packedGroup 6 0x15e4051800b080109de157820f04ee002c05882930456022a149c00b06f60c4c149815505ae19ecb02950f0e06164408d80031d5e0acc75883a70ff90b5e1bd82d729de022a16bc00b05da0dec14987e70fde213416b958d0a9a153c1d3c813074e0c3a13bc2a3050609da157c2af08ae117c1e182f30f7e1e9416086b501150abe0d082af07c60dbc17986f30b0e1efc3de884b1002184438196050cf656341cc42af80b60dfc0d0857901620e2c0aa8293062603d40d187bd10020acc38187630b221d6a13bc3a508660fe41fd8401090208ac051837b29da5354a8e8293062619ec38180f129d1097610582d6841f0a8c21780f304ee0a0c03485ab032e0abc38d87c70f4e05dc23a805b04ba0bcc0a2820f02a50abe22b846d044e1f2c3c987df058109de1418277025200aa13bc06909b210ec13b83cd055e06ec149831315a110be01582b9025206e41518069052a055421783332656016c2a081530ff2547400792988a8305540d080f50a8109de05c8276828301d40e8413f876e15540e4813f0281169611895ee889710c4237844a842702f410941d79eca075a2cfce73296a36922bdc57b1925055e8a381572251166e6108771183d16663928ba28afb178cb2b457b98fa1c2c61f4037852a03fc01b83d305d64ecc1d083cc806f03fc14a822302a600dc9d983a105d115e6051809f05d904d611c813489ff1d3c12443ab9c021dd4701439d8b8213fa154d3af0b8904961ce82a9075604921cec3a1073a09da2bac0f707a9139e25284e68ab32e640f445379a5e07a210dc21b08d514ce3dd86c28437581c22b42138436406488882132215086e10d9015042a404a10dc221043514be3bc8ba4864f0c9c6ff452ba38a41040af914e871b0ce41c644dd89ba31621c6c0b3079d08361c6820c83fb07f48fd452589c2138c8b0452186a6583a28fd14d02ae44ba18cc321063235e2275c4eb06420c646b844eb98a60c5c62144dd86420c5c625416982d2452a269c52509a6055c0b2914a89a740ec0ad90248997347c3578d3a891712cc2e1447f821e179a23ec5df2b2511262d78489037d0f461bb85d887830e6c26543498b5a14f431643358d62197a193c7791c050bbe141827f059f339c161cceb0ee233a2158c14503c2016a148c2df00160d02137c0e50016054a122c0f5231a147a0f5c6df256e4c720edc47f04890766158834908fa01d4034844901ea0c7c0e8d125206607ac58141cf8daa027c5a841cda07e43240689100836b0f3c81281632239059e0da81cd02d2059c80d41b5a05245640b2911e8287307460f8683180104d6499809f170904b6095812d17c903b677e8e8502ae3c4a048c36900020b3a01fc0910aa600fa048d51d071216543b193d101224a4434b80410e9e0664aa092852b6e4fd4990833511820bbc02c86ef026902461c4859525221a5c3b1874f03320cac942951d1f3a4fd41e08370807f0e242ca87632956524401f95b719be230400e85c50b5a0152005c00b03b6022a025c4d30d4e122c02591ba8117063c14181768017098c005862b076616c40e4829128760e240cc82312b3a573404881af036a4c0c2af82c30789002e29080ed050603b4142800b27b60ecc0e4855b1146022c81880c881db002c0ed83b303920e249ed855b09ba56c2005c3890766015400e81430332002c70785670ab6228c9ee803f039e02341b880ed0789002e02a801d027e050c05f81db04de0764005963301524cc42a18151064e0f42005c14303b209bc02a801d017e076c1c4800b036a157c1e884eb03a114860ed82a487a3150c2fa825507a11376025848b04fe033426e91bc80974c1c025451f852603d471b4295844601a414a44eb81221552273c42110e2209a112d1c309c646b2001c00304490a56001829489bb000c68d436780060d9a157c003055d02fe00180be854b000c1524255800609520fcc00303f1136e0018c1a89b3000ca2744d380062c7a261c00324cd12be001928a8957000c2e744a1800656d224fc0032b5512060018bd488fb000c570447b8006381a23ac0031c3511ce001853288db000c67e446b80062d8a22fc0031a79115e0018d82888b000c6be443d800635da21dc0031b4510e60018b128867000c598440180062ffa1fdc00317c50fe60018bde87ef000c5f943e5800636aa1f1c00319490f860018d4c87bb000c57443d58006356a1e9c0031a810f360018d668793000c54f43c780062c6a1e1c00319590e960018bc48733000c666436f800633121a8c00319690d3e0018ac0869b000c641434b800630f21a4c00318610d160018c2a8683000c5d9433d8006312219dc00318ad0c6e0018b6e861f000c5ce42f180062dd2176c00316fd0bae0018b5c85d3000c64542df80062cf216dc00318d90b5e0018b88858b000c71442c18006362a15ac00318e90ac60018b548553000c68442a380063992150c003180d0a7e0018d548537000c71c42978006387a145c0031cdd09de0018d3484bf000c672424d800632f2123c37f11c500660028011003207d2121cba30eea2e9211dc8f726f508062c7926301fd077e1bb939d224506160c28b3501462ce20c2c09f014230920a9c0031735053e2c79562802b0dbc00a8024816b007402a9531016a54ba09ac137029d03fe00e805501fe0ae409a94eb29aa) (ReplayFast.packedGroup 6 0x5ec0c393cf24ea0a6c87e90f909c6439a14dc0bb1c89080616e839f03720804015830d279e49d414d80bb04e643e214dc2c117163824a6793b3199d09e636b959484a700f41f5858b04f10806100802a83ef05ec01585af03920ee411893d281cb03941cf81f7077d0896112914c83f309f4116828e83ef207c92a81f6805700ac1958223037a0ca402d8073019e0e8449e881f104649543d281f906860a6a0fcc0e1016e54cc07281f7abea0a6a0f9c57d27bd00ae129832d015a50640fc802b037a07dc045959703e507e619681f88203108c080435d8ca604021a8c42502010d36210810080f301e4080434b88f204021a1c47102010d062418100867b107c080433b883a040219ac42902010cce2938100866310640804327882e040218fc41502010c6e2098100863310440804317881e040218ac40d02010c4e2058100860b102408042f1880e0402175c42d02010ba621581008553109c08040df8b52037a0f3c37303cd0a8615482a084c714f4245401987260062059c155016500ce131803285cf57ac229409186b6024216fc61725c90b6e71287751c450b5e72282c18eea390a15dc321063a0c5c61b42b780220e42159c41b02010ac62968100855f0b74a8783ca855314948af84e92479005600a8636854702fc29f92c08543457490f84e5245509be1378647175509be05c80bb185d08262d682a880ef01dc08041fb88c604020dac6f30369073e0349521065a0e1414190dd020207ec0e78d1504e22f6423c84431a75073e0e786f3193107ee0348385065a0f141ae90dd050607eca7a86ef01960a820fdc069070a0cb41e2835d21ba4b241419521041209bc30c81fa854301a4a9080b10b9241340c18ab284df0e1419690dd0506032a0fdc0b1213e0d0c0c281fb04dd08261048689021e11f2137c0b1256a428a0d0c1a104dd01c632680710b5a10120dac1351995056e0c98151017d05660ad8159036906960c581a4827f0ce409f833682cf199419a84ca82b7059c46d815b02be407a09bc13702010a465fa877918410586b1f824c82b305640b0815d204109de6b4831d1bb10766a7681d884e70fd408041a3837a021c1be80f503420a4c0d187bd10020adc0a2426780ea06f2069c6cb01a6013a129c06906610936126831909de2bda126c4dd158501be0379344848b0b9c080421b87b20402107c4f30aa213c201fc03f1b7d082e03481f883ff4fbc04541f9815a077615881bc83b34a4c08d41c18c664f7a0d4c0a12489069e3aa838b2592013a0a0c27324f504067018101028236b2080c1a91bfe04041428cbe8203040470081a91bfe37b46f481ff0506344a080c1010b1a06a46ff8737197e37a47018283034d06a670181010352380406d8bfb1bd205ac6f641a98ee2380a0a0c101064e0eaca678cbf1bd205040d3cd13041637b20a0c3ab034e2ddc08085b70281069e08083270756533c65f83a11bd24ecc631831506422bf46bf88d3028305045fd40c787fa17ac2f492a7001e004406341a589a602fa0cbc3cf04ce06d20bbd0a9213a138c856416f82de0c8418f83d282df0cec18e834a8007000c1e483dd01f610e2001c0030aea0baa0a0ce031bd204041de83270e1a533c65f80a3094637b2097d4612bc5036e06d81a5089102261f6925907d500d66b58d5d0b021d5c6ab803516be04bc6a38d4f07b210c40b79648806b09542c78d6b2aaa12d401a94c1003a022201acaeb006a357412a8d4f1a8e11541ec807716be52aca49800b050610fc234811d118e094c3289016825f11c46a341279ad239c43858e4e81df14f40c5404f824e0f1c07982a300820a1415180f300d20104077804f013b02741e9837705d502761b9837d0635013e15180f300d201040778281009e04bc1f0404f854603cc034804101de013c04e845f07a60bacb0387bb0781027615180f3008203bc140812e809f12bc1a5833d05b60b7c19d85331f990106034804106960d141b3833d05b60dec0518037011608ac1d1804f034253b4148867b032e19cc174404f868a08ac16d837b067a0b7c0ca804f28760d3417482bb0569013e16f83a30682403c7e6404180d2010402784af06620502027c06900820a4c058838b0506022c04e90bb009e05dc85e404f80da542c0278114808303fc020805905061fe401f800f040e08420bbc1fb0352117a0a0c0b1052642fa097c475053611bc0a981770142161c05e84b0824f03cc13b8127025e16540288223010e0c7403481550666087487a412f81e609dc15180690282016c09781a708d60f0c04f84c307a1069e0a9812f063a069c0a2412f80d210f41a8831b07a60dec04f812f048905060aa8069038210f418d83d3062603d4197814106750706034805b0502127c1ed88210f4e1ffc3b0879b0e06164410d800303b9049e0798277041e0a8c0e0869d29da0554034833300d202dc14081d9017a0a7c15282a10b62071c16082b529fe049a0e0c0f304ee083c0e08155095601a419981f900ee021481941f985e20f940fc8445034e09320e0d4d50e060abc05b806902aa0a94aa085b103820e040e342af874a0fdc1fd84a106ea547403480f1060a0fe2149c6f30af20dba13bc0f300d20a8c142820f055e0a4c13b83fb001611aa149c3a500162d2a13bc20f055e0acc149827685670fe400582ea8527))))) (q (q (q (ReplayFast.packedGroup 6 0x161c9eb949f014904ce8d4919d062646e2098c08502650486140812102620eea0bdc21b206905ce839834d2125057e1a69034826719a404541299b8602ec5fa411da06e0c1481a401d803a015207dd1b906a24672045c08b01f5045687c833121fd03ee81a903d062640da079c06901fd02e61a18273235102ae119822d015501b6184806c812b08940238450809b0134625408b8116468418a91ac81170cc41a8919a8107430c19890c680db133418340598ee23252027d095246e0c6c914404183da01048fb84e92401010627181fc807f40cc8c7815f228900ce042903300f201dc1a740038006010402c803f00660a14027858501161bcc0a2822b0d1609a40a9404f80b203ca020c05901160a14019803f0d960e2c0d38591017e1d8c38181a316960974187400380b201041428033007e1bcc05886cb00da1d5403481a7009e02fc001811b2a7217d42a190b680db01641428033007e02c403486f304aa1462020c06d012a020c0208285006600fc37980b1050609bc04290a101725062036c083050a00cc01f86f301620a0c065826f00da4002041c285006600fc37980b100f2400c14280832832021405cc285039d020e03c8041050a00cc01f86f30162401404a808321a600ac0424095850658ba041c041050a00cc01f86f3016201e4802828321424f348b686eb0de2435c86a852904321da4868960121b101b613780cb0de602c404190ab0de201b485740838de608ec2378b3b18f22ec461385871e76577a036c077090e0bac1988351017e42b485490a70a7e14f42fe4041808201661428033007e1bcc058817b040202fa020c28500d2045401f808b017200cc37980b1050639a201fc05900d2022c1c4800b00660a141418ed1007e11bc05e81a101960ea42d490f121f6094447886f1014643fc1108344807f01640348389050a3b44141806d017e545c02083af007e0954355820b22e5010602c808b00da02fca8b804080db0164034808b00660a0c0aa806d0172020c04a80750569025600580d901c202642339633193e116c08e904c8107022c05c83a900d20a1414186cb0f3e1e8492a87e9044e06ec0948083075e00fc12f845d0515020e027845d078501b60d08059801601640418615013602fc14294930506002c3a1806c8107016404d80bf050a0a0c00594930e8602f4036c0770265016604d80bf050a524c99095b70506002c3a180330c8a01b45d58bbb00b255645ed85350f4101b604c84a301760bdc61a4059813652ac0e9855300b2337c3ec82c926390106142806900661b2c027804104aa1adc1cc4033812a0a0c036800b019605cc05e8033017e0a140418075026603ec20041338542524a07dc033017e0a140b9809500da002c0418075017a1c5c3e587a501b20264a498474810730940418bae80db01b46374083810631ca036c28502e600cc04a80bf00da03ec2bb85a906860d8207dc06d012a0a0c06582850162192c0b9406d850a05cc01980bf00da0a0caa390e900ea02c495a9002812b00cc05f8173050a0a0c23d8c69198201d404a80b116f20dfc04f828d17fa551c8749002812b31a4005949301962ff405c82f680db0dbc14982ed06fe021c07a81e10db6091a019c47502e60a141418033016201b40c28c69017a39a46348b39050a02c414193872a8e589c06d943b02660ecc3598c6b04620f2ca86964304e630ec07d90b480db05cc0198285050601e404a88d3270e551c06d943b07661acc036823107965434af781ef206e09cc5bc8cc11b0238147058d4b032a0dfc1d1870b062102561428173006602c414180cb012a2ff42bb80bd068642ac37590b10d76300a04ac28502e600cc05880b906be16a404a435f96f2330404f909e812b0d0c12840338b1e00cc04a42f782aa01d4150d32120210a3605c80d90e8a1e7c2a3880c847730b42378c2e840305540428077200505ee0bd8285256a02c410081f92189080614282830dd61bbc86594f5219208043b4835f004a0ecc1ef42019c4a39d43458cea83f30d2c1a18e0882f70a0c0dc8285256a19448c241778dbe528498e40a5814a1a2c227402b80560d9c0bb81f702f6061c9e7890903f200540c041f983ee061c48493cf02ee19a40bd82a1005607dc0bb817b2c4e0cac0398e5d182636641028e32830339741ae8c8482ef07dc0c0802b295605ec0c385c9058205dc37794f482ef4f3c11d962724ea0f2cb13828505064ad4138817683ef00ac0c081f706fa07dc01e808100ca05ec0c382dd070200520fbc181030e00ac10081f903ed08062c5960927cd07e631685ad0b924f3ca25822483ef07dc0fc802b02f6061c0c0820106520bdca60828c85ef06040c381f903ee0804194802b02f60a6c146c2dd279e172c00a42018d56080460841f7805605ec9e981f72bdd09ee25994c0840309ec25441f986f600f49ea818702f60dd49e7820105ba00540dc9275051a0dd410093350b960bdc0fc437b86f60804334437b86ea061c9e7822586f646b48e1830523410806112837502f6061c10093cf03e60052112c375279e05ec0c38201044a00541bd803d070315f41f6420186ea08046e7437d807a02221bdc37b063e0d348cd437ba3560c4c8cf437580560d9e0bd818705810806015817b030e0804160d4c105371574259949d0c61080610082dd0372) (ReplayFast.packedGroup 6 0xca0aed5470065054e7e38032828b53d4019413fa99e00ca093d4a300650496469803282434f4c019411da5fa00ca088d325006504262d68032820b16fc01941038a7200ca07fc53f006503f629e803281f3162c01940f58b5e00ca079c5c9006503c62e3803281df171401940eb8b8200ca072c58f006503762c6803281b303648d483052339036618b82b32335035618c8331210d024673a87311b4d000606e836300020f149a78e86800303943a780d509fe0684048800106da1a7c4a980d881cb0374743409181ba024407580e51d0e00cc3a7853f0d56060c1559555096a3d9a075c0dd06c60f14072c1871d0d037601980910abe034ca60853f01ba13fc48c92c900f21d3c355857b009a3ffa06ec74f000601e446f40d98de63ada069c077017d00d62cc8034812300041b480912896037406c870101a602fa06ec09106c61d3c27f950d01a6520206cc0d9050a1d3c46f80791d0d03662ea80d50e9e02c400181a10de639ec76483511d79024606c886f269e024206cc0d500020da4008934f01220b440c184c903550356019809b017e00cc04d808501a701dc74340cf8ada00ca059c0b3055902768c7914509c6462a01bd427006d01a633f89891d4100de140827f049100ce0c78003006e01a414a8339006500de0348037044603fc04e829501c9021e0438003010a012c11d848920710326001808d001602b62cd8c1c810f026c043404b8192023400180ad0095032603b809b017d030e039803f02ba05a2060c167019a032c1389102811b000c94294270b2a1d3c1c48199043a56cc9aa808d01820ebca79902b05110306001951d250a509c2ca83892b6602343b1874f03323e74a898370816b01dc97540a395da3f4a03dc57b06ba049a028c05100f6528c243407b80a204f4051807b0a7a026ca60827b01de064407a81950e76534c94f40a380a204f405a807b80f61232028d4d101820ae402880a3092614ec2c8834681835344043c0ad010d016e19a8317056641a2028c13d0182030c194832b03ee063c02d853b0316134426794730572014406481dd22dd032608e80c9288a057a064c2eb066a04048ce87fb2341030e06080a3018204f429d80c30f8a145ca6187390e76156c2b2818f019e0354064810506ae19e432e81908187030409e8301060e1ce439d853b0186530c2ad80c9019f14ec39c847f26220b9411240c9a52204140c740c3827a14ec30381908183528c060832906921aaa060c0c10a7a4da2060c53d027a0b0205ac53d058102a63798cc1013e2de2053d4cf2569021e00181fe806f063c001803702aa0a54006808700d20ce413381d0806f028c15c88910b2201441e38145006e11d2051c18f00f7000c02d405f8a46160c07b848f0b4604ac22c87c70f92216c3d98791095a05b418a84ec80b701a402d8223014e0f1c0f480d3014e01a402f80f90146046ca9c82dd0a4601ea051c1e901f20c741b982b90b2a0e5c028876329da1c0c33d81e7109e028c1d083bf028a11d40d988208147097c14b857f0146563408440a7844601a407f809d014e016c14a81250a6e054a053c0cf044601a407f809d02a60e8414a83bf10421e9c140855907aa4bdc1f1405f80d2017c04e8153052a088c26d83bf103e208492a87a7014e57d414f8b990589029e6088b9907f1017e15c80ff2a3a338c3fc40538b16131c25b84c52af5006625f80ea801b002c006801900a6163c05a4019801a002c079400d803201a400c814f0222040c11e838f292216bc00584f502420a1c053800d027e16bc00c838f2922053c081800b022208f427a8121050e02a4b1d8257299e017ca5880c1017e05dcadd83f100ee05ec62a8c810eea31fa060c019017e002c23a823d09d60cdc02f809980ee40ca00cc0bf0032030403b805f0b5e002c04c80c3076e4c7c0e48627016e048c28e80d90f461ecc123817081870cbc81982bb04b103060058019017e05bc060832f037a01d481986cf118e01840e385b10549030605f800b02de006406080c304ce40ca061c6cf1116231a060c00b0671006600c92fd249a03742d7858f0fb602dc09180f1017e01dc313851d02da1ed43d280e108ce152200cc18f01820e4c0d781f50b26338c00c9639090e413414080c88183002c05f816f250a0a1c1dc8487038a030406180fd04aa0ce411b41c5839607142ad81b1114a4132006c58f06c60d6c0069242843308641154247801602ca06ec58f0b5e037202fc05f00c2229446392fc80bf16bc9e981c900be0d4cb1c4087810e054a11dc34106963882113c2272339047608e8101064e466a119c2e1004908b6116920d20d60c9c902422d845a040418a9216845b41dc18290808457484490d83152109089e81c83152351088681a831b2335086610c82f1063641c210cd20b067a41f2016c02d097a069e2ef81a7001e4a7a107d035067640f2105d12b225e0ba480e4201867a46820fec8911cad07be1da84cd2a124c320f6c5ad2706009c318415b82b61e2409b41e1a79e04ca0e7c5cb004a09ac026c04d190906ee1989038834f178421b40fb81f640e20d1d03b063e40da0afd03d02be40ea0d0c2db1b690656034853d027a0ca414d819081eb156c2ae80f4826704cc0ca91a105e246b20cac33b0632466a07ad2ff0a21021e07a8086830b09cc199820e814b)) (q (ReplayFast.packedGroup 6 0x48403285a501ad019602895f300c900c6028801d11ee4dec079803102aa079c06b803100a257ca018c03101e601960288211020500c607980ff00a2055409980430d8e0fbca30857d004a01948d991a9235a45ac0dd818702fa060c8c5815f22520b8c018406581e604cc0d1805101fe010c1f7857d004a1b1c9da82af09d2057c0bf817d02f204c40dd820b237246fc11f903880c70fb40fa857d114a005202dc1090a264ee428a4051824e016c1f485df07d6001494f805100b60fa431980fd03a1016e02d80fd014e018c02dc6f101fa0194039805b28a201440e081c680e7019407e938900e5019607e813700ca0fcc01d411d8376047206bc0d7044d072607e82dd040209cc0e44201a186466c8d78447034107fe86090c30626431a0f9c0fd042257cc07d41d58006370a0e6c34b1c1106ee0e6831b05d246b2081d3cf01f703ec081820e823b46a40dd91b8815f1404057811c82af055c198851e83033d5c7a2831306a23d2c9e78e8482bf451c8a68319229104c60c0813123ea0ba48fc413186620c6c8fe411391a20faa083c0a90a89013e02791b30662410a06ac0d52472425c18d922a81231d5c04840d38ee2390a054c0ff01a602a2081c0fb05d20802054c05301fe021408180a9004a07cc991808a815302a400180ff020602fc04280530cd204c481e82cb02ee041c81240a9820603fc04280530152069c089815e834f0ce40599032815340d408280a8822703fc0428053017e040c16e8e8701f2069c04582cb278a044c812904102561da461041a781fe02140d386f12071069e07c846701e102a681c80d7067657cc81e40538152014c07f8003034d073681e8319206d069e05f808500ee08ec81c40a980a6000c2444099a086015c81e4053898e131407f808502060b7405f92b300a60ce419b94b1041a02c403b8639206e400c13980a880a703fc04280bf00a602cc04c4181a0c6418418c9066820f0604095821681af0884178833d206d00b608381a7005a08640e69591008640fc8dd831b01ae437a0e6c107207e073418d8327246603fc03b80f9020607fc15741cd805a46ba0d3c107005a069c83e9085063242420d3c1a705d20c6c91341a7a46a0cc490d4107805a40fca2591af0662472a03ec0eb020a03f407f83e907d6178c2f08007001210dc24d819c80bb03ac08283eb07d2001c2f185e100fa10dc0ce402d805a017481f835123950176af981090c7e0b649568f5b039a017407784f701e20174007819d086e1784333405d81ca23da016c02d00ba3d6c8d18089834e18e202ecfef1f6e185c0ea402d9eb608748388ea3005a4264310953d07da001c00286390d520822016cea31eb601748e9850b0c92215c016929f000a022202ec6f71d46193c7ad92b3209e189424e87c500ba041c8118639021200b210ed1a300ee0872016c02d0f11087631c82eb043a3f9c7ad81a78212189407c84930ae6069c1f68007000a1aa210ec0bf042303fc07e85fc81ab035483f82e924390816102907f063e425a102c32705d648aa0ffc2731619072616b8dc2834703e4a37415f91220922053c15f014e0d44175919e833b15cc077800186b600020c6c4950a8904e60ce800724bd044e0cd8121039201ac3b683b9274e13f201cc03900fd042e847923d06624892080c01f25b1029e053815e81b3007c0d240a7a38604048d040958102470c27091ac8103068c17583312355019611580a680b708b402d822d00ca41b4178907880e703640ff4065845a0c6c19e920680c319a4030806380760fcc0314061805600f403083ef00a218ca030c03d0d8e518416f805100760fcc07e80730a2e05d409c82d500c2019489791cd094e470a032c31f02162f846b48d57040a34fa031c0fd044901866088d931c9e0814715403b81fa018401d80f280c3018c07e806100ca014408982248077018c01580fd02aa020401c818d0076025489f913d22824e241a69142812b137c04a918909ce463a04ac0950a1e462a04ad1912712074201dc0fd0056020401c818d00a200ec03184df02aa02549c1850f271208dc1238233043a084474887d710e6470c2528472843b0a9c273821f25a21f5c1ff917f043a0092119c2472342467c362823322f1091e897912d069a449a11bc237226e44ec1a69138846f45a48b884e722dd0256a25802b01fa0252031c10901fa018c30f940e80c7518411b916b00c608dc015918a80c70b7c11b91ad01fa00f401593c9043e08dc0ba940f00a2018c8a3943d22f500c601886be846f00f4a0841138a2e18f40848112845708dc154822a846f08dc18b82b3241108de11b920e847b0a4460e4237860a4862115c0a7063e0d3490242238352211442792550f8609e210ec2e10645082608484ba83ff467c8d582f1236d029e053920d240e0c6490940a7814e485c1899230814f0bc419d921e8067029c01941ed83da00ca029c0530065026e04d803283ef585401941f584a600ca0f4d3e7006501c6038803283cf0a8c01941dda9ae00ca0e9c56100650746104803283970e740194089811200ca06dc0db0065071e1318032838b538c01941bf869200ca0ded4c10065053e0a78032836706fc01941af8c4600ca0d5c549006506563168032831f1c4c019418b8c4e00ca0bdd4ab006505deb13803282df074c0194169ac8a) (ReplayFast.packedGroup 6 0x116013832d01fa06fc09386ab2086473417591c6807f03f4053403197461dc45d24027802603f401380170061009e09380fd032204f40c981bf0026026c0738109023e011c02282450a12009c0cf8c8d007b0164649403382ce440a018c48902b500be0ae8271223100a66c287311c490086040903d23860c9c8d640178026224400b832d0491005e07f8017021e00c200bc0f901fe043c03281e88023075472287751c8604fc66783a100262c340038011181606ac5c5809f07a2355c4488e2b03be0c8463b40118eea390c09f8ccf01ba0e840098b0d000e00445c5809f038a0f447198d5700be224471540118eea390c1d08013161a001c70481cd002e495496d8e33022203a40088e2a802f1dd4721813f199e004c586879f2aae31da008c013161a001c03b821b0881003e01f8155010900262448007802602fc03b8007001a004c04280090026041c0018007002654e419b824d2065002600386eb0de2066c2338011002e0024019800f0502008401780bd01c21e8482087a70d7615c4014402f9a2e02845ac40219c1602845c64009800e066c37886ef002602fc81d8011002e000c19982dd08ce002447b80b104ae096c09f8281045e36849cb82e701c61e94411802f004215c2017c3bf007a09846264021867e0de41bb8b590c162e3200bc003002e0024058813f1bb9005e0198ddc8023000c00885db0022000c00980bf20760ccc16e86ef0de2001c0cd800911ee02c412b825b050208bc6d08207002e2cdc5b48213169d005e23380a28023001c0cd86f10dde00b43ab8003002602fc81d833305ba1dd40088245256600841408017005e1484024810d1b42051c34640498de20914959826a805f4acc47b946f26ee063c31094010b11008605881b50011005e233801700910046003819b0de21dd4377802d0eae000c00980bf20760ccc16e82b10dd61b2c23387c5002205cc01080090162095c14088d71b4200bc024c0a3168100be19b84908043000c00980bf0d9606d409a8281002e0c840108609005e111c1f39372804341bc82a907520be085482582c728c617bc19740179682028463940118f8a02247508ea50cfe01a463d86290bfe195c310889726ee4abc0f18008801f003c379809f1705003e3798cc8801340348058e7b063e0d348048089200d001e00180630152001c0098011001e03ac0828001002e002402885450a6204640228053002603ac3e292ad0dde09ac0ec88de800f004c008800f002e002402880a90de2022c35480072bc10046054800f0026151402d819901d604140008013253e05a42f486a90e0a04e2007c017009e004c0088005015211a408c800f01d60e3c14095b2802f01440278013017e018c08280eb002e00840cb80ed033a0174007867500b6004c3e2932300d6012202ec063020a005c0758051002602fc01080ed033a065c02792a900b61f1499192bb009349ec19b402180ba018a00bc01300c602a42a2849725da013c031801300a202a42a284f900e6012405f8197066e0ce41018017004101ce24c818c802f005c2b7856b00c603ac000804f012e24fc02d4017802e013c14080b0802f018c0758105000201240288013017e066405781b1029e003c00b808f0ae60e3427d814a80930124031c00900a21bc4053404980920176165805b80120144029c6f10115012602488d1001201440278013017e065c02986f10dd649ec3e2808a80a7004c19b404991a2001c028804f0026012408380eb020a004c05f84f90a0a065c076819d086e19d42f885e90cee1cfc1da82fb04f901260048051002602fc024805b02b2100c029405b800a0024028801300b60bf4995405b80b6141c029c6f104890126028801301b10026377801300a202fc024800907d602a409382dd0c720ccc04091c2801301440098049005a4acc02780bf000a011c0218009000203ac054956f07d218142ef929f0cfa01740ab81972086400c81781a7066e1d5c120926919d1002602380050012004c05f81a502a2007c0a482fd0212074c0e880ef0abe0222024c013258201249f08053024e0362028c0130109013e0098085002602fc03b80cb04e2404201ec39b0579004e0278013007a0004075810501fe014403182110302031a031c04f007a03fc028801d00c651bc47b937b0115018e00986ef0006018c01e8051003a01cc95a81c9007a004c03e92b306b20dac4a940738026013c01e81ff1d6601f2031c03d009e004c00080eb020a03fc028801d027e180c01980b10dde4a441ac80c703fd013e3788012807b004c3788051007a18e49e780a6807b0144039822500a2013c01e864301f2018c032c56301dd013e028806501ea06541e581250b960254027406580a20194039c00305b901960098051003a119c0328e091716000c2c380a11b86568c3df87a518ee01e4071406584e6168412283d700a200740328c6f167e2ed40508587000602ec2258c592a325622032c079206d013e102810a8027004c0794031832600f49e4401380a2013c001812505ba019407f8031017201cc09986ed00263822027c0510b96013c028806501fe00c400182dd00e6035c0be81f9086901ce321904d023a2344ac8404f80a2172c03280ff02aa03d4078800301ba0b7403986431de6079ca9e802d01aa0244027407381ea019406b817d0a36))) (q (q (ReplayFast.packedGroup 6 0xccc8a5400580660074002800f800e005c0428007035a0414009810900ba005c2b485670aca156c269852b0ed200942be937d010e0adc02d8020800b001c1d78033001e0074082810900ba005c99a801500e20b4c9a2830b09a6001404388a88067003c00e8105000e005c08480f5003e053403382fd05f20bd40128101006600dc93e92e10a1a008201bc013000e09f404380ab0ed21a3a019c0f5019a00ca007c01d020a0424003805d002e021c0078037172a046c0d685cb008600e400a4037800e021c082810900ba005c07a801f259a0132007c1050212001c02e801701ea003c00f814d009e06b4395400f800e011c082810900ba005c2ad85630186003c48d84d5282a01fc00a87210b9500d60038017021203d40eb860c803b042402280f2803706b400340138026004473940139c8a004c23b8007010e006c084800700ba398c0da812b01bd006e003801308ee09fc003805d0b2e34ec1b08c94802703d4610400781ea006c61080070ef20072003c01b000e004c07a8c1c803b03d45fa801b803639140848007003a006c2cb80bb006a11dc01b8b73007e32ec04f837f0a9500fe0848007003a006c01b8b73006a156c6dc82230cf61a0c44d8de0806f00d405d801b006e031471240378212001c00e852e806b0424003801d0036004c6ed8ba1073e0ddca118e208037006c00380131c7e1de46e1401b8212001c00e80130ab6092401a889b0cf600dc0b5801a806f38841118b9e806b001c009828e80371de46da4007801a00dc00d800702120b7407a803f029a172c0248265006900fe024803f000e006c1d680410f9a23542608167000e006c1d6803f00821f3446a810905ba079416684c10d5a092401b8051076a016413e83572786077446190f521fe1b4c32a827680b3016401f82ff0049016608482dd000e0794095803721cd0106003801b075a0424ac582dc807f00dc003801b075a014408480f50b2e1cb401f8071060e01bc1ca80e7053a0c0c1da816704e2444c87281e502c608ec975403f8036001c1d68597007e048c02481c300821f2c356879300b238fc2308e2080b3006c08482dd0ef207ec6e140498036001c07a80bb02521de471f404180361da401b9102807f042416e872d006e014407a803f009203340b38271008213a488a4049a86602ca020c0f5019a059c13890ec807f1cb4003805102120b740208105228a1cb4095848500922c8201bc0f5019609d401b8051021203d40338307001a00dc08480f500ce02dc00d800700a20b7472587cd11aa00fc590812d0b3e59748ad403f800e006c1d681090ef218ec6e186af098100de08480510b9603d403380cb00b20ed4b1f800d0b76234497482dd007e23141478037022e0f3c013809c80b303d413a80ca8037003400d8063164d006e00d8b27000e042416e85231bbe39cc3bf8e75046a07f46b6401b82120b740038b270256006c03a805902e202ec3d885e51b8d006e0178c90800f03d461080f517ea2adc028810905ba1de460e800701ea042400d8c0b01e601dc1a180b92072523c036405180120424028854501e50196006824880a302a407980070492224419c404f821203d4026c10102a1010e02e81770c1a075c8128075009900a60148e14807f0c340b080b2801b01440098085000e02a400680d725820472006c04502120034281851b0152004c0428007007e4a7c95685df01f60fbc0898043209900fe01f8013009e021400395d10d45013e140800c807f001c07280f1002304240228050801b001c02780f50366013c0068003007e01a400980bf11be01d400380cf050e004434f88f704b6095c12781a72b7207aa008c00700064314032801080d3028412185da80cb11bc0d04063992a0c846ef4061802238fa02ec017017d016e9b5929480b3399ca594035806a3692013c02703c9015e2e681b680a70b740b783ca80a3001c079404988ee2c32022c027020d00ee01d803f8006068201dce211c4a1dc47114027802619a4022804902fa009a01acda90ef235e2017cc590ef23252016c47719a9009e0228027002603cc07f86430059009e07e803b037a0fcc31a40178026005c013804500a200b633481e08037304c00d8c20804f004c3348035004e004cb0b803f01fe3bcc0a28035008e015c355802f005a51bc013801328ba062416580cb00a5015e1c2812e80a7026404180d1022900be01f80ff1de60514013801302fa0b7c972933902ee032c9bf8167005e475402b91d080a319a407d402f819a059c017404983e6047201ac03f0026009c0bf81770181009e00b801d004e0ec401f80ff006a05bc0a2838b2a1a54dc1e2802b02a63c940454035804e0ec401f80ff002e004c13f950d0d560144195804703de04ec024937b030600d2028c03f01fe0ec4a8686ab04fe009c00980510306061cb088035a832014c01a807b05de027c8634053877a05548cb91cd22660c948b94051807e03fc00b80130092054c26685df03e2073a024c6ab01163bcc0168049239a46cc198809880931aac2bd8079013100ce1388032808f0d54b2840458026122201fc013091203ca013c0130cd1005e0098669004e06fc01f803b07e603f408480f9002e124c11481f702ea135a01fc02700260182013c027065a00fc38a832b037e03f40de81270aba07b4022826b0af5) (ReplayFast.packedGroup 5 0x9fc01240038076001c0018001183e2ccc0248383004d000e0018007805a0182001c00500a2017492887cb0f2602ec0fd800300a2001402e92510f921e4409587690309000e028800500ba49443e587a50176005423b824b0079000600284df01ca0664001800b0356062c000806529aa53b4a8e9285000e19c401440038006032402780038006147404d8199000a0024007800d00960054032874f29aa53b4008803500ae19c402040118e960014015873500390036001800908ee001428e800f0176003492887cb0f4a092c017400f80ba04ac9288b0900250026030801b1c8a0234069400580120f2c0288087000a018400a85a7002e012c007804d01760eb40fc80b4801f001401b8021002e012c0bb8127024600d499e87bd0f66014a002c02d000a011c007823900761a1c00c400f88ee00140238017017e0134161819b02ba05dc1d9838704fe049c1e2803904624b34021801f001e024c89891bd208200440b291c4808f002c0264005800a011c016808700aa2e8c2e983ad1ce9015623b808701761dc49368ba4805b390c3b88e44800b00b41d481b90c32005c05f81f900ee02d400285ab1c8900b601e8017017e01d402a8771075a00b4721405584fe34ea029c07701ee0ac40b6405180ca002606e80088037014403040098012006a028cdc30ef23912011c07700463004599805304fe2f1a011c07703f201445d28e250046014e1bf81da80a311643e587a504fe4ad407140279f9a527c0d4400d801a009a027c00d0479013600680ac809700345904049801a050a023c00d059d010e00681668007000c0d74041800612e201fc0032b9900e6001959c806f00347384035801a393a019c00d183900ae0068dd88053000c2b94025801a339a010c00d173d007e00680cc803b0034710401b800603c200cc00d0d4e02c495a90c8802b0034739401380960afc0bd40118002072a007c02b1189001e37e8018800b0d0c66a4003801e005400881090ab6000c15780530c36001c02a801300ba005c012800501521194393811b24fe1da489840058212000c003801500aa017400b80f5000a4ba44688067118a045c2694005800e042400180f3003609fc2ad82af001e004400286e325423d54112400580360094003810900060f2c1c58005075e0f1400b80f50ad2159c815836504da0504042801f006d006e0088109000603d4226400f802a001c00283af002204242ad8003055e014c30d83cb07164cd437d8727078a02a407982fd001d005600d80058212000c71981090ab6000c157867b00aa03d4306859d1826088c0144003800e000c003805d003a04140198005006a)) (q (ReplayFast.packedGroup 2 0x9cc26f80510006036c61080330d5e001c022800509be014402e833300ee488c9e7908c800f014400180db000a01740008023003d000e0008009006200240288003076600ec00380a105320b0c13f8043003e00fc865400980a2000c0ae80b7000e00ec21881f9000a1684000803700420e0c37080a50086) (q (ReplayFast.packedGroup 1 0x36c0038c0b1716391422c805f0f8e38ac3d388911aae0bcc7044007800a1684028805d03f20ccc1398007025602ec92888750f92155c3204007800a) (ReplayFast.packedGroup 0 0xa0004028805d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29931 : (runProg 6 (evenMask 217) (s29931,get4 s29931 0) p29931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h80 h84 h88 h100 h102 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29931 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z6713,(R u1 Z6 1)⟩,⟨Z962,(R (R Z4543 u60 60) u124 124),Z7716,Z962⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5282 u60 60) u102 102) u124 124),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2524 49),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3756,Z6856,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u88 Z1231 88),(R (R Z4712 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u8 Z2048 8),(R (R Z5402 u84 84) u127 127),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2744,Z5964,Z2744,Z2744⟩⟩,⟨⟨Z488,(R Z4126 u84 84),(R (R Z7077 u16 16) u80 80),Z488⟩,⟨Z1407,(R Z5023 u102 102),Z1407,Z1407⟩,⟨Z2223,(R Z5533 u102 102),Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z6180,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,(R (R Z4276 u84 84) u100 100),(R (R Z7417 u16 16) u80 80),Z605⟩,⟨(R u29 Z1509 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),(R (R Z5672 u102 102) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3280 64),Z6412,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z6757,(R u65 Z34 65)⟩,⟨Z1005,(R (R Z4591 u102 102) u103 103),Z7777,Z1005⟩,⟨Z1832,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3811,Z6887,(R u8 Z262 8)⟩,⟨Z1304,Z4917,Z1304,Z1304⟩,⟨Z2140,(R (R Z5428 u60 60) u124 124),Z2140,Z2140⟩,⟨(R Z2781 u102 102),Z6008,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z511,(R Z4158 u103 103),Z7181,Z511⟩,⟨Z1430,(R (R Z5051 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2244,(R Z5564 u103 103),Z2244,Z2244⟩,⟨(R Z2993 u124 124),Z6260,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z671,(R Z4338 u103 103),(R (R Z7447 u16 16) u80 80),Z671⟩,⟨(R u29 Z1557 29),(R Z5189 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2393 45),Z5700,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3393,Z6516,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R (R Z6789 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1114,(R Z4631 u103 103),Z1114,Z1114⟩,⟨Z1937,(R (R Z5353 u84 84) u100 100),Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R Z5833 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3861,(R (R Z6936 u16 16) u80 80),Z340⟩,⟨Z1344,(R Z4947 u84 84),Z1344,Z1344⟩,⟨Z2173,(R (R Z5473 u102 102) u103 103),Z2173,Z2173⟩,⟨(R Z2835 u127 127),Z6070,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z551,Z4194,Z7241,Z551⟩,⟨(R u29 Z1471 29),(R (R Z5087 u84 84) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2290 u100 100),Z5603,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6308 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4406,(R (R Z7466 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u88 Z1637 88),(R Z5213 u102 102),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2472,(R Z5728 u103 103),Z2472,Z2472⟩,⟨Z3456,Z6572,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,Z6830,(R u65 Z116 65)⟩,⟨Z1146,Z4668,Z1146,Z1146⟩,⟨Z2001,(R (R Z5378 u84 84) u100 100),Z2001,Z2001⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z5860 u60 60) u124 124),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4071,Z7010,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1369,Z4974,Z1369,Z1369⟩,⟨Z2197,(R (R Z5500 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2867,Z6134,Z2867,Z2867⟩⟩,⟨⟨Z575,Z4238,Z7386,Z575⟩,⟨(R u93 Z1491 93),(R Z5129 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3206 u128 128),(R (R Z6336 u16 16) u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z894,Z4470,Z7498,Z894⟩,⟨Z1734,(R (R Z5244 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2507 113),(R Z5752 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z6624,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z6722,(R u65 Z21 65)⟩,⟨(R Z984 u84 84),(R Z4551 u127 127),Z7735,(R Z984 u84 84)⟩,⟨Z1820,(R Z5288 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2528 49),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,Z6863,(R u1 Z195 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z4723 u60 60) u124 124),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103),(R Z5410 u84 84),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103)⟩,⟨Z2753,Z5974,Z2753,Z2753⟩⟩,⟨⟨Z497,Z4134,Z7082,Z497⟩,⟨Z1411,(R Z5031 u103 103),Z1411,Z1411⟩,⟨Z2230,Z5537,Z2230,Z2230⟩,⟨Z2956,Z6200,Z2956,Z2956⟩⟩,⟨⟨(R Z612 u80 80),(R Z4300 u84 84),(R (R Z7434 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5167 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),(R Z5681 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,Z6426,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z6768,(R u1 Z39 1)⟩,⟨Z1042,(R Z4606 u102 102),Z7784,Z1042⟩,⟨Z1836,(R Z5320 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R Z5818 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z3823,Z6892,Z290⟩,⟨Z1322,Z4922,Z1322,Z1322⟩,⟨Z2156,(R Z5442 u127 127),Z2156,Z2156⟩,⟨(R Z2785 u102 102),Z6024,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z518,Z4170,(R (R Z7193 u16 16) u80 80),Z518⟩,⟨Z1442,(R Z5056 u127 127),Z1442,Z1442⟩,⟨Z2253,Z5573,Z2253,Z2253⟩,⟨Z2997,Z6272,Z2997,Z2997⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4358 u60 60) u124 124),(R (R Z7453 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5193 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3399,Z6534,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,Z6795,(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,(R Z5358 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2615 113),(R Z5842 u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3876,(R (R Z6941 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,Z4955,Z1349,Z1349⟩,⟨Z2178,(R Z5479 u102 102),Z2178,Z2178⟩,⟨(R (R Z2839 u103 103) u127 127),Z6080,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z559,Z4203,(R (R Z7299 u16 16) u80 80),Z559⟩,⟨(R u29 Z1476 29),Z5097,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),(R Z5615 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6312 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4418 u127 127),(R (R Z7472 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5221 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z5735 u60 60) u124 124),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3463,Z6580,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z6839,(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2031,(R (R (R Z5382 u84 84) u102 102) u103 103),Z2031,Z2031⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z5865 u127 127),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4083 u100 100),Z7057,(R u65 Z440 65)⟩,⟨Z1381,Z4986,Z1381,Z1381⟩,⟨Z2209,(R (R Z5506 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u88 Z2873 88),Z6142,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z585,(R (R Z4243 u60 60) u124 124),(R (R Z7401 u16 16) u80 80),Z585⟩,⟨(R u93 Z1495 93),(R Z5140 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3216 64),(R (R Z6341 u16 16) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z926,(R (R Z4504 u60 60) u124 124),Z7554,Z926⟩,⟨(R (R Z1759 u100 100) u102 102),Z5256,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,Z6640,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R (R Z6733 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z991,(R (R Z4559 u100 100) u103 103),Z7743,Z991⟩,⟨Z1824,(R (R Z5295 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,Z6869,(R u65 Z232 65)⟩,⟨Z1254,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1254,Z1254⟩,⟨(R u45 Z2089 45),(R (R Z5414 u84 84) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2757,Z5986,Z2757,Z2757⟩⟩,⟨⟨Z502,Z4143,Z7101,Z502⟩,⟨Z1415,(R (R Z5035 u103 103) u127 127),Z1415,Z1415⟩,⟨Z2236,(R (R Z5543 u100 100) u103 103),Z2236,Z2236⟩,⟨(R Z2969 u60 60),Z6224,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4310 u84 84) u127 127),(R (R Z7438 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1533 93),Z5173,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R (R Z5686 u103 103) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z6440,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R (R Z6780 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z4615 u102 102),Z7797,(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),(R Z5335 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),(R Z5824 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3843,Z6897,(R (R Z297 u72 72) u102 102)⟩,⟨Z1329,Z4931,Z1329,Z1329⟩,⟨Z2160,Z5457,Z2160,Z2160⟩,⟨Z2796,Z6035,Z2796,Z2796⟩⟩,⟨⟨Z536,(R (R Z4179 u60 60) u124 124),(R (R Z7198 u16 16) u80 80),Z536⟩,⟨(R (R Z1461 u84 84) u124 124),Z5068,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2263 u60 60),(R (R Z5578 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩,⟨⟨(R Z719 u80 80),Z4370,(R (R Z7457 u16 16) u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R Z5718 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3432,Z6544,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z6803,(R u1 Z91 1)⟩,⟨(R u88 Z1125 88),(R (R Z4646 u103 103) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1949,(R (R Z5363 u84 84) u100 100),Z1949,Z1949⟩,⟨Z2635,Z5848,Z2635,Z2635⟩⟩,⟨⟨(R u8 Z354 8),Z3883,Z6946,(R u8 Z354 8)⟩,⟨Z1355,Z4961,Z1355,Z1355⟩,⟨Z2182,(R Z5486 u103 103),Z2182,Z2182⟩,⟨Z2843,Z6106,Z2843,Z2843⟩⟩,⟨⟨Z563,(R Z4216 u100 100),(R (R Z7305 u16 16) u80 80),Z563⟩,⟨(R u29 Z1483 29),(R Z5106 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z5623 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6320 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4427,(R (R Z7479 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5227 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R Z5742 u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3488,Z6592,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,Z6843,(R u65 Z130 65)⟩,⟨(R u88 Z1178 88),(R (R Z4697 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u8 Z2037 8),(R (R Z5388 u84 84) u102 102),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2713 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,(R Z4092 u103 103),(R (R Z7068 u16 16) u80 80),Z459⟩,⟨Z1389,Z5000,Z1389,Z1389⟩,⟨Z2213,(R (R Z5518 u60 60) u124 124),Z2213,Z2213⟩,⟨(R u88 Z2885 88),Z6155,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4251 u127 127),(R (R Z7405 u16 16) u80 80),(R Z590 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),(R Z5654 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3266 64),Z6350,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4522 u103 103),Z7620,(R Z931 u84 84)⟩,⟨(R Z1763 u102 102),Z5262,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2515 113),(R Z5769 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3534,Z6660,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3595,Z6742,(R u65 Z29 65)⟩,⟨Z998,(R (R (R Z4579 u60 60) u100 100) u124 124),Z7770,Z998⟩,⟨Z1828,Z5305,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z5807 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3795,Z6875,Z247⟩,⟨(R u93 Z1281 93),Z4906,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z5422 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2769,Z5998,Z2769,Z2769⟩⟩,⟨⟨Z507,(R Z4152 u100 100),Z7159,Z507⟩,⟨Z1421,Z5047,Z1421,Z1421⟩,⟨Z2240,(R Z5560 u103 103),Z2240,Z2240⟩,⟨Z2979,Z6244,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4322,(R (R Z7442 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z5183,Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,Z6504,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R (R Z6785 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z4620 u102 102) u127 127),Z7806,Z1095⟩,⟨Z1928,(R (R Z5342 u84 84) u100 100),Z1928,Z1928⟩,⟨(R u49 Z2591 49),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3850,(R (R Z6917 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1335,Z4935,Z1335,Z1335⟩,⟨Z2165,Z5462,Z2165,Z2165⟩,⟨Z2805,Z6052,Z2805,Z2805⟩⟩,⟨⟨Z545,(R Z4186 u127 127),Z7208,Z545⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5079 u84 84) u102 102),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2269,(R (R Z5584 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3041,(R (R Z6296 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z724,(R Z4390 u103 103),(R (R Z7462 u16 16) u80 80),Z724⟩,⟨(R u93 Z1593 93),(R (R Z5207 u84 84) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2449 64),(R (R Z5724 u102 102) u127 127),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3451,Z6556,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,Z6812,(R u1 Z102 1)⟩,⟨(R u88 Z1134 88),Z4659,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1987,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1987,Z1987⟩,⟨Z2651,Z5853,Z2651,Z2651⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4051,Z6957,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1359,Z4966,Z1359,Z1359⟩,⟨Z2186,(R Z5493 u127 127),Z2186,Z2186⟩,⟨(R u64 Z2851 64),(R (R Z6112 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z568,(R Z4223 u103 103),Z7346,Z568⟩,⟨(R u93 Z1487 93),Z5113,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z5632,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,(R (R Z6328 u16 16) u80 80),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R (R Z7486 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R (R Z5232 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2500 49),(R (R Z5747 u60 60) u124 124),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3496,Z6608,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3737,Z6849,(R u8 Z160 8)⟩,⟨(R u88 Z1184 88),Z4703,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u8 Z2043 8),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2731,Z5954,Z2731,Z2731⟩⟩,⟨⟨Z475,Z4115,(R (R Z7073 u16 16) u80 80),Z475⟩,⟨Z1394,(R Z5011 u127 127),Z1394,Z1394⟩,⟨Z2218,Z5525,Z2218,Z2218⟩,⟨Z2916,Z6164,Z2916,Z2916⟩⟩,⟨⟨Z595,(R Z4258 u84 84),(R (R Z7413 u16 16) u80 80),Z595⟩,⟨(R u29 Z1504 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R (R Z5660 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3273 64),Z6378,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z936,Z4535,Z7699,Z936⟩,⟨Z1789,(R Z5267 u127 127),Z1789,Z1789⟩,⟨(R u113 Z2519 113),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z6680,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R (R Z6716 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z979,(R (R Z4544 u60 60) u124 124),Z7730,Z979⟩,⟨(R Z1815 u100 100),(R (R Z5284 u102 102) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2525 49),(R (R (R (R Z5787 u60 60) u100 100) u124 124) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3758,Z6857,(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1236 88),(R Z4718 u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u8 Z2049 8),(R Z5403 u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2748,Z5968,Z2748,Z2748⟩⟩,⟨⟨Z491,Z4130,(R (R Z7078 u16 16) u80 80),Z491⟩,⟨Z1408,(R Z5024 u102 102),Z1408,Z1408⟩,⟨Z2224,(R Z5534 u103 103),Z2224,Z2224⟩,⟨Z2946,Z6184,Z2946,Z2946⟩⟩,⟨⟨Z606,(R (R Z4277 u84 84) u102 102),(R (R Z7418 u16 16) u80 80),Z606⟩,⟨(R u29 Z1510 29),(R Z5163 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),(R Z5675 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3284 64),Z6416,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z6759,(R u1 Z36 1)⟩,⟨Z1009,(R Z4595 u102 102),Z7778,Z1009⟩,⟨Z1833,(R (R Z5317 u84 84) u100 100),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3813,Z6888,(R u8 Z263 8)⟩,⟨Z1307,(R (R Z4918 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2150,Z5437,Z2150,Z2150⟩,⟨Z2782,Z6012,Z2782,Z2782⟩⟩,⟨⟨Z512,(R Z4159 u103 103),(R (R Z7189 u16 16) u80 80),Z512⟩,⟨(R Z1437 u60 60),(R Z5053 u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2246,(R (R Z5565 u103 103) u127 127),Z2246,Z2246⟩,⟨(R Z2994 u124 124),Z6264,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4344,(R (R Z7448 u16 16) u80 80),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R Z5701 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3394,Z6520,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R (R Z6790 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),(R Z4634 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,(R (R Z5354 u84 84) u102 102),Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3866,(R (R Z6937 u16 16) u80 80),Z343⟩,⟨Z1345,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1345,Z1345⟩,⟨Z2174,(R Z5475 u102 102),Z2174,Z2174⟩,⟨(R Z2836 u103 103),Z6072,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z555,Z4198,Z7242,Z555⟩,⟨(R u29 Z1472 29),Z5088,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2291 u124 124),(R (R Z5605 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6309 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z750,Z4408,(R (R Z7468 u16 16) u80 80),Z750⟩,⟨(R u88 Z1643 88),(R Z5214 u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2483 u80 80),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3458,Z6574,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,Z6831,(R u65 Z117 65)⟩,⟨Z1148,(R Z4671 u127 127),Z1148,Z1148⟩,⟨Z2002,(R (R (R (R Z5379 u60 60) u84 84) u100 100) u124 124),Z2002,Z2002⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z5861 u60 60) u124 124) u127 127),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4074,Z7011,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1370,Z4975,Z1370,Z1370⟩,⟨Z2198,Z5501,Z2198,Z2198⟩,⟨Z2869,Z6136,Z2869,Z2869⟩⟩,⟨⟨Z579,Z4239,Z7395,Z579⟩,⟨(R u93 Z1492 93),Z5133,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R Z5642 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3207 u128 128),(R (R Z6337 u16 16) u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z906,(R Z4475 u100 100),Z7516,Z906⟩,⟨Z1735,Z5253,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3510,Z6630,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z6724,(R u65 Z22 65)⟩,⟨(R Z985 u84 84),(R Z4552 u127 127),Z7736,(R Z985 u84 84)⟩,⟨Z1821,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R (R Z5794 u102 102) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,Z6864,(R u65 Z221 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4724 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5411 u84 84) u127 127),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2754,Z5976,Z2754,Z2754⟩⟩,⟨⟨Z498,Z4139,Z7089,Z498⟩,⟨Z1412,(R Z5032 u103 103),Z1412,Z1412⟩,⟨Z2232,(R (R Z5539 u60 60) u124 124),Z2232,Z2232⟩,⟨Z2965,Z6204,Z2965,Z2965⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R Z7435 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),(R Z5682 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z6428,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,Z6770,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4608 u102 102),Z7785,(R u29 Z1044 29)⟩,⟨Z1837,(R Z5322 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2577 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,Z6893,(R Z294 u72 72)⟩,⟨Z1323,Z4923,Z1323,Z1323⟩,⟨Z2157,(R Z5445 u102 102),Z2157,Z2157⟩,⟨(R Z2786 u102 102),Z6030,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z519,Z4174,(R (R Z7194 u16 16) u80 80),Z519⟩,⟨Z1445,Z5058,Z1445,Z1445⟩,⟨Z2255,(R (R Z5574 u60 60) u124 124),Z2255,Z2255⟩,⟨(R Z2998 u124 124),Z6276,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z714,(R (R Z4359 u60 60) u124 124),(R (R Z7454 u16 16) u80 80),Z714⟩,⟨(R u29 Z1568 29),(R Z5194 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),(R Z5712 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3417,Z6536,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z6796,Z88⟩,⟨(R Z1121 u24 24),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1946,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2616 113),Z5843,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3877,(R (R Z6942 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1351,(R Z4957 u102 102),Z1351,Z1351⟩,⟨Z2179,(R (R Z5480 u102 102) u127 127),Z2179,Z2179⟩,⟨Z2840,Z6084,Z2840,Z2840⟩⟩,⟨⟨Z560,Z4206,(R (R Z7300 u16 16) u80 80),Z560⟩,⟨(R u29 Z1477 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),(R (R Z5617 u102 102) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4420 u127 127),(R (R Z7474 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5223,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),Z5736,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3464,Z6584,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,Z6840,(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R (R Z4684 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2032,(R (R Z5383 u84 84) u102 102),Z2032,Z2032⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z5866 u60 60) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4084 u100 100),Z7062,(R u65 Z441 65)⟩,⟨Z1382,(R (R Z4988 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2210,(R (R (R Z5507 u60 60) u124 124) u127 127),Z2210,Z2210⟩,⟨(R u88 Z2876 88),Z6148,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4244 u60 60) u124 124),(R (R Z7402 u16 16) u80 80),(R Z586 u16 16)⟩,⟨(R u93 Z1496 93),Z5141,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3228,(R (R Z6342 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨Z927,(R Z4511 u127 127),Z7564,Z927⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5257 u127 127),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2512 113),(R (R Z5759 u100 100) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,Z6644,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z6734,(R u65 Z26 65)⟩,⟨Z992,(R Z4563 u100 100),Z7748,Z992⟩,⟨Z1825,(R (R Z5300 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z5800 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,Z6870,(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R Z4731 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2758,Z5988,Z2758,Z2758⟩⟩,⟨⟨Z503,Z4146,Z7124,Z503⟩,⟨Z1416,Z5037,Z1416,Z1416⟩,⟨Z2237,(R (R (R Z5548 u60 60) u100 100) u124 124),Z2237,Z2237⟩,⟨(R Z2970 u60 60),(R (R Z6234 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4314,(R (R Z7439 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),Z5174,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,Z6444,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R (R Z6782 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z4616 u102 102),Z7798,(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2588 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3845,(R (R Z6902 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1330,Z4932,Z1330,Z1330⟩,⟨Z2161,Z5458,Z2161,Z2161⟩,⟨Z2797,(R (R Z6042 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z539,(R (R Z4180 u60 60) u124 124),(R (R Z7199 u16 16) u80 80),Z539⟩,⟨(R Z1462 u124 124),(R (R Z5070 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2265 u60 60),Z5579,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3020 u60 60),Z6286,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4378,(R (R Z7458 u16 16) u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5203 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z5719 u102 102),Z2435,Z2435⟩,⟨Z3434,Z6546,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z6807,(R u1 Z92 1)⟩,⟨Z1131,(R (R Z4647 u103 103) u127 127),Z1131,Z1131⟩,⟨Z1950,(R (R Z5364 u84 84) u102 102),Z1950,Z1950⟩,⟨Z2647,(R Z5849 u127 127),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z357 8),Z3884,Z6948,(R u8 Z357 8)⟩,⟨Z1356,Z4962,Z1356,Z1356⟩,⟨Z2183,(R (R Z5487 u103 103) u127 127),Z2183,Z2183⟩,⟨(R u64 Z2845 64),Z6108,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z564,(R Z4218 u102 102),Z7318,Z564⟩,⟨(R u93 Z1484 93),Z5108,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R Z5626 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6321 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4431 u100 100),(R (R Z7481 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5229,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z5744 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3489,Z6594,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z6844,Z141⟩,⟨(R u88 Z1179 88),(R (R Z4698 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2038,(R (R (R Z5389 u84 84) u102 102) u127 127),Z2038,Z2038⟩,⟨(R u113 Z2714 113),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,Z4095,(R (R Z7069 u16 16) u80 80),Z466⟩,⟨Z1391,(R Z5004 u103 103),Z1391,Z1391⟩,⟨Z2214,Z5521,Z2214,Z2214⟩,⟨(R Z2887 u128 128),Z6156,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4252 u127 127),(R (R Z7408 u16 16) u80 80),(R Z591 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5147 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R Z5655 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3267 64),Z6351,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4523 u103 103),Z7630,(R Z932 u84 84)⟩,⟨Z1765,Z5263,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3536,Z6664,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3596,Z6748,(R u65 Z30 65)⟩,⟨Z999,(R (R (R Z4580 u60 60) u100 100) u124 124),Z7771,Z999⟩,⟨Z1829,(R Z5306 u127 127),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3797,Z6881,(R u8 Z250 8)⟩,⟨(R u93 Z1286 93),Z4907,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z5423 u103 103),Z2133,Z2133⟩,⟨Z2771,Z6000,Z2771,Z2771⟩⟩,⟨⟨Z508,(R Z4154 u102 102),Z7163,Z508⟩,⟨Z1424,(R (R Z5048 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2241,(R Z5561 u103 103),Z2241,Z2241⟩,⟨Z2989,Z6252,Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4326,(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),(R Z5697 u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3357,Z6508,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R (R Z6786 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1101,(R Z4627 u103 103),Z7808,Z1101⟩,⟨Z1930,(R (R Z5343 u84 84) u102 102),Z1930,Z1930⟩,⟨(R u113 Z2602 113),(R Z5830 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3852,(R (R Z6932 u16 16) u80 80),(R u8 Z309 8)⟩,⟨Z1336,(R Z4936 u127 127),Z1336,Z1336⟩,⟨Z2170,(R Z5463 u127 127),Z2170,Z2170⟩,⟨Z2807,Z6060,Z2807,Z2807⟩⟩,⟨⟨Z546,(R Z4187 u127 127),Z7209,Z546⟩,⟨(R u29 Z1468 29),(R (R Z5080 u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2272,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2272,Z2272⟩,⟨Z3045,(R (R Z6298 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z745 u16 16),(R Z4392 u103 103),(R (R Z7463 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R Z1604 u127 127),Z5208,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u64 Z2452 64),(R Z5725 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3452,Z6560,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,Z6813,(R u1 Z103 1)⟩,⟨(R u88 Z1135 88),(R (R Z4663 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1996,(R (R Z5375 u84 84) u100 100),Z1996,Z1996⟩,⟨(R Z2652 u60 60),(R (R Z5854 u60 60) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4062,Z6963,(R (R u8 Z375 8) u16 16)⟩,⟨Z1360,Z4967,Z1360,Z1360⟩,⟨Z2187,(R (R Z5496 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2852,Z6120,Z2852,Z2852⟩⟩,⟨⟨Z569,(R Z4224 u103 103),Z7351,Z569⟩,⟨(R u93 Z1488 93),Z5121,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z5633,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,(R (R Z6330 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4451,Z7490,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,Z5233,Z1729,Z1729⟩,⟨(R u49 Z2502 49),(R Z5749 u127 127),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3498,Z6612,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z165,Z3738,Z6850,Z165⟩,⟨Z1193,(R Z4707 u127 127),Z1193,Z1193⟩,⟨Z2044,(R Z5398 u84 84),Z2044,Z2044⟩,⟨Z2734,Z5956,Z2734,Z2734⟩⟩,⟨⟨Z478,(R Z4119 u127 127),(R (R Z7074 u16 16) u80 80),Z478⟩,⟨Z1395,(R Z5014 u100 100),Z1395,Z1395⟩,⟨Z2219,Z5526,Z2219,Z2219⟩,⟨(R u113 Z2921 113),Z6172,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z599,(R Z4270 u84 84),(R (R Z7414 u16 16) u80 80),Z599⟩,⟨(R u29 Z1505 29),(R Z5158 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R Z5662 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3274 64),Z6392,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z941,Z4538,Z7703,Z941⟩,⟨Z1811,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2521 113),(R (R Z5778 u100 100) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3543,Z6692,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z6717,(R u65 Z19 65)⟩,⟨Z980,Z4547,Z7733,Z980⟩,⟨(R Z1817 u103 103),(R Z5286 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),(R (R Z5789 u102 102) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3759,Z6858,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u88 Z1242 88),(R Z4720 u127 127),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u8 Z2050 8),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2749,(R (R Z5970 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z492,Z4131,(R (R Z7079 u16 16) u80 80),Z492⟩,⟨Z1409,(R Z5025 u102 102),Z1409,Z1409⟩,⟨Z2225,Z5535,Z2225,Z2225⟩,⟨Z2952,Z6192,Z2952,Z2952⟩⟩,⟨⟨Z607,(R (R Z4280 u84 84) u102 102),(R (R Z7419 u16 16) u80 80),Z607⟩,⟨(R u93 Z1527 93),(R (R Z5164 u102 102) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z6420,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z6764 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z1010 u24 24),(R Z4599 u102 102),Z7780,(R Z1010 u24 24)⟩,⟨Z1834,(R (R Z5318 u84 84) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3816,Z6890,Z267⟩,⟨Z1316,Z4919,Z1316,Z1316⟩,⟨Z2151,Z5438,Z2151,Z2151⟩,⟨(R Z2783 u102 102),Z6016,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z513,Z4163,(R (R Z7191 u16 16) u80 80),Z513⟩,⟨(R Z1439 u60 60),(R (R Z5054 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2249,Z5567,Z2249,Z2249⟩,⟨(R Z2995 u124 124),Z6266,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4350,(R (R Z7450 u16 16) u80 80),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3395,Z6524,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R (R Z6791 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),(R Z4636 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1941,(R (R Z5355 u84 84) u103 103),Z1941,Z1941⟩,⟨(R u113 Z2613 113),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3868,(R (R Z6938 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1347,(R Z4950 u84 84),Z1347,Z1347⟩,⟨Z2176,(R Z5476 u102 102),Z2176,Z2176⟩,⟨(R (R Z2837 u103 103) u127 127),Z6074,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z556,Z4200,(R (R Z7296 u16 16) u80 80),Z556⟩,⟨(R u29 Z1473 29),Z5090,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5612 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R Z3051 u127 127),(R (R Z6310 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4410 u60 60) u124 124),(R (R Z7470 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5217,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z5730 u103 103),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3460,Z6576,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z6832,(R u65 Z118 65)⟩,⟨Z1167,Z4679,Z1167,Z1167⟩,⟨Z2003,(R (R Z5380 u84 84) u100 100),Z2003,Z2003⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z5863 u60 60) u124 124),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z408 1),Z4075,Z7049,(R u1 Z408 1)⟩,⟨Z1374,(R (R Z4976 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2199,(R Z5502 u127 127),Z2199,Z2199⟩,⟨(R u88 Z2870 88),Z6138,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z580,Z4240,(R (R Z7398 u16 16) u80 80),Z580⟩,⟨(R u93 Z1493 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3208 u128 128),(R (R Z6338 u16 16) u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z907,Z4500,Z7536,Z907⟩,⟨Z1736,Z5254,Z1736,Z1736⟩,⟨(R u113 Z2509 113),(R (R Z5754 u100 100) u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,Z6632,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,Z6725,(R u65 Z23 65)⟩,⟨(R Z986 u84 84),(R (R Z4555 u100 100) u102 102),Z7741,(R Z986 u84 84)⟩,⟨Z1822,(R Z5290 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R (R (R Z5795 u102 102) u103 103) u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z6865,(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z5412 u60 60) u84 84) u124 124),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2755,Z5978,Z2755,Z2755⟩⟩,⟨⟨Z499,Z4140,Z7092,Z499⟩,⟨Z1413,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1413,Z1413⟩,⟨Z2233,Z5540,Z2233,Z2233⟩,⟨(R Z2967 u60 60),Z6208,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4303 u60 60) u84 84) u124 124),(R (R Z7436 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5170 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,Z6432,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z6772,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4611 u60 60) u102 102) u124 124),Z7787,(R u93 Z1070 93)⟩,⟨Z1838,(R (R Z5331 u84 84) u102 102),Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R (R Z5822 u103 103) u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3833,Z6894,(R (R Z295 u72 72) u102 102)⟩,⟨Z1327,(R Z4928 u102 102),Z1327,Z1327⟩,⟨Z2158,Z5449,Z2158,Z2158⟩,⟨Z2787,Z6032,Z2787,Z2787⟩⟩,⟨⟨Z522,Z4175,(R (R Z7195 u16 16) u80 80),Z522⟩,⟨Z1451,(R Z5064 u102 102),Z1451,Z1451⟩,⟨Z2257,(R Z5576 u127 127),Z2257,Z2257⟩,⟨Z2999,Z6278,Z2999,Z2999⟩⟩,⟨⟨Z715,(R (R Z4360 u60 60) u124 124),(R (R Z7455 u16 16) u80 80),Z715⟩,⟨(R u29 Z1569 29),(R Z5196 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,Z6540,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,Z6800,(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),(R Z4643 u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1947,(R Z5361 u84 84),Z1947,Z1947⟩,⟨(R u113 Z2617 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3880,(R (R Z6943 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R Z4958 u103 103),Z1353,Z1353⟩,⟨Z2180,(R Z5483 u103 103),Z2180,Z2180⟩,⟨Z2841,Z6092,Z2841,Z2841⟩⟩,⟨⟨Z561,Z4207,(R (R Z7301 u16 16) u80 80),Z561⟩,⟨(R u29 Z1480 29),(R Z5101 u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2300 45),(R Z5620 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6316 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z776,Z4422,(R (R Z7476 u16 16) u80 80),Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z5737 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z6586,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z6841,(R u65 Z128 65)⟩,⟨(R u88 Z1175 88),Z4687,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2033,(R (R Z5385 u84 84) u102 102),Z2033,Z2033⟩,⟨(R u49 Z2682 49),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4086 u102 102),Z7064,(R u65 Z446 65)⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨Z2211,Z5515,Z2211,Z2211⟩,⟨(R u88 Z2879 88),Z6152,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z587 u16 16),Z4247,(R (R Z7403 u16 16) u80 80),(R Z587 u16 16)⟩,⟨(R u93 Z1497 93),Z5142,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3229,(R (R Z6343 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨Z928,(R Z4516 u100 100),Z7582,Z928⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5259 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z6648,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z6735,(R u65 Z27 65)⟩,⟨Z993,(R Z4568 u100 100),Z7750,Z993⟩,⟨Z1826,(R Z5302 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,Z6871,(R u65 Z239 65)⟩,⟨(R u29 Z1261 29),Z4904,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2760,Z5992,Z2760,Z2760⟩⟩,⟨⟨Z504,Z4147,Z7141,Z504⟩,⟨Z1418,(R (R Z5039 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2238,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2238,Z2238⟩,⟨(R Z2972 u60 60),(R (R Z6236 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R (R Z7440 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z5691,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,Z6496,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z6783 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z4618 u102 102) u127 127),Z7803,(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),(R (R Z5339 u84 84) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2589 49),(R (R Z5827 u103 103) u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3847,Z6908,(R (R Z299 u72 72) u102 102)⟩,⟨Z1332,Z4933,Z1332,Z1332⟩,⟨Z2162,Z5459,Z2162,Z2162⟩,⟨Z2801,(R (R Z6043 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z543,Z4183,(R (R Z7200 u16 16) u80 80),Z543⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5073 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2266 u60 60),(R Z5580 u127 127),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3021 u60 60),Z6288,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4386 u102 102),(R (R Z7459 u16 16) u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2441 64),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3436,Z6548,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z6808,(R u1 Z100 1)⟩,⟨(R u88 Z1132 88),(R (R Z4648 u103 103) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1983,(R Z5366 u84 84),Z1983,Z1983⟩,⟨(R Z2649 u60 60),(R (R Z5850 u60 60) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z360 8),Z3885,Z6953,(R u8 Z360 8)⟩,⟨Z1357,(R (R Z4963 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2184,Z5489,Z2184,Z2184⟩,⟨Z2846,(R (R Z6110 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z565,(R Z4219 u102 102),Z7323,Z565⟩,⟨(R u93 Z1485 93),Z5110,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),(R Z5627 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3158,(R (R Z6322 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4436 u102 102),(R (R Z7483 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5230,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z5745,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3491,Z6596,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3733,Z6845,(R u8 Z158 8)⟩,⟨(R u88 Z1180 88),(R (R Z4699 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u8 Z2039 8),(R (R Z5392 u84 84) u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2719 113),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,(R (R Z4111 u60 60) u124 124),(R (R Z7071 u16 16) u80 80),Z471⟩,⟨Z1392,Z5007,Z1392,Z1392⟩,⟨Z2215,(R Z5523 u102 102),Z2215,Z2215⟩,⟨Z2893,Z6160,Z2893,Z2893⟩⟩,⟨⟨Z593,(R Z4253 u84 84),(R (R Z7409 u16 16) u80 80),Z593⟩,⟨(R u29 Z1502 29),(R Z5152 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5657,Z2329,Z2329⟩,⟨(R u64 Z3268 64),Z6358,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4524 u103 103),Z7697,(R Z933 u84 84)⟩,⟨Z1770,(R (R Z5265 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R Z5772 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3538,Z6668,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R (R Z6749 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1003,(R (R Z4587 u100 100) u127 127),Z7774,Z1003⟩,⟨Z1830,(R (R Z5307 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z5809 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3799,Z6885,(R u8 Z259 8)⟩,⟨(R u93 Z1292 93),(R Z4913 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5425,Z2136,Z2136⟩,⟨Z2775,Z6004,Z2775,Z2775⟩⟩,⟨⟨Z509,(R Z4155 u102 102),(R (R Z7173 u16 16) u80 80),Z509⟩,⟨Z1425,Z5049,Z1425,Z1425⟩,⟨Z2242,(R Z5562 u103 103),Z2242,Z2242⟩,⟨Z2990,Z6256,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4332 u100 100),(R (R Z7445 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5186 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z5698,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,Z6510,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R (R Z6787 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1102,(R Z4628 u103 103),Z7821,Z1102⟩,⟨Z1931,(R Z5347 u84 84),Z1931,Z1931⟩,⟨(R u113 Z2603 113),(R (R Z5831 u103 103) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3854,(R (R Z6933 u16 16) u80 80),(R u8 Z310 8)⟩,⟨Z1342,(R Z4938 u84 84),Z1342,Z1342⟩,⟨Z2171,(R Z5468 u100 100),Z2171,Z2171⟩,⟨Z2809,Z6064,Z2809,Z2809⟩⟩,⟨⟨Z548,(R Z4188 u127 127),Z7238,Z548⟩,⟨(R u29 Z1469 29),(R Z5083 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,Z5593,Z2275,Z2275⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6300 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4399,(R (R Z7464 u16 16) u80 80),(R Z746 u16 16)⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨(R Z2457 u16 16),(R Z5726 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3454,Z6561,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,Z6815,(R u1 Z104 1)⟩,⟨(R u88 Z1137 88),(R (R Z4664 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1998,(R (R Z5376 u84 84) u100 100),Z1998,Z1998⟩,⟨(R Z2653 u60 60),(R (R Z5857 u60 60) u124 124),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4064,Z6967,(R (R u8 Z376 8) u24 24)⟩,⟨Z1362,(R Z4970 u102 102),Z1362,Z1362⟩,⟨Z2188,(R Z5498 u127 127),Z2188,Z2188⟩,⟨(R u64 Z2854 64),Z6128,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z573,Z4227,Z7364,Z573⟩,⟨(R u93 Z1489 93),Z5122,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,(R (R Z6332 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4455,Z7495,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,(R Z5234 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2505 49),(R (R Z5750 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z6616,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3739,Z6851,(R (R Z188 u72 72) u84 84)⟩,⟨Z1200,(R (R Z4710 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u8 Z2045 8),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2742,Z5958,Z2742,Z2742⟩⟩,⟨⟨Z483,Z4122,(R (R Z7075 u16 16) u80 80),Z483⟩,⟨Z1396,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1396,Z1396⟩,⟨Z2220,Z5527,Z2220,Z2220⟩,⟨(R u113 Z2927 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z600,(R (R Z4273 u84 84) u100 100),(R (R Z7415 u16 16) u80 80),Z600⟩,⟨(R u29 Z1506 29),(R Z5159 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),(R Z5667 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3278 64),Z6406,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z959,(R (R Z4541 u60 60) u124 124),Z7706,Z959⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5277 u102 102) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2522,(R (R (R Z5780 u60 60) u100 100) u124 124),Z2522,Z2522⟩,⟨Z3563,Z6696,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z6721,(R u65 Z20 65)⟩,⟨(R Z983 u84 84),(R Z4550 u127 127),Z7734,(R Z983 u84 84)⟩,⟨Z1819,(R Z5287 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2527 49),(R (R Z5791 u102 102) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3761,Z6861,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z4722 u60 60) u124 124),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R Z5409 u60 60) u84 84) u124 124),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,⟨Z2750,(R (R Z5972 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z496,Z4132,(R (R Z7080 u16 16) u80 80),Z496⟩,⟨Z1410,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1410,Z1410⟩,⟨Z2229,Z5536,Z2229,Z2229⟩,⟨Z2953,Z6196,Z2953,Z2953⟩⟩,⟨⟨Z611,(R Z4294 u84 84),(R (R Z7421 u16 16) u80 80),Z611⟩,⟨(R u93 Z1528 93),(R Z5166 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z5678 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,Z6424,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z6766,(R u1 Z38 1)⟩,⟨(R Z1015 u24 24),(R Z4603 u102 102),Z7782,(R Z1015 u24 24)⟩,⟨Z1835,(R (R Z5319 u84 84) u103 103),Z1835,Z1835⟩,⟨Z2575,(R (R Z5816 u102 102) u127 127),Z2575,Z2575⟩⟩,⟨⟨Z281,Z3818,Z6891,Z281⟩,⟨Z1321,(R Z4920 u127 127),Z1321,Z1321⟩,⟨Z2152,(R (R Z5440 u60 60) u124 124),Z2152,Z2152⟩,⟨(R Z2784 u102 102),Z6020,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z517,Z4167,(R (R Z7192 u16 16) u80 80),Z517⟩,⟨Z1440,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1440,Z1440⟩,⟨Z2251,(R (R Z5569 u60 60) u124 124),Z2251,Z2251⟩,⟨(R Z2996 u124 124),Z6268,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4351,(R (R Z7451 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5192 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2396 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3397,Z6528,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z6793,(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,(R Z5357 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3875,(R (R Z6940 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,Z4952,Z1348,Z1348⟩,⟨Z2177,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2177,Z2177⟩,⟨(R (R Z2838 u103 103) u127 127),Z6076,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z557,Z4202,(R (R Z7298 u16 16) u80 80),Z557⟩,⟨(R u29 Z1474 29),Z5096,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3105,(R (R Z6311 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4412 u60 60) u124 124),(R (R Z7471 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5219 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5731 u103 103) u127 127),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3462,Z6578,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,Z6833,(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),Z4680,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2030,(R (R (R Z5381 u84 84) u100 100) u127 127),Z2030,Z2030⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z5864,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R (R Z7053 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1380,(R Z4978 u127 127),Z1380,Z1380⟩,⟨Z2205,(R (R Z5503 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2872,Z6140,Z2872,Z2872⟩⟩,⟨⟨Z581,(R (R Z4242 u60 60) u124 124),(R (R Z7400 u16 16) u80 80),Z581⟩,⟨(R u93 Z1494 93),(R Z5139 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z5646 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R (R Z6340 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z908,(R (R Z4503 u60 60) u124 124),Z7552,Z908⟩,⟨Z1737,(R (R Z5255 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2510 113),(R (R Z5757 u100 100) u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,Z6636,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,Z6732,(R u65 Z24 65)⟩,⟨Z988,(R (R Z4556 u100 100) u102 102),Z7742,Z988⟩,⟨Z1823,(R (R Z5291 u103 103) u127 127),Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R Z5797 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,Z6867,(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R u45 Z2084 45),(R Z5413 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2756,Z5980,Z2756,Z2756⟩⟩,⟨⟨Z501,Z4142,Z7096,Z501⟩,⟨Z1414,(R Z5034 u103 103),Z1414,Z1414⟩,⟨Z2235,(R Z5541 u127 127),Z2235,Z2235⟩,⟨(R Z2968 u60 60),Z6212,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z615,(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z7437 u16 16) u80 80),Z615⟩,⟨(R u93 Z1532 93),Z5172,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R Z5685 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z6436,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R (R Z6779 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4612 u60 60) u102 102) u124 124),Z7794,(R u93 Z1076 93)⟩,⟨Z1840,(R (R Z5332 u84 84) u103 103),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z5823 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3841,Z6895,(R (R Z296 u72 72) u102 102)⟩,⟨Z1328,(R Z4929 u103 103),Z1328,Z1328⟩,⟨Z2159,(R (R Z5451 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2795,Z6033,Z2795,Z2795⟩⟩,⟨⟨Z531,(R (R Z4178 u60 60) u124 124),(R (R Z7196 u16 16) u80 80),Z531⟩,⟨(R Z1460 u84 84),Z5067,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2260,Z5577,Z2260,Z2260⟩,⟨Z3011,Z6280,Z3011,Z3011⟩⟩,⟨⟨(R Z718 u80 80),Z4363,(R (R Z7456 u16 16) u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5199 u84 84) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R (R Z5717 u102 102) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3424,Z6542,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,Z6801,(R u1 Z90 1)⟩,⟨(R u88 Z1124 88),(R Z4644 u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1948,(R (R Z5362 u84 84) u127 127),Z1948,Z1948⟩,⟨Z2628,(R (R Z5847 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),Z3881,(R (R Z6944 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1354,Z4960,Z1354,Z1354⟩,⟨Z2181,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2181,Z2181⟩,⟨(R u64 Z2842 64),Z6096,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z562,(R Z4215 u100 100),(R (R Z7303 u16 16) u80 80),Z562⟩,⟨(R u29 Z1481 29),Z5104,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R (R Z7477 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5225 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3467,Z6588,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,Z6842,(R u65 Z129 65)⟩,⟨(R u88 Z1177 88),(R Z4691 u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u8 Z2034 8),(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2708 113),(R Z5868 u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4087 u102 102),Z7066,(R u65 Z447 65)⟩,⟨Z1388,(R (R Z4999 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2212,Z5516,Z2212,Z2212⟩,⟨(R u88 Z2882 88),Z6154,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4250 u127 127),(R (R Z7404 u16 16) u80 80),(R Z588 u16 16)⟩,⟨(R u93 Z1498 93),Z5143,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R Z5653 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,(R (R Z6344 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R Z930 u84 84),(R Z4518 u102 102),Z7618,(R Z930 u84 84)⟩,⟨(R Z1762 u100 100),(R Z5260 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2514 113),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,Z6656,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,Z6738,(R u65 Z28 65)⟩,⟨Z997,(R Z4576 u100 100),Z7769,Z997⟩,⟨Z1827,(R (R Z5304 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R (R Z5806 u102 102) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3794,Z6872,Z244⟩,⟨(R u29 Z1267 29),(R Z4905 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z5419,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2762,Z5996,Z2762,Z2762⟩⟩,⟨⟨Z506,(R Z4151 u100 100),Z7148,Z506⟩,⟨Z1419,(R (R Z5044 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2239,(R Z5557 u102 102),Z2239,Z2239⟩,⟨Z2978,Z6242,Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4320,(R (R Z7441 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,Z5693,Z2382,Z2382⟩,⟨Z3339,Z6500,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R (R Z6784 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1091,(R (R Z4619 u102 102) u127 127),Z7805,Z1091⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5340 u84 84),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2590 49),(R Z5828 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3848,Z6910,Z300⟩,⟨Z1333,(R (R Z4934 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2164,(R (R Z5461 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2802,(R (R Z6044 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z544,Z4184,Z7205,Z544⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5077 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2267 u60 60),(R (R Z5581 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3023 u60 60),(R (R Z6294 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z722,(R Z4387 u102 102),(R (R Z7461 u16 16) u80 80),Z722⟩,⟨(R u93 Z1591 93),(R Z5206 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2447 64),(R Z5723 u102 102),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3439,Z6552,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z6809,(R u1 Z101 1)⟩,⟨(R u88 Z1133 88),Z4655,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1984,(R Z5368 u84 84),Z1984,Z1984⟩,⟨(R Z2650 u60 60),(R (R (R Z5851 u60 60) u124 124) u127 127),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z366 8),Z3886,Z6955,(R u8 Z366 8)⟩,⟨Z1358,(R Z4965 u127 127),Z1358,Z1358⟩,⟨Z2185,(R (R Z5491 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u64 Z2848 64),(R (R Z6111 u16 16) u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z567,(R Z4222 u103 103),Z7344,Z567⟩,⟨(R u93 Z1486 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3169 64),(R (R Z6326 u16 16) u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4439 u103 103),(R (R Z7484 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5231,Z1712,Z1712⟩,⟨(R u49 Z2499 49),(R Z5746 u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3493,Z6604,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3735,Z6848,(R u8 Z159 8)⟩,⟨(R u88 Z1181 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u8 Z2040 8),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2726 113),Z5922,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z472,(R (R Z4112 u60 60) u124 124),(R (R Z7072 u16 16) u80 80),Z472⟩,⟨Z1393,(R (R Z5009 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2217,(R Z5524 u103 103),Z2217,Z2217⟩,⟨(R u49 Z2895 49),Z6162,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z594,(R Z4254 u84 84),(R (R Z7412 u16 16) u80 80),Z594⟩,⟨(R u29 Z1503 29),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z5658,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3272 64),Z6360,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z934,Z4527,Z7698,Z934⟩,⟨Z1788,Z5266,Z1788,Z1788⟩,⟨(R u113 Z2518 113),(R (R Z5773 u100 100) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,Z6676,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,Z6753,(R u65 Z32 65)⟩,⟨Z1004,(R (R Z4588 u100 100) u127 127),Z7776,Z1004⟩,⟨Z1831,(R (R Z5310 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R (R Z5810 u102 102) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3800,(R (R Z6886 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u93 Z1293 93),Z4916,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2138,Z5426,Z2138,Z2138⟩,⟨Z2778,Z6006,Z2778,Z2778⟩⟩,⟨⟨Z510,(R Z4156 u102 102),Z7177,Z510⟩,⟨Z1427,(R Z5050 u127 127),Z1427,Z1427⟩,⟨Z2243,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2243,Z2243⟩,⟨Z2991,Z6258,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4336 u102 102),(R (R Z7446 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3392,Z6512,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R (R Z6788 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1113,(R Z4630 u103 103),Z7830,Z1113⟩,⟨Z1936,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3855,(R (R Z6935 u16 16) u80 80),Z320⟩,⟨Z1343,(R (R Z4942 u84 84) u100 100),Z1343,Z1343⟩,⟨Z2172,(R (R (R Z5470 u60 60) u100 100) u124 124),Z2172,Z2172⟩,⟨(R (R Z2834 u103 103) u127 127),Z6068,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z550,(R Z4190 u84 84),Z7239,Z550⟩,⟨(R u29 Z1470 29),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2281,(R (R Z5595 u60 60) u124 124),Z2281,Z2281⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6306 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4402,(R (R Z7465 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5211,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2466,(R Z5727 u103 103),Z2466,Z2466⟩,⟨Z3455,Z6564,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,Z6829,(R u65 Z115 65)⟩,⟨Z1140,Z4667,Z1140,Z1140⟩,⟨Z1999,(R (R Z5377 u84 84) u100 100),Z1999,Z1999⟩,⟨(R Z2654 u60 60),(R Z5859 u127 127),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4070,Z7004,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1368,(R Z4971 u103 103),Z1368,Z1368⟩,⟨Z2189,Z5499,Z2189,Z2189⟩,⟨(R u64 Z2857 64),Z6132,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z574,Z4231,Z7377,Z574⟩,⟨(R u93 Z1490 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5636,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3205 u128 128),(R (R Z6334 u16 16) u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4459 u60 60) u124 124),Z7496,Z883⟩,⟨Z1733,Z5242,Z1733,Z1733⟩,⟨(R u113 Z2506 113),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z6620,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3741,Z6854,(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 Z1229 88),(R (R Z4711 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u8 Z2046 8),(R Z5401 u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2743,Z5960,Z2743,Z2743⟩⟩,⟨⟨Z486,Z4123,(R (R Z7076 u16 16) u80 80),Z486⟩,⟨Z1406,(R (R Z5021 u102 102) u103 103),Z1406,Z1406⟩,⟨Z2222,(R Z5531 u127 127),Z2222,Z2222⟩,⟨(R u113 Z2928 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z601,(R (R Z4275 u84 84) u100 100),(R (R Z7416 u16 16) u80 80),Z601⟩,⟨(R u29 Z1508 29),(R Z5160 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3279 64),Z6408,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z960,(R (R Z4542 u60 60) u124 124),Z7710,Z960⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5280 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2523 49),(R (R (R Z5783 u60 60) u100 100) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3564,Z6704,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29931 ok29931)
